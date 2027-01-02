(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2MemA — r1 (      ,           ;       's ASan composition, g-residue's hand-off       ,          ):
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* v6 (           , group A10b): ported to the v6 walks UA_rt_entry_plan          / UA_rt_entry_mem          over
   RtM3DefsA v6 (           's          + ri_preA's appended S1 slot fact): the 1568-byte frame, its 196 shadow
   bytes, the plan at FR + 1072, the v6 registers, dw / dwb / W8 storing s4 at S1 and FR at S1 + 40 (ws_local) *)
      the in-memory stream on the round-trip ASan image (RtImageA), RtM3DefsA's [m2_mem_stmtA] (d5         ): from
      run_init's call in whole-file mode ([ri_preA]), RtMProg's [mstream_mem] under implM, to the harness's return
      ([mm_postA]): run_init, the deflate steps over the data, the closing step when no step sent Z_FINISH,
      stream_done, the check that every byte was compared, run_end, W13's poisoning, the frame's release (both arms)
      and the return (W14f / W14r).  [m2_memA] proves it over        's contracts (RtM2MemDefsA, RtM2FsA's two
      releases), the run relation's laws (rcore_xportA, rcore_es, rown_es) and the laws env_laws, client_laws,
      L_cmono, L_cown, LA1b, LA2, LA4, LA5, LA6, LF1, LF2, LF3 (no L_owr), all Section hypotheses.

    Shape: plain RtM2Mem (           ovl/mr cfde0fb0).  Kit: RtM2WholeA's SmallA (hbA, wkept, the agree-out
    envelopes), with the call lemma generalised from the cells window [FR + 416, FR + 488) to any footprint that
    lies in the frame and misses the free stack's and the input's shadow ([mcall]); its two instances are a
    footprint inside the frame's first 1560 bytes (run_init / deflate_step / run_end at R = FR + 32) and a footprint
    inside the frame's shadow (the two releases).  The exit ([mexit]: W13, the release, W14) gives mm_postA's
    zfree at sp0 from M3's entry zfree by LA1b over the harness's frame (d5; (c) on the fake arm). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.RtM2KitA
  AsanOnly.ZL2W.RtM2KitA2 AsanOnly.ZL2W.RtM2KitA3 AsanOnly.ZL2W.UA_rt_entry_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_entry_plan Asan.ZL2W.UA_run_end Asan.ZL2W.UA_rt_piece
  AsanOnly.ZL2W.UA_rt_settings_decode AsanOnly.ZL2W.UA_rt_entry_plan Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2DefsA AsanOnly.ZL2W.RtM2MemDefsA AsanOnly.ZL2W.RtM2FsA
  AsanOnly.ZL2W.RtM3DefsA AsanOnly.ZL2W.UA_rt_plan_chainA AsanOnly.ZL2W.RtM2WholeA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_plan_chain Core.ZL2W.U_cells_conv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ** 0. Image-level helpers (plain RtM2Mem's, on this image) *)

Local Ltac sp_arT T :=
  lazymatch T with
  | Z.le _ _ => idtac | Z.lt _ _ => idtac | Z.ge _ _ => idtac | Z.gt _ _ => idtac
  | @eq Z _ _ => idtac | @eq nat _ _ => idtac
  | le _ _ => idtac | lt _ _ => idtac | ge _ _ => idtac | gt _ _ => idtac
  | True => idtac | False => idtac
  | ?A /\ ?B => sp_arT A
  | ?A \/ ?B => sp_arT A
  | not ?A => sp_arT A
  | ?A -> ?B => sp_arT B
  end.
Local Ltac sp_ar := lazymatch goal with |- ?G => sp_arT G end.
Lemma mpiece_bytes : forall (m : mem) A (l : list byte) (off k : nat),
  ro_cells psegs m A (map C1 l) -> (off <= length l)%nat ->
  bytes_at psegs m (A + Z.of_nat off) (zbytes (map (fun b => bv_unsigned b) (firstn k (skipn off l)))).
Proof.
  intros m A l off k H Hl.
  destruct (pca_roc_split m A l off H) as [_ H1].
  rewrite length_firstn, Nat.min_l in H1 by exact Hl.
  destruct (pca_roc_split m _ (skipn off l) k H1) as [H2 _].
  rewrite ws_zbytes_map. apply ws_bytes_of_roc. exact H2.
Qed.

Lemma mrlen_piece : forall (l : list Z) (o k : Z), 0 <= o -> 0 <= k -> o + k <= rlen l ->
  rlen (firstn (Z.to_nat k) (skipn (Z.to_nat o) l)) = k.
Proof. intros l o k Ho Hk H. unfold rlen in *. rewrite length_firstn, length_skipn. lia. Qed.

Lemma ms6_b2z : forall (fl : Z) (fin : bool), lma_s6 fl (Z.b2z fin) = Z.b2z (fin || (fl =? 4)).
Proof. intros fl fin. unfold lma_s6. destruct (fl =? 4), fin; reflexivity. Qed.

Lemma mflast_b2z : forall b : bool, negb (Z.b2z b =? 0) = b.
Proof. intros []; reflexivity. Qed.

Lemma mslot_out : forall (m : mem) A (a b : word) (c : word), ro_cells psegs m A [C8 a; C8 b; C4 c] ->
  ro_cells psegs m (A + 8) [C8 b].
Proof.
  intros m A a b c H. change [C8 a; C8 b; C4 c] with ([C8 a] ++ [C8 b] ++ [C4 c]) in H.
  apply roc_app in H. destruct H as [_ H]. apply roc_app in H. destruct H as [H _].
  eapply roc_eq; [exact H| cbn [cells_size csize]; lia].
Qed.

(** a plan's step slot at the model's index (plain RtM2Mem's dstep_slot, on plan_cellsA) *)
Lemma mdstep_slot : forall (m : mem) F pl (k : nat), plan_cellsA m F pl -> plan_ok pl ->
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
Lemma mplan_flags : forall (m : mem) F pl, plan_cellsA m F pl ->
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

(** the words the walks read at S1 + 32 .. S1 + 56 *)
Lemma mtop_rd : forall (m : mem) S1 pad jA (l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 : word) jg sv,
  rw_cells psegs m S1 (m3a_top_end pad jA l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 jg sv) ->
  ro_cells psegs m (S1 + 32) [C8 l32] /\ ro_cells psegs m (S1 + 40) [C8 l40] /\ ro_cells psegs m (S1 + 48) [C8 l48]
  /\ ro_cells psegs m (S1 + 56) [C8 l56].
Proof.
  intros m S1 pad jA l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 jg sv H. unfold m3a_top_end in H.
  change (CB 8 jA :: C8 l8 :: C8 l16 :: C8 l24 :: C8 l32 :: C8 l40 :: C8 l48 :: C8 l56 :: C8 l64 :: C8 l72 :: C8 l80
            :: CB (Z.to_nat pad) jg :: sv)
    with ([CB 8 jA; C8 l8; C8 l16; C8 l24] ++ [C8 l32] ++ [C8 l40] ++ [C8 l48] ++ [C8 l56]
            ++ (C8 l64 :: C8 l72 :: C8 l80 :: CB (Z.to_nat pad) jg :: sv)) in H.
  apply rwc_app in H. destruct H as [_ H]. apply rwc_app in H. destruct H as [H32 H].
  apply rwc_app in H. destruct H as [H40 H]. apply rwc_app in H. destruct H as [H48 H].
  apply rwc_app in H. destruct H as [H56 _]. cbn [cells_size csize] in H32, H40, H48, H56.
  split; [eapply roc_eq; [exact (proj1 H32)| lia]|]. split; [eapply roc_eq; [exact (proj1 H40)| lia]|].
  split; [eapply roc_eq; [exact (proj1 H48)| lia]| eapply roc_eq; [exact (proj1 H56)| lia]].
Qed.

Lemma mrep1 : forall {T} (x : T) (n k : nat), (k < n)%nat -> firstn 1 (skipn k (repeat x n)) = [x].
Proof.
  intros T x n. induction n as [|n IH]; intros k Hk; [lia|].
  destruct k as [|k]; cbn [repeat skipn]; [destruct n; reflexivity|]. apply IH. lia.
Qed.

(** the frame's shadow as ri_preA has it, cut at the run's 40 and the plan's 54 zero bytes *)
Lemma msh_pieces : forall (m : mem) A, rw_cells psegs m A (firstn 195 m3a_sh_run) ->
  rw_cells psegs m A (map C1 (firstn 4 m3a_sh_in)) /\ rw_cells psegs m (A + 4) [CB 40 (repeat z8 40)]
  /\ rw_cells psegs m (A + 44) (map C1 (firstn 90 (skipn 44 m3a_sh_in)))
  /\ rw_cells psegs m (A + 134) [CB 54 (repeat z8 54)] /\ rw_cells psegs m (A + 188) (map C1 (firstn 7 (skipn 188 m3a_sh_in))).
Proof.
  intros m A H.
  assert (E : firstn 195 m3a_sh_run =
    map C1 (firstn 4 m3a_sh_in) ++ map C1 (repeat z8 40) ++ map C1 (firstn 90 (skipn 44 m3a_sh_in))
    ++ map C1 (repeat z8 54) ++ map C1 (firstn 7 (skipn 188 m3a_sh_in))) by (vm_compute; reflexivity).
  rewrite E in H.
  apply rwc_app in H. destruct H as [H1 H].
  assert (Z1 : Z.of_nat (cells_size (map C1 (firstn 4 m3a_sh_in))) = 4) by (vm_compute; reflexivity).
  rewrite Z1 in H. apply rwc_app in H. destruct H as [H2 H].
  assert (Z2 : Z.of_nat (cells_size (map C1 (repeat z8 40))) = 40) by (vm_compute; reflexivity).
  rewrite Z2 in H. apply rwc_app in H. destruct H as [H3 H].
  assert (Z3 : Z.of_nat (cells_size (map C1 (firstn 90 (skipn 44 m3a_sh_in)))) = 90) by (vm_compute; reflexivity).
  rewrite Z3 in H. apply rwc_app in H. destruct H as [H4 H5].
  assert (Z4 : Z.of_nat (cells_size (map C1 (repeat z8 54))) = 54) by (vm_compute; reflexivity).
  rewrite Z4 in H5.
  apply lfa_c1_to_cb in H2. apply lfa_c1_to_cb in H4. rewrite repeat_length in H2. rewrite repeat_length in H4.
  split; [exact H1|]. split; [eapply rwc_eq; [exact H2| lia]|]. split; [eapply rwc_eq; [exact H3| lia]|].
  split; [eapply rwc_eq; [exact H4| lia]| eapply rwc_eq; [exact H5| lia]].
Qed.

(** ** 1. The kit *)

Section MemA.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable hstk : rt_hcallee -> Z.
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
Hypothesis RCX : rcore_xportA z addr rcore rown.
Hypothesis RCE : rcore_es z rcore.
Hypothesis ROE : rown_es z rown.
Hypothesis RUNINIT : rta_run_init_spec e z addr env frame client hstk rcore rown.
Hypothesis DEFSTEP : rta_deflate_step_spec e z addr env frame client hstk rcore rown.
Hypothesis SDONE : rta_stream_done_spec e z addr env frame client hstk rcore rown.
Hypothesis RUNEND : rta_run_end_spec e z env frame client hstk rcore rown.
Hypothesis FSFREE : rta_fsfree_spec env frame ffr fsstk ffrel ffcells ffheld.
Hypothesis SHCLR : rta_shclr_spec env frame client fsstk.

Section SmallM.
Variables (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo S1 FR FK P N : Z) (pl : rt_plan)
  (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (jA jg : list byte).
Hypothesis HE0 : env c s00 m00 [] sp0 tp lo.
Hypothesis HSPB : bv_unsigned sp0 < 2 ^ 62.
Hypothesis HLO0 : 0 <= lo.
Hypothesis HLOSP : lo + 4320 <= bv_unsigned sp0.
Hypothesis HHS : forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp0 - 1792.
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
Hypothesis HPOK : plan_ok pl /\ iflush_ok pl.
(** r11: the real arm's release (plan_postA's real arm) *)
Hypothesis HREL : FK = 0 -> forall s1 m1, ffrel s1 m1.

(** the callees' sp: the frame on the real arm, the realigned sp on the fake arm *)
Definition msp : Z := if FK =? 0 then FR else S1.

Lemma mgeo : 0 <= bv_unsigned sp0 < 2 ^ 62 /\ bv_unsigned sp0 - 223 <= S1 <= bv_unsigned sp0 - 192
  /\ S1 mod 32 = 0 /\ FR mod 32 = 0 /\ 0 <= FR /\ FR + 1568 <= S1 /\ lo <= msp /\ msp <= S1 /\ msp mod 16 = 0
  /\ ((FK = 0 /\ msp = FR /\ lo <= FR)
      \/ (FK <> 0 /\ msp = S1 /\ FR + 1568 <= lo /\ 0 < FR /\ (shad FR + 196 <= FR \/ FR + 1568 <= shad FR)))
  /\ bv_unsigned (wz msp) = msp.
Proof using HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  pose proof (pca_land32 (bv_unsigned sp0 - 192)) as L32. rewrite <- HS1 in L32.
  assert (S32 : S1 mod 32 = 0) by (rewrite L32; Z.div_mod_to_equations; lia).
  assert (SB : bv_unsigned sp0 - 223 <= S1 <= bv_unsigned sp0 - 192) by (rewrite L32; Z.div_mod_to_equations; lia).
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  assert (S16 : S1 mod 16 = 0) by (Z.div_mod_to_equations; lia).
  assert (F16 : FR mod 16 = 0) by (Z.div_mod_to_equations; lia).
  unfold msp. destruct (Z.eqb_spec FK 0) as [K0|K0].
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
Definition mkept (x : Z) : Prop :=
  msp <= x \/ (FR <= x < FR + 1560) \/ (shad FR <= x < shad FR + 195) \/ (FK = 0 /\ x = shad FR + 195)
  \/ (P <= x < P + N).

Definition marm (s : St) : Prop :=
  (FK = 0 /\ FR = S1 - 1568)
  \/ (FK = FR /\ 0 < FR /\ ffr c s FR /\ (P + N <= FR \/ FR + 1568 <= P) /\ (P + N <= shad FR \/ shad FR + 196 <= P)
      /\ (FR + 1568 <= shad 0 \/ shad UTOP <= FR)).

(* r12: the frame's footprint names the slot's cells on the fake arm; the slot held (appended) *)
Definition mhb (O : list (ptr * Z)) (s : St) (m : mem) : Prop :=
  env c s m O sp0 tp lo /\ frame c s00 s m00 m sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsA ffcells c FK FR)
  /\ zfree m lo msp /\ client c s sp0 P N /\ acc psegs m P N /\ marm s /\ (FK = 0 \/ ffheld c s m FR).

(** r12: a frame step inside the harness frame and its shadow lifts to mhb's footprint *)
Lemma mm_up : forall s s' (m m' : mem), frame c s s' m m' sp0 [sha_of FR 1568; (FR, FR + 1568)] ->
  frame c s s' m m' sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsA ffcells c FK FR).
Proof using HLEN LAWS.
  intros s s' m m' F. pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_fmono & _).
  eapply L_fmono; [exact F| lia|]. intros x Hx. exact (proj1 (outside_app_fs_inv _ _ _ Hx)).
Qed.

(** r12: the slot stays held across a step inside the harness frame and its shadow (LF8, LF9) *)
Lemma mm_held : forall O O' s s' m m' (sp sp' : word) X, env c s m O sp0 tp lo -> env c s' m' O' sp' tp lo ->
  marm s -> (FK = 0 \/ ffheld c s m FR) -> frame c s s' m m' sp X ->
  (forall x, outside [(FR, FR + 1568); (shad FR, shad FR + 196)] x -> outside X x) ->
  FK = 0 \/ ffheld c s' m' FR.
Proof using LF8 LF9.
  intros O O' s s' m m' sp sp' X E E' ARM HLD F SUB.
  destruct ARM as [(K0 & _)|(EFK & FR0 & FFR & _)]; [left; exact K0|].
  destruct HLD as [K0|H]; [left; exact K0| right].
  eapply (ffheld_carry env frame client ffr ffcells ffheld LF8 LF9); [exact E| exact E'| exact FFR| exact H| exact F|].
  intros x Hx. apply SUB. unfold rta_ff_size, rta_ff_sh in Hx. exact Hx.
Qed.

Lemma mesp : forall O s m, mhb O s m -> env c s m O (wz msp) tp lo.
Proof using HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB LAWS.
  intros O s m (E & _). pose proof mgeo as (SPR & SB & _ & _ & _ & _ & GL & GU & _ & _ & USP).
  eapply call_env; [exact LAWS| exact E| rewrite USP; lia].
Qed.

(** the frame's bytes below its last 8 are client memory of a call at the callees' sp *)
Lemma mcl_at : forall O s m, mhb O s m -> forall A n, FR <= A -> A + n <= FR + 1560 -> 0 <= n ->
  client c s (wz msp) A n.
Proof using HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB LFC L_cown.
  intros O s m (E & _ & _ & _ & _ & ARM & _) A n H1 H2 H3.
  pose proof mgeo as (SPR & SB & _ & _ & G0 & GS & GL & GU & _ & ARMG & USP).
  destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & _)].
  - destruct ARMG as [(_ & ESP & _)|(K1 & _)]; [| lia].
    eapply L_cown; [exact E| rewrite USP; lia| lia].
  - exact (LFC c s (wz msp) FR A n FFR H1 ltac:(unfold rta_ff_size; lia) H3).
Qed.

(** a free-stack granule's shadow byte misses the frame's first 1560 bytes (RtM2WholeA's ws_free_win, on the whole
    client part of the frame) *)
Lemma mfree_fr : forall O s m, mhb O s m -> forall a, lo <= a -> a + 8 <= msp ->
  shad a < FR \/ FR + 1560 <= shad a.
Proof using HFK HGEO HLEN HLO0 HLOS HLOSP HN HP HPN HS1 HSHF HSHL HSPB LAWS LFC LSA L_cown.
  intros O s m HB a Ha1 Ha2. pose proof HB as (E & _ & _ & _ & _ & ARM & _).
  pose proof mgeo as (SPR & SB & _ & _ & G0 & GS & GL & GU & _ & ARMG & USP).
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
Lemma min_fr : forall O s m, mhb O s m -> forall x, P <= x < P + N -> shad x < FR \/ FR + 1560 <= shad x.
Proof using HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB LAWS LFC LSA L_cmono L_cown.
  intros O s m HB x Hx. pose proof HB as (_ & _ & _ & CL & _).
  pose proof mgeo as (SPR & SB & _ & _ & G0 & GS & GL & GU & _ & ARMG & USP).
  pose proof (mesp O s m HB) as ES.
  assert (CI : client c s (wz msp) P N) by (eapply L_cmono; [exact CL| rewrite USP; lia]).
  pose proof (mcl_at O s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia)) as CW.
  destruct (Z_lt_le_dec (shad x) FR) as [H|H]; [left; exact H|].
  destruct (Z_lt_le_dec (shad x) (FR + 1560)) as [H'|H']; [| right; exact H'].
  exfalso. exact (LSA c s m O (wz msp) tp lo P N FR 1560 x ES CI CW Hx ltac:(lia)).
Qed.

(** A callee call at the callees' sp, for any footprint X inside the frame and its shadow that misses the free
    stack's and the input's shadow (RtM2WholeA's ws_call, whose X lay in [FR + 416, FR + 488)). *)
Lemma mcall : forall O O' s s' m m' X,
  mhb O s m -> frame c s s' m m' (wz msp) X -> env c s' m' O' (wz msp) tp lo ->
  (forall x, outside [sha_of FR 1568; (FR, FR + 1568)] x -> outside X x) ->
  (forall a, lo <= a -> a + 8 <= msp -> outside X (shad a)) ->
  (forall x, P <= x < P + N -> outside X (shad x)) ->
  (forall a, msp <= a < bv_unsigned sp0 -> ~ outside X a ->
     wview psegs m' (wa a) <> None /\ exists b, mrd psegs m' (wa a) = Some b) ->
  mhb O' s' m' /\ agree_outK X mkept m m'.
Proof using CLAWS HDIN HE0 HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB LAWS LF8 LF9 LFC LFF LSF LSFREE L_cmono L_cown.
  intros O O' s s' m m' X HB F E' XIN XFR XIN2 XRW.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof CLAWS as (L_cfr & L_ckeep & L_cstk).
  pose proof (mesp O s m HB) as ES.
  pose proof (mcl_at O s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia)) as CW.
  assert (CI : client c s (wz msp) P N) by (eapply L_cmono; [exact CL| rewrite USP; lia]).
  assert (FX : frame c s s' m m' sp0 [sha_of FR 1568; (FR, FR + 1568)]).
  { eapply L_fmono; [exact F| rewrite USP; lia|]. exact XIN. }
  split.
  - split; [|split; [|split; [|split; [|split]]]].
    + eapply ret_env; [exact LAWS| exact E'| exact HE0| rewrite USP; lia|].
      eapply stk_call; [exact LAWS| | exact F| rewrite USP; exact XRW].
      rewrite USP. pose proof (L_stk _ _ _ _ _ _ _ E) as ST.
      exact (proj2 (stk_split psegs m lo msp (bv_unsigned sp0) ST ltac:(lia))).
    + eapply L_ftr; [exact FRA| exact (mm_up _ _ _ _ FX)].
    + intros a Ha1 Ha2 Ha3.
      eapply LSFREE; [exact ES| exact F| exact Ha1| rewrite USP; exact Ha2| exact Ha3| exact (XFR a Ha1 Ha2)|
                      exact (ZF a Ha1 Ha2 Ha3)].
    + eapply L_cfr; [exact FX| exact CL].
    + apply (acc_keep m m' P N); [| exact AC]. intros x Hx.
      eapply LSF; [exact F| exact CI| exact Hx| exact (XIN2 x Hx)].
    + split.
      * destruct ARM as [R|(EFK & FR0 & FFR & D1 & D2 & D3)]; [left; exact R|].
        right. split; [exact EFK|]. split; [exact FR0|].
        split; [exact (LFF c s s' m m' (wz msp) X FR F FFR)|]. split; [exact D1| split; [exact D2| exact D3]].
      * (* r12: the slot stays held (the call's footprint lies in the frame and its shadow) *)
        eapply (mm_held O O' s s' m m' (wz msp) (wz msp) X E E' ARM HLD F).
        assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
        assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196))
          by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
        intros x Hx. apply XIN. rewrite SOF. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & _).
        split; [exact H2| split; [exact H1| exact I]].
  - intros x HK HO. unfold mkept in HK.
    assert (XE : wa (bv_unsigned x) = x) by (unfold wa; apply Z_to_bv_bv_unsigned).
    destruct HK as [H|[H|[H|[H|H]]]].
    + eapply L_above; [exact F| rewrite USP; exact H| exact HO].
    + eapply L_ckeep; [exact F| exact CW| lia| exact HO].
    + set (y := FR + 8 * (bv_unsigned x - shad FR)).
      assert (SY : shad y = bv_unsigned x) by (unfold y; rewrite pca_shad_add8; lia).
      pose proof (LSF c s s' m m' (wz msp) X FR 1560 y F CW ltac:(unfold y; lia) ltac:(rewrite SY; exact HO)) as R.
      rewrite SY, XE in R. exact R.
    + destruct H as [K0 Hx].
      destruct ARMG as [(_ & ESP & LF)|(K1 & _)]; [| lia].
      assert (CF : client c s (wz msp) FR 1568) by (eapply L_cown; [exact E| rewrite USP; lia| lia]).
      assert (SY : shad (FR + 1560) = bv_unsigned x)
        by (replace (FR + 1560) with (FR + 8 * 195) by lia; rewrite pca_shad_add8; lia).
      pose proof (LSF c s s' m m' (wz msp) X FR 1568 (FR + 1560) F CF ltac:(lia) ltac:(rewrite SY; exact HO)) as R.
      rewrite SY, XE in R. exact R.
    + eapply L_ckeep; [exact F| exact CI| lia| exact HO].
Qed.

(** the first instance: a footprint inside the frame's first 1560 bytes *)
Lemma mcall_fr : forall O O' s s' m m' X,
  mhb O s m -> frame c s s' m m' (wz msp) X -> env c s' m' O' (wz msp) tp lo ->
  Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1560) X ->
  (forall a, msp <= a < bv_unsigned sp0 -> ~ outside X a ->
     wview psegs m' (wa a) <> None /\ exists b, mrd psegs m' (wa a) = Some b) ->
  mhb O' s' m' /\ agree_outK X mkept m m'.
Proof using CLAWS HDIN HE0 HFK HGEO HLEN HLO0 HLOS HLOSP HN HP HPN HS1 HSHF HSHL HSPB LAWS LF8 LF9 LFC LFF LSA LSF LSFREE L_cmono L_cown.
  intros O O' s s' m m' X HB F E' HX XRW.
  eapply mcall; [exact HB| exact F| exact E'| | | | exact XRW].
  - intros x Hx. cbn [outside sha_of] in Hx. apply (ws_out_iv X FR (FR + 1560)); [exact HX| lia].
  - intros a Ha1 Ha2. apply (ws_out_iv X FR (FR + 1560)); [exact HX| exact (mfree_fr O s m HB a Ha1 Ha2)].
  - intros x Hx. apply (ws_out_iv X FR (FR + 1560)); [exact HX| exact (min_fr O s m HB x Hx)].
Qed.

(** the second instance: a footprint inside the frame's 196 shadow bytes (the releases) *)
Lemma mcall_sh : forall O O' s s' m m' X,
  mhb O s m -> frame c s s' m m' (wz msp) X -> env c s' m' O' (wz msp) tp lo ->
  Forall (fun iv => shad FR <= fst iv /\ snd iv <= shad FR + 196) X ->
  mhb O' s' m' /\ agree_outK X mkept m m'.
Proof using CLAWS HDIN HE0 HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB LAWS LF8 LF9 LFC LFF LSF LSFREE L_cmono L_cown.
  intros O O' s s' m m' X HB F E' HX.
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196)) by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
  eapply mcall; [exact HB| exact F| exact E'| | | |].
  - intros x Hx. rewrite SOF in Hx. cbn [outside] in Hx. apply (ws_out_iv X (shad FR) (shad FR + 196)); [exact HX| lia].
  - intros a Ha1 Ha2. apply (ws_out_iv X (shad FR) (shad FR + 196)); [exact HX|].
    destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & FR0 & _)];
      [pose proof (wa_sh_out FR a F8 ltac:(lia))| pose proof (wa_sh_out FR a F8 ltac:(lia))]; lia.
  - intros x Hx. apply (ws_out_iv X (shad FR) (shad FR + 196)); [exact HX|].
    pose proof (wa_sh_out FR x F8 ltac:(lia)). lia.
  - intros a Ha HO. exfalso. apply HO. apply (ws_out_iv X (shad FR) (shad FR + 196)); [exact HX| lia].
Qed.

(* r12: moved up from section 5 (mrel reads it) *)
Lemma msp0_utop : forall m, stk psegs m lo (bv_unsigned sp0) -> mem_inv psegs m -> bv_unsigned sp0 <= UTOP.
Proof using HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB.
  intros m (_ & _ & H) MI. pose proof mgeo as (SPR & _).
  destruct (H (bv_unsigned sp0 - 1) ltac:(lia)) as [HW _].
  pose proof (wview_below psegs m (wa (bv_unsigned sp0 - 1)) MI HW) as HB.
  rewrite wa_unsigned in HB by lia. lia.
Qed.

(** r12: __asan_stack_free's step on the fake arm: its footprint is the frame's 196 shadow bytes and the slot's
    runtime cells.  After it the slot is released, so the walk keeps mhb's other pieces (env at sp0, the frame from
    the entry, the free stack's zero shadow) and the agreement on the kept region, not mhb itself *)
Lemma mrel : forall O O' s s' m m',
  mhb O s m -> frame c s s' m m' (wz msp) ([(shad FR, shad FR + 196)] ++ ffcells c FR) ->
  env c s' m' O' (wz msp) tp lo -> FK <> 0 ->
  env c s' m' O' sp0 tp lo
  /\ frame c s00 s' m00 m' sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsA ffcells c FK FR)
  /\ zfree m' lo msp /\ agree_outK ([(shad FR, shad FR + 196)] ++ ffcells c FR) mkept m m'.
Proof using CLAWS HDIN HE0 HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB LAWS LF9 LFC LSF LSFREE L_cmono L_cown.
  intros O O' s s' m m' HB F E' K0.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof CLAWS as (L_cfr & L_ckeep & L_cstk).
  pose proof (mesp O s m HB) as ES.
  pose proof (mcl_at O s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia)) as CW.
  assert (CI : client c s (wz msp) P N) by (eapply L_cmono; [exact CL| rewrite USP; lia]).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196)) by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
  pose proof ARM as ARM'.
  destruct ARM' as [(K1 & _)|(EFK & FR0 & FFR & _)]; [exfalso; lia|].
  pose proof (msp0_utop m (L_stk _ _ _ _ _ _ _ E) (L_mi _ _ _ _ _ _ _ E)) as UT.
  (* the cells: at or above lo nothing, no shadow byte of user space (LF9) *)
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
      exact (proj2 (stk_split psegs m lo msp (bv_unsigned sp0) ST ltac:(lia))).
    + intros a Ha HO. exfalso. apply HO. apply outside_app_fs; [cbn [outside]; split; [lia| exact I]|].
      apply OC. left. lia.
  - eapply L_ftr; [exact FRA| exact FX].
  - intros a Ha1 Ha2 Ha3.
    eapply LSFREE; [exact ES| exact F| exact Ha1| rewrite USP; exact Ha2| exact Ha3| | exact (ZF a Ha1 Ha2 Ha3)].
    apply outside_app_fs.
    + cbn [outside]. split; [| exact I]. pose proof (wa_sh_out FR a F8 ltac:(lia)). lia.
    + apply OC. right. exists a. split; [lia| reflexivity].
  - intros x HK HO. unfold mkept in HK.
    assert (XE : wa (bv_unsigned x) = x) by (unfold wa; apply Z_to_bv_bv_unsigned).
    destruct HK as [H|[H|[H|[H|H]]]].
    + eapply L_above; [exact F| rewrite USP; exact H| exact HO].
    + eapply L_ckeep; [exact F| exact CW| lia| exact HO].
    + set (y := FR + 8 * (bv_unsigned x - shad FR)).
      assert (SY : shad y = bv_unsigned x) by (unfold y; rewrite pca_shad_add8; lia).
      pose proof (LSF c s s' m m' (wz msp) _ FR 1560 y F CW ltac:(unfold y; lia) ltac:(rewrite SY; exact HO)) as R.
      rewrite SY, XE in R. exact R.
    + destruct H as [K2 Hx]. exfalso. lia.
    + eapply L_ckeep; [exact F| exact CI| lia| exact HO].
Qed.

(** A harness write: shadow bytes of its frame (LA6), then bytes of the frame's first 1560 (own write on the real
    arm, client write on the fake arm) -- RtM2WholeA's ws_write on the whole client part of the frame. *)
Lemma mwrite : forall O s m m' Wsh Wc,
  mhb O s m -> munch (Wsh ++ Wc) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => shad FR <= fst iv /\ snd iv <= shad FR + 195) Wsh ->
  Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1560) Wc ->
  mhb O s m' /\ agree_outK (Wsh ++ Wc) mkept m m'.
Proof using HDIN HFK HGEO HLEN HLO0 HLOS HLOSP HN HP HPN HS1 HSHF HSHL HSPB LAWS LF8 LF9 LFC LSA LSOWN L_cmono L_cown.
  intros O s m m' Wsh Wc HB MU WM MI' HS HC.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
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
  { eapply (mm_held O O s s m m' sp0 sp0 _ E E2 ARM HLD F12).
    intros x Hx. rewrite SOF. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & _).
    split; [exact H2| split; [exact H1| exact I]]. }
  split.
  - split; [exact E2|]. split; [eapply L_ftr; [exact FRA| exact (mm_up _ _ _ _ F12)]|].
    split; [|split; [exact CL|split; [|split; [exact ARM| exact HLD']]]].
    + intros a Ha1 Ha2 Ha3. eapply zshR_munch; [exact (ZF a Ha1 Ha2 Ha3)| exact MU|]. change (Z.of_nat 1) with 1.
      apply ws_dj_app.
      * apply (ws_dj Wsh (shad FR) (shad FR + 195)); [exact HS|].
        destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & _)];
          [pose proof (wa_sh_out FR a F8 ltac:(lia))| pose proof (wa_sh_out FR a F8 ltac:(lia))]; lia.
      * apply (ws_dj Wc FR (FR + 1560)); [exact HC|].
        pose proof (mfree_fr O s m HB a Ha1 Ha2). lia.
    + eapply acc_munch; [exact MU| | exact AC]. intros i Hi. apply ws_dj_app.
      * apply (ws_dj Wsh (shad FR) (shad FR + 195)); [exact HS|].
        pose proof (wa_sh_out FR (P + i) F8 ltac:(lia)). lia.
      * apply (ws_dj Wc FR (FR + 1560)); [exact HC|].
        pose proof (min_fr O s m HB (P + i) ltac:(lia)). lia.
  - apply ao_munchK. exact MU.
Qed.

Lemma mao_tr : forall W (m1 m2 m3 : mem), agree_outK W mkept m1 m2 -> agree_outK W mkept m2 m3 ->
  agree_outK W mkept m1 m3.
Proof using Type. intros W m1 m2 m3 H1 H2 x HK HO. rewrite (H2 x HK HO). exact (H1 x HK HO). Qed.

Lemma mao_sub : forall W W' (m m' : mem), agree_outK W mkept m m' -> (forall x, outside W' x -> outside W x) ->
  agree_outK W' mkept m m'.
Proof using Type. intros W W' m m' H S x HK HO. exact (H x HK (S _ HO)). Qed.

(** ** 2. The harness's cells between its calls *)

Definition msv : list cell := m3a_saves rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x.

(** the locals and the saves at S1, as ri_preA has them *)
Definition mtop (m : mem) : Prop :=
  rw_cells psegs m S1 (m3a_top_end (bv_unsigned sp0 - 192 - S1) jA (wz (FR + 688)) (wz (FR + 512)) (wz (FR + 528))
                         (wz (FR + 416)) (wz FR) (wz (FR + 1072 + 48)) (wz (FR + 1072)) (wz FR) (wz P) (wz N) jg msv).

(** the cells no call and no harness write touches until W13: the top, the frame's first word, the plan, the
    frame's shadow (byte 195 on the real arm only), the data *)
Definition mcells (m : mem) : Prop :=
  mtop m /\ (exists x0 : word, rw_cells psegs m FR [C8 x0]) /\ plan_cellsA m (FR + 1072) pl
  /\ rw_cells psegs m (shad FR) (firstn 195 m3a_sh_run)
  /\ (FK = 0 -> rw_cells psegs m (shad FR + 195) (skipn 195 m3a_sh_run))
  /\ ro_cells psegs m P (map C1 rest)
  (* v6 (appended): the local at S1 holds FK (ri_preA's appended conjunct), for W10f / W10s and W13 *)
  /\ ro_cells psegs m S1 [C8 (wz FK)].

Lemma mtop_size : Z.of_nat (cells_size (m3a_top_end (bv_unsigned sp0 - 192 - S1) jA (wz (FR + 688)) (wz (FR + 512))
                         (wz (FR + 528)) (wz (FR + 416)) (wz FR) (wz (FR + 1072 + 48)) (wz (FR + 1072)) (wz FR) (wz P)
                         (wz N) jg msv))
  = bv_unsigned sp0 - S1.
Proof using HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB.
  pose proof mgeo as (SPR & SB & _). rewrite wa_top_size by lia. unfold msv, m3a_saves. cbn [cells_size csize]. lia.
Qed.

(** the plan's cells across an agreement that misses them (RtM2WholeA's ws_plan_ao over mkept) *)
Lemma ws_plan_ao' : forall W (m m' : mem), agree_outK W mkept m m' -> disjoint_from W (FR + 1072) 432 ->
  plan_cellsA m (FR + 1072) pl -> plan_cellsA m' (FR + 1072) pl.
Proof using HLEN HLOS HN HPN.
  intros W m m' AO D (P1 & P2 & P3 & P4 & P5).
  assert (K : forall x, FR + 1072 <= x < FR + 1072 + 432 -> mkept x) by (intros x Hx; unfold mkept; lia).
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

(** a footprint in the frame's cells [FR + 16, FR + 1072) misses every carried cell *)
Lemma mcells_ao : forall W (m m' : mem), agree_outK W mkept m m' -> mcells m ->
  Forall (fun iv => FR + 16 <= fst iv /\ snd iv <= FR + 1072) W -> mcells m'.
Proof using HDIN HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB.
  intros W m m' AO (TOP & (x0 & HD) & PLC & SH & SH5 & DAT & SL) HW.
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  assert (SHA : shad FR + 196 <= FR \/ FR + 1568 <= shad FR).
  { unfold m3a_apart in G7. pose proof (G7 (shad FR, 196) (FR, 1568) ltac:(left; reflexivity) ltac:(left; reflexivity)) as H.
    cbn [fst snd] in H. lia. }
  split; [|split; [|split; [|split; [|split; [|split]]]]].
  - unfold mtop in *. eapply ao_carryK; [exact AO| exact TOP| |]; rewrite mtop_size.
    + intros x Hx. unfold mkept. left. lia.
    + apply (ws_dj W (FR + 16) (FR + 1072)); [exact HW| lia].
  - exists x0. eapply ao_carryK; [exact AO| exact HD| |]; cbn [cells_size csize].
    + intros x Hx. unfold mkept. right; left. lia.
    + apply (ws_dj W (FR + 16) (FR + 1072)); [exact HW| lia].
  - eapply ws_plan_ao'; [exact AO| | exact PLC]. apply (ws_dj W (FR + 16) (FR + 1072)); [exact HW| lia].
  - eapply ao_carryK; [exact AO| exact SH| |];
      (assert (E175 : Z.of_nat (cells_size (firstn 195 m3a_sh_run)) = 195) by (vm_compute; reflexivity)); rewrite E175.
    + intros x Hx. unfold mkept. right; right; left. lia.
    + apply (ws_dj W (FR + 16) (FR + 1072)); [exact HW| lia].
  - intros K0. specialize (SH5 K0). eapply ao_carryK; [exact AO| exact SH5| |];
      (assert (E1 : Z.of_nat (cells_size (skipn 195 m3a_sh_run)) = 1) by (vm_compute; reflexivity)); rewrite E1.
    + intros x Hx. unfold mkept. right; right; right; left. split; [exact K0| lia].
    + apply (ws_dj W (FR + 16) (FR + 1072)); [exact HW| lia].
  - eapply ws_ao_ro; [exact AO| exact DAT| |]; rewrite lfa_c1_size; replace (Z.of_nat (length rest)) with N by lia.
    + intros x Hx. unfold mkept. right; right; right; right. lia.
    + apply (ws_dj W (FR + 16) (FR + 1072)); [exact HW| lia].
  - eapply ws_ao_ro; [exact AO| exact SL| |]; cbn [cells_size csize].
    + intros x Hx. unfold mkept. left. lia.
    + eapply ws_dj; [exact HW| lia].
Qed.

(** a call whose footprint lies in the run (run_init, deflate_step, run_end; stream_done's is empty) keeps mhb and
    the cells, given the run's 320 bytes writable after it *)
Lemma mrun_call : forall O O' s s' m m' X (j : list byte),
  mhb O s m -> mcells m -> frame c s s' m m' (wz msp) X -> env c s' m' O' (wz msp) tp lo ->
  Forall (fun iv => FR + 32 <= fst iv /\ snd iv <= FR + 352) X ->
  rw_cells psegs m' (FR + 32) [CB 320 j] ->
  mhb O' s' m' /\ mcells m'.
Proof using CLAWS HDIN HE0 HFK HGEO HLEN HLO0 HLOS HLOSP HN HP HPN HS1 HSHF HSHL HSPB LAWS LF8 LF9 LFC LFF LSA LSF LSFREE L_cmono L_cown.
  intros O O' s s' m m' X j HB MC F E' HX J.
  assert (HX1 : Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1560) X).
  { eapply Forall_impl; [| exact HX]. intros [l h]; cbn [fst snd]; lia. }
  assert (HX2 : Forall (fun iv => FR + 16 <= fst iv /\ snd iv <= FR + 1072) X).
  { eapply Forall_impl; [| exact HX]. intros [l h]; cbn [fst snd]; lia. }
  destruct (mcall_fr O O' s s' m m' X HB F E' HX1) as [HB' AO].
  - intros a Ha HO. apply (ws_rwc_rw m' (FR + 32) [CB 320 j] J). cbn [cells_size csize].
    destruct (Z_lt_le_dec a (FR + 32)) as [L|L]; [exfalso; apply HO; apply (ws_out_iv X (FR + 32) (FR + 352)); [exact HX| lia]|].
    destruct (Z_lt_le_dec a (FR + 352)) as [L'|L']; [lia|].
    exfalso; apply HO; apply (ws_out_iv X (FR + 32) (FR + 352)); [exact HX| lia].
  - split; [exact HB'| exact (mcells_ao X m m' AO MC HX2)].
Qed.

(** the run's 40 and the plan's 54 zero shadow granules, from the frame's shadow as ri_preA has it *)
Lemma msh_split : firstn 195 m3a_sh_run =
  map C1 (firstn 4 m3a_sh_in) ++ map C1 (repeat z8 40) ++ map C1 (firstn 90 (skipn 44 m3a_sh_in))
  ++ map C1 (repeat z8 54) ++ map C1 (firstn 7 (skipn 188 m3a_sh_in)).
Proof using Type. vm_compute. reflexivity. Qed.

Lemma msh_zsh : forall m, FR mod 8 = 0 -> rw_cells psegs m (shad FR) (firstn 195 m3a_sh_run) ->
  zshR psegs m (FR + 32) 40 /\ zshR psegs m (FR + 1072) 54.
Proof using HLEN.
  intros m F8 H. rewrite msh_split in H.
  apply rwc_app in H. destruct H as [_ H]. apply rwc_app in H. destruct H as [H40 H].
  apply rwc_app in H. destruct H as [_ H]. apply rwc_app in H. destruct H as [H54 _].
  rewrite !lfa_c1_size in H40, H54. rewrite !lfa_c1_size in H54.
  unfold zshR. split.
  - replace (shad (FR + 32)) with (shad FR + Z.of_nat (length (firstn 4 m3a_sh_in)))
      by (replace (FR + 32) with (FR + 8 * 4) by lia; rewrite pca_shad_add8; vm_compute (length _); lia).
    destruct H40 as [[_ Hb] _]. rewrite ws_cells_bytes_c1 in Hb. exact Hb.
  - replace (shad (FR + 1072)) with (shad FR + Z.of_nat (length (firstn 4 m3a_sh_in)) + Z.of_nat (length (repeat z8 40))
                                     + Z.of_nat (length (firstn 90 (skipn 44 m3a_sh_in))))
      by (replace (FR + 1072) with (FR + 8 * 134) by lia; rewrite pca_shad_add8; vm_compute (length _); lia).
    destruct H54 as [[_ Hb] _]. rewrite ws_cells_bytes_c1 in Hb. exact Hb.
Qed.

Lemma mrsha : forall m, mcells m -> rsha m (FR + 32) (FR + 1072).
Proof using HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB.
  intros m (_ & _ & _ & SH & _).
  pose proof mgeo as (_ & _ & _ & F32 & _).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  destruct (msh_zsh m F8 SH) as [Z1 Z2].
  split; (split; [Z.div_mod_to_equations; lia| assumption]).
Qed.

(** ** 3. The run between the harness's calls *)

Lemma mebind : forall {A B} (m : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs m s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (e_bind e m f) s Q ms.
Proof using MON.
  intros A B m f s Q ms H. destruct MON as (EB & _). rewrite (EB _ _ m f).
  eapply implM_bind; [exact H| intros a s' ms' H'; exact H'].
Qed.

Lemma meret : forall {A} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (e_ret e a) s Q ms.
Proof using MON. intros A a s Q ms H. destruct MON as (_ & ER & _). rewrite ER. apply implM_ret. exact H. Qed.

Lemma meabort : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM psegs (e_abort e) s Q ms.
Proof using MON. intros A s Q ms. destruct MON as (_ & _ & _ & EA). rewrite EA. apply implM_unr. Qed.

Lemma meunr : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM psegs (e_unr e) s Q ms.
Proof using MON. intros A s Q ms. destruct MON as (_ & _ & EU & _). rewrite EU. apply implM_unr. Qed.

(** the harness with the run [r] between its calls: mhb with the run owning [rown r], the run's core at
    R = FR + 32 (its plan at FR + 1072), its comparison source against the data at [P], its 320 bytes, the cells *)
Definition mhm (r : mrun z) (s : St) (m : mem) : Prop :=
  mhb (rown r) s m /\ rcore r s m (FR + 32) (FR + 1072) /\ es_relA addr (m_es z r) P m (FR + 32)
  /\ es_whole (m_es z r) (map (fun b => bv_unsigned b) rest)
  /\ (exists j : list byte, rw_cells psegs m (FR + 32) [CB 320 j]) /\ m_iin z r = [] /\ mcells m.

Lemma mlen : rlen (map (fun b => bv_unsigned b) rest) = N.
Proof using HLEN HLOS HN HPN. unfold rlen. rewrite length_map. lia. Qed.

(** deflate_step(&r, Q, |p|, fl, room) from its call, to its return with mhm again *)
Lemma mds_call : forall (fuel : nat) (r : mrun z) (s : St) (m : mem) (p : list Z) (Q Pn fl room : Z)
    (K : bool * mrun z -> St -> machine_state -> Prop)
    (ra t0 t1 t2 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32),
  rlen p = Pn -> mhm r s m -> frm0 fc ->
  bytes_at psegs m Q (zbytes p) -> Forall (fun x => 0 <= x < 256) p -> P <= Q -> Q + rlen p <= P + N ->
  0 <= fl <= 5 -> 1 <= room <= RT_PIECE_MAX -> rlen p <= RT_PIECE_MAX ->
  zc_itout z (m_is z r) = es_off (m_es z r) -> 0 <= zc_dtin z (m_ds z r) <= Q - P ->
  (forall (res : bool * mrun z) (s' : St) (m' : mem)
          (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (Fr' : bvmap 5 word) (fc' : bv 32),
     mhm (snd res) s' m' -> frm0 fc' ->
     zc_itout z (m_is z (snd res)) = es_off (m_es z (snd res)) -> 0 <= zc_dtin z (m_ds z (snd res)) <= Q + rlen p - P ->
     K res s' (MS (mkR ra (wz msp) gp tp t0' t1' t2' sp0 (wz S1) a0' a1' a2' a3' a4' a5' a6' a7' s2 (wz (shad FR)) s4 s5
                       s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') Fr' (ret_pc ra) fc' None m' (seg_rom psegs))) ->
  implM psegs (mdeflate_step e z pl fuel r p fl room) s K
    (MS (mkR ra (wz msp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 32)) (wz Q) (wz Pn) (wz fl) (wz room) a5 a6 a7
             s2 (wz (shad FR)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) Fr (wz rta_deflate_step_entry) fc None m
        (seg_rom psegs)).
Proof using CLAWS DEFSTEP HDIN HE0 HFK HGEO HHS HLEN HLO0 HLOS HLOSP HN HP HPN HPOK HS1 HSHF HSHL HSPB LAWS LF8 LF9 LFC LFF LSA LSF LSFREE L_cmono L_cown.
  intros fuel r s m p Q Pn fl room K ra t0 t1 t2 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc
    HPn HM FRM QB QR HQ1 HQ2 FLR RMR PR IO DT KH. subst Pn.
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  destruct HM as (HB & RC & ES & EW & J & II & MC).
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof MC as (TOP & HD & PLC & SH & SH5 & DAT & SLm).
  pose proof (HHS HDeflateStep) as HSD.
  pose proof mlen as LD.
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  eapply implM_mono.
  { apply (DEFSTEP [] pl fuel r (FR + 32) (FR + 1072) P Q (map (fun b => bv_unsigned b) rest) p fl room
             ra (wz msp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 32)) (wz Q) (wz (rlen p)) (wz fl) (wz room) a5 a6 a7
             s2 (wz (shad FR)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m c s lo).
    - exact (mesp _ s m HB).
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|].
      split; [exact RC|]. split; [exact ES|]. split; [exact EW|]. split; [exact PLC|]. split; [exact (proj1 HPOK)|].
      split; [rewrite ws_zbytes_map; apply ws_bytes_of_roc; exact DAT|].
      split; [apply ws_bytes_rng|].
      split; [rewrite LD; eapply L_cmono; [exact CL| rewrite USP; lia]|].
      split; [exact QB|]. split; [exact QR|]. split; [lia|]. split; [rewrite LD; lia|].
      split; [rewrite LD; unfold RT_RUN; lia|]. split; [lia|]. split; [rewrite USP, LD; lia|].
      split; [unfold RT_RUN; lia|]. split; [lia|]. split; [unfold RT_RUN; lia|].
      split; [lia|]. split; [lia|]. split; [exact FLR|]. split; [lia|]. split; [exact PR|].
      split; [exact IO|]. split; [exact DT|]. split; [exact II|]. split; [exact J|].
      split; [exact (mcl_at _ s m HB (FR + 32) RT_RUN ltac:(lia) ltac:(unfold RT_RUN; lia) ltac:(unfold RT_RUN; lia))|].
      split; [lia|]. split; [split; [Z.div_mod_to_equations; lia| exact (proj2 HPOK)]|].
      split; [exact (mrsha m MC)|].
      split; [exact (mcl_at _ s m HB (FR + 1072) 432 ltac:(lia) ltac:(lia) ltac:(lia))|].
      split; [rewrite LD; exact AC|].
      rewrite USP. apply ZF; [lia| lia| Z.div_mod_to_equations; lia].
    - rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros res s' ms' POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (RC1 & ES1 & EW1 & IO1 & DT1 & II1 & [j1 J1])).
  cbn [app] in ENV1.
  destruct (mrun_call (rown r) (rown (snd res)) s s' m m1 [(FR + 32, FR + 32 + RT_RUN)] j1 HB MC FRAME1 ENV1
              ltac:(constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor]) J1) as [HB1 MC1].
  apply KH; [| exact FRM1| exact IO1| exact DT1].
  split; [exact HB1|]. split; [exact RC1|]. split; [exact ES1|]. split; [exact EW1|].
  split; [exists j1; exact J1|]. split; [exact II1| exact MC1].
Qed.

(** the walks' disjointness of the frame, the spill area and the frame's shadow *)
Lemma mlenv : lma_env FR (bv_unsigned (wz S1)).
Proof using HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB.
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  rewrite US1. unfold lma_env.
  assert (SHA : shad FR + 196 <= FR \/ FR + 1568 <= shad FR).
  { pose proof (G7 (shad FR, 196) (FR, 1568) ltac:(left; reflexivity) ltac:(left; reflexivity)) as H.
    cbn [fst snd] in H. lia. }
  split; [lia|]. split; [lia|]. split; [exact G5|]. split; [lia|]. split; [lia|]. split; [lia|]. split; lia.
Qed.

(** the zero shadow of a step slot of the plan (3 granules at FR + 1120 + 24 j) *)
Lemma mslot_zsh : forall (m : mem) jj, mcells m -> 0 <= jj < 8 -> zshR psegs m (FR + 1120 + 24 * jj) 3.
Proof using HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB.
  intros m jj MC Hj. pose proof MC as (_ & _ & _ & SH & _).
  pose proof mgeo as (_ & _ & _ & F32 & G0 & _).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  destruct (msh_zsh m F8 SH) as [_ Z54].
  pose proof (zshR_sub m (FR + 1072) 54 (Z.to_nat (6 + 3 * jj)) 3 ltac:(Z.div_mod_to_equations; lia) ltac:(lia) Z54
                ltac:(lia)) as H.
  replace (FR + 1072 + 8 * Z.of_nat (Z.to_nat (6 + 3 * jj))) with (FR + 1120 + 24 * jj) in H by lia. exact H.
Qed.

(** ** 4. The deflate steps' loop, from deflate_step's return: the step just made ([K], its flush [FL]), the
    offset reached ([OFF]), whether an earlier step sent Z_FINISH ([fin]) (plain RtM2Mem's mem_loop) *)
Lemma memA_loop : forall (fuel : nat) (Q' : mrun z * nat * bool -> St -> machine_state -> Prop)
    (r : mrun z) (K : nat) (fin : bool) (FL OFF : Z)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  mhm r s m -> frm0 fc ->
  0 < OFF <= N -> Z.of_nat K < OFF -> 0 <= FL < 2 ^ 31 ->
  zc_itout z (m_is z r) = es_off (m_es z r) -> 0 <= zc_dtin z (m_ds z r) <= OFF ->
  (forall (r' : mrun z) (K' : nat) (fin' : bool) (FL' : Z) (s' : St) (m' : mem)
          (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (Fr' : bvmap 5 word) (fc' : bv 32),
     mhm r' s' m' -> frm0 fc' -> Z.of_nat K' < N -> 0 <= FL' < 2 ^ 31 ->
     zc_itout z (m_is z r') = es_off (m_es z r') -> 0 <= zc_dtin z (m_ds z r') <= N ->
     Q' (r', S K', fin' || (FL' =? 4)) s'
       (MS (mkR (wz lma_ret_ds) (wz msp) gp tp t0' t1' t2' sp0 (wz S1) a0' a1' a2' a3' a4' a5' a6' a7'
                (wz FL') (wz (shad FR)) (wz N) (wz SHB) (wz (FR + 32)) (wz N) (wz (Z.of_nat K')) (wz P)
                (wz 4) (wz (Z.b2z fin')) t3' t4' t5' t6') Fr' (wz lma_ret_ds) fc' None m' (seg_rom psegs))) ->
  implM psegs (mmem_loop e z pl fuel r (map (fun b => bv_unsigned b) rest) OFF (S K) (fin || (FL =? 4))) s Q'
    (MS (mkR (wz lma_ret_ds) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz FL) (wz (shad FR)) (wz OFF) (wz SHB) (wz (FR + 32)) (wz N) (wz (Z.of_nat K)) (wz P)
             (wz 4) (wz (Z.b2z fin)) t3 t4 t5 t6) Fr (wz lma_ret_ds) fc None m (seg_rom psegs)).
Proof using CLAWS DEFSTEP HDIN HE0 HFK HGEO HHS HLEN HLO0 HLOS HLOSP HN HP HPN HPOK HS1 HSHF HSHL HSPB LAWS LF8 LF9 LFC LFF LSA LSF LSFREE L_cmono L_cown MON.
  induction fuel as [|f IH];
    intros Q' r K fin FL OFF t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc s m HM FRM HOFF HK HFL HIO HDT KH.
  { cbn [mmem_loop]. apply meunr. }
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof mlen as LD.
  cbn [mmem_loop]. rewrite LD.
  destruct (Z.ltb_spec OFF N) as [LT|GE].
  2:{ (* the data is used up: the loop returns *)
    apply meret. apply evt_done.
    assert (OFFN : OFF = N) by lia. subst OFF.
    eapply KH; [exact HM| exact FRM| lia| exact HFL| exact HIO| lia]. }
  (* a step: piece := min (N - OFF) d.in, flush := Z_FINISH on the last piece when finish_last *)
  pose proof HM as (HB & RC & ES & EW & J & II & MC).
  pose proof MC as (TOP & HD & PLC & SH & SH5 & DAT & SLm).
  destruct (mdstep_slot m (FR + 1072) pl (S K) PLC (proj1 HPOK)) as (SLOT & (SIN & SOUT & SFL) & SF5 & NDR).
  set (st := nth (Nat.modulo (S K) (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH)) in *.
  assert (EST : dstep pl (S K) = st) by reflexivity. rewrite EST.
  set (piece := Z.min (N - OFF) (st_in st)).
  assert (PCR : 1 <= piece <= N - OFF) by (unfold piece; lia).
  destruct (mplan_flags m (FR + 1072) pl PLC) as [FL32 _].
  destruct (mtop_rd m S1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ TOP) as (R32 & R40 & R48 & R56).
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  pose proof (Z.mod_pos_bound (Z.of_nat K + 1) (Z.of_nat (p_nd pl)) ltac:(lia)) as RJ.
  (* W10l: on to deflate_step(&r, data + OFF, piece, flush, d.out) *)
  pose proof lma_w10l_proof as W10. unfold lma_w10l_stmt in W10.
  eapply implM_evt.
  { apply (W10 (wz lma_ret_ds) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) a0 a1 a2 a3 a4 a5 a6 a7 (wz (shad FR)) t3 t4 t5 t6
             Fr fc m N P (Z.of_nat K) (Z.b2z fin) FL OFF (Z.of_nat (p_nd pl)) (Z.b2z (p_finlast pl))
             (st_in st) (st_out st) (st_flush st) FR).
    all: first [exact mlenv| (sp_ar; lia)| (sp_ar; destruct fin; cbn; lia)| (sp_ar; destruct (p_finlast pl); cbn; lia)| idtac].
    - rewrite US1. replace (FR + 1120) with (FR + 1072 + 48) by lia. exact R48.
    - rewrite US1. exact R56.
    - replace (FR + 1104) with (FR + 1072 + 32) by lia. exact FL32.
    - eapply roc_eq; [exact SLOT| rewrite Nat2Z.inj_succ, <- Z.add_1_r; lia].
    - apply (mslot_zsh m _ MC). lia. }
  intros ms1 ->.
  (* the model's flush and piece, as the walk computes them *)
  assert (EFL : lma_flush (Z.b2z (p_finlast pl)) N OFF (st_in st) (st_flush st)
                = (if p_finlast pl && (OFF + piece =? N) then RZ_FINISH else st_flush st)).
  { unfold lma_flush, lma_piece. rewrite mflast_b2z. fold piece.
    rewrite (Z.add_comm piece OFF). reflexivity. }
  assert (EPC : lma_piece N OFF (st_in st) = piece) by reflexivity.
  rewrite EFL, EPC.
  set (fl := if p_finlast pl && (OFF + piece =? N) then RZ_FINISH else st_flush st) in *.
  assert (FLR : 0 <= fl <= 5) by (unfold fl; destruct (p_finlast pl && (OFF + piece =? N)); unfold RZ_FINISH; lia).
  assert (LP : rlen (firstn (Z.to_nat piece) (skipn (Z.to_nat OFF) (map (fun b => bv_unsigned b) rest))) = piece).
  { apply mrlen_piece; [lia| lia| rewrite LD; lia]. }
  apply mebind.
  eapply (mds_call f r s m _ (P + OFF) piece fl (st_out st)); [exact LP| exact HM| exact FRM| | | lia| | lia| | | | | ].
  - rewrite skipn_map, firstn_map. replace (P + OFF) with (P + Z.of_nat (Z.to_nat OFF)) by lia.
    apply mpiece_bytes; [exact DAT| lia].
  - rewrite skipn_map, firstn_map. apply ws_bytes_rng.
  - rewrite LP. lia.
  - unfold RT_PIECE_MAX in *. lia.
  - rewrite LP. unfold piece, RT_PIECE_MAX in *. lia.
  - exact HIO.
  - lia.
  - intros [go r'] s1 m1 t0b t1b t2b a0b a1b a2b a3b a4b a5b a6b a7b t3b t4b t5b t6b Fb fcb HM1 FRM1 IO1 DT1.
    cbn [snd] in HM1, IO1, DT1.
    rewrite ret_pc_even by (unfold lma_ret_ds; first [lia| reflexivity]).
    cbv beta iota.
    replace (Z.of_nat K + 1) with (Z.of_nat (S K)) by lia.
    rewrite ms6_b2z.
    replace (piece + OFF) with (OFF + piece) by lia.
    change ((fin || (FL =? 4)) || (fl =? RZ_FINISH)) with ((fin || (FL =? 4)) || (fl =? 4)).
    eapply IH; [exact HM1| exact FRM1| lia| lia| lia| exact IO1| rewrite LP in DT1; lia| exact KH].
Qed.

(** ** 5. The exit: W13's poisoning, the frame's release on either arm, W14's return *)

Hypothesis HZ0 : zfree m00 lo (bv_unsigned sp0).

(** a call refining [mret tt] (the two releases) is a step of the machine at the same model state *)
Lemma mret_evt : forall (Q : unit -> St -> machine_state -> Prop) s ms, implM psegs (mret tt) s Q ms -> evt psegs (Q tt s) ms.
Proof using Type. intros Q s ms H. exact H. Qed.

(** the free stack's shadow below sp0 at the return: below the callees' sp from mhb; the real frame from the shadow
    clear; the save frame [S1, sp0) from M3's entry zfree by LA1b at sp0 over the harness's frame (d5; on the fake
    arm (c) keeps the stack's shadow off the fake frame) *)
(* r12: stated over mhb's pieces it reads (env, the frame, the zero shadow, the arm), not mhb: after
   __asan_stack_free the slot is released, so mhb's held conjunct no longer holds *)
Lemma mzfree_end : forall s m, env c s m [] sp0 tp lo ->
  frame c s00 s m00 m sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsA ffcells c FK FR) -> zfree m lo msp -> marm s ->
  (FK = 0 -> rw_cells psegs m (shad FR) [CB 196 (repeat z8 196)]) ->
  zfree m lo (bv_unsigned sp0).
Proof using HDIN HE0 HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSHL HSPB HZ0 LAWS LF9 LSFREE.
  intros s m E FRA ZF ARM CLR a Ha1 Ha2 Ha3.
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & _).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  destruct (Z_le_gt_dec (a + 8) msp) as [IN|OUT]; [exact (ZF a Ha1 IN Ha3)|].
  assert (AM : msp <= a) by (Z.div_mod_to_equations; lia).
  destruct (Z_lt_le_dec a S1) as [AF|AS].
  - (* the real frame: its shadow cleared *)
    destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & _)]; [| lia].
    specialize (CLR K0).
    set (k := Z.to_nat ((a - FR) / 8)).
    assert (EA : a = FR + 8 * Z.of_nat k) by (unfold k; Z.div_mod_to_equations; lia).
    assert (KB : (k < 196)%nat) by (unfold k; Z.div_mod_to_equations; lia).
    pose proof (rwc_cut m (shad FR) 196 (repeat z8 196) k 1 CLR ltac:(lia)) as C1.
    rewrite (mrep1 z8 196 k KB) in C1.
    rewrite EA. apply ws_zsh1. rewrite pca_shad_add8. exact C1.
  - (* the save frame: LA1b at sp0 *)
    pose proof (L_stk _ _ _ _ _ _ _ E) as STK. pose proof (L_mi _ _ _ _ _ _ _ E) as MI.
    pose proof (msp0_utop m STK MI) as UT.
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

(** the save frame as W14 reads it: 88 bytes from sp0 - 192, then the 13 saves *)
Lemma mw14_cells : forall m, mtop m ->
  exists (x0 : word) (jk : list byte), rw_cells psegs m (bv_unsigned sp0 - 192) ([C8 x0; CB 80 jk] ++ msv).
Proof using HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB.
  intros m TOP. unfold mtop, m3a_top_end in TOP.
  pose proof mgeo as (SPR & SB & _).
  set (pad := bv_unsigned sp0 - 192 - S1) in *.
  change (CB 8 jA :: C8 (wz (FR + 688)) :: C8 (wz (FR + 512)) :: C8 (wz (FR + 528)) :: C8 (wz (FR + 416)) :: C8 (wz FR)
            :: C8 (wz (FR + 1072 + 48)) :: C8 (wz (FR + 1072))
            :: C8 (wz FR) :: C8 (wz P) :: C8 (wz N) :: CB (Z.to_nat pad) jg :: msv)
    with ([CB 8 jA; C8 (wz (FR + 688)); C8 (wz (FR + 512)); C8 (wz (FR + 528)); C8 (wz (FR + 416)); C8 (wz FR);
           C8 (wz (FR + 1072 + 48)); C8 (wz (FR + 1072));
           C8 (wz FR); C8 (wz P); C8 (wz N); CB (Z.to_nat pad) jg] ++ msv) in TOP.
  apply rwc_app in TOP. destruct TOP as [PRE SV].
  destruct (rw_cells_forget psegs m S1 _ PRE) as [junk J].
  cbn [cells_size csize] in J, SV.
  pose proof (rwc_cut m S1 _ junk (Z.to_nat pad) 88 J ltac:(lia)) as J88.
  destruct (ws_rwc_w8 m _ 88 _ 0 J88 ltac:(lia)) as [x0 X0].
  pose proof (rwc_cut m _ 88 _ 8 80 J88 ltac:(lia)) as J80.
  exists x0, (firstn 80 (skipn 8 (firstn 88 (skipn (Z.to_nat pad) junk)))).
  change ([C8 x0; CB 80 (firstn 80 (skipn 8 (firstn 88 (skipn (Z.to_nat pad) junk))))] ++ msv)
    with ([C8 x0] ++ [CB 80 (firstn 80 (skipn 8 (firstn 88 (skipn (Z.to_nat pad) junk))))] ++ msv).
  eapply rwc_join; [eapply rwc_eq; [exact X0| lia]| | cbn [cells_size csize]; reflexivity].
  eapply rwc_join; [eapply rwc_eq; [exact J80| lia]| | cbn [cells_size csize]; reflexivity].
  eapply rwc_eq; [exact SV| lia].
Qed.

(** From run_end's return: W13, the release, W14, the harness's return *)
Lemma mexit : forall (s : St) (m : mem) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32),
  mhb [] s m -> mcells m -> frm0 fc ->
  evt psegs (mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s)
    (MS (mkR (wz lma_ret_re) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz FK) s5 s6
             s7 s8 s9 s10 s11 t3 t4 t5 t6) Fr (wz lma_ret_re) fc None m (seg_rom psegs)).
Proof using CLAWS FSFREE HDIN HE0 HFK HFS HGEO HLEN HLO0 HLOS HLOSP HN HP HPN HREL HS1 HSHF HSHL HSPB HZ0 LAWS LF8 LF9 LFC LFF LSA LSF LSFREE LSOWN L_cmono L_cown SHCLR.
  intros s m t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc HB MC FRM.
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof MC as (TOP & [x0 HD] & PLC & SH & SH5 & DAT & SLm).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  destruct (msh_pieces m (shad FR) SH) as (P1 & P2 & P3 & P4 & P5).
  destruct (mtop_rd m S1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ TOP) as (R32 & R40 & _ & _).
  (* W13: the run's and the plan's shadow poisoned, the frame's magic retired, the release called *)
  pose proof lma_w13_proof as W13. unfold lma_w13_stmt in W13.
  eapply evt_cut.
  { apply (W13 (wz lma_ret_re) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 x0 (repeat z8 40) (repeat z8 54) Fr fc m FR FK).
    - exact mlenv.
    - exact P2.
    - exact P4.
    - exact HD.
    - rewrite US1. exact R40.
    - lia.
    - exact (L_mi _ _ _ _ _ _ _ E). }
  intros ms1 (m1 & -> & N40 & N54 & NHD & MU & WM & MI1).
  assert (SHL : shad FR + 196 <= lo) by exact HSHF.
  destruct (mwrite [] s m m1 [(shad FR + 4, shad FR + 44); (shad FR + 134, shad FR + 188)] [(FR, FR + 8)]
              HB MU WM MI1) as [HB1 AO1].
  { constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]. }
  { constructor; [cbn [fst snd]; lia| constructor]. }
  assert (SHA : shad FR + 196 <= FR \/ FR + 1568 <= shad FR).
  { pose proof (G7 (shad FR, 196) (FR, 1568) ltac:(left; reflexivity) ltac:(left; reflexivity)) as H.
    cbn [fst snd] in H. lia. }
  assert (TOP1 : mtop m1).
  { unfold mtop in *. eapply rw_cells_transport; [exact TOP| exact MU| exact WM|]. rewrite mtop_size.
    cbn [disjoint_from]. lia. }
  (* the release, by arm *)
  destruct (Z.eqb_spec FK 0) as [K0|K0].
  - (* the real arm: the shadow clear (__asan_set_shadow_00) zeroes the frame's 196 shadow bytes *)
    cbv iota.
    assert (P1' : rw_cells psegs m1 (shad FR) (map C1 (firstn 4 m3a_sh_in))).
    { eapply rw_cells_transport; [exact P1| exact MU| exact WM|]. rewrite lfa_c1_size. vm_compute (length _).
      cbn [disjoint_from]. lia. }
    assert (P3' : rw_cells psegs m1 (shad FR + 44) (map C1 (firstn 90 (skipn 44 m3a_sh_in)))).
    { eapply rw_cells_transport; [exact P3| exact MU| exact WM|]. rewrite lfa_c1_size. vm_compute (length _).
      cbn [disjoint_from]. lia. }
    assert (P5' : rw_cells psegs m1 (shad FR + 188) (map C1 (firstn 7 (skipn 188 m3a_sh_in)))).
    { eapply rw_cells_transport; [exact P5| exact MU| exact WM|]. rewrite lfa_c1_size. vm_compute (length _).
      cbn [disjoint_from]. lia. }
    assert (P6' : rw_cells psegs m1 (shad FR + 195) (skipn 195 m3a_sh_run)).
    { eapply rw_cells_transport; [exact (SH5 K0)| exact MU| exact WM|].
      assert (E1 : Z.of_nat (cells_size (skipn 195 m3a_sh_run)) = 1) by (vm_compute; reflexivity). rewrite E1.
      cbn [disjoint_from]. lia. }
    assert (A6 : rw_cells psegs m1 (shad FR)
                   (map C1 (firstn 4 m3a_sh_in) ++ [CB 40 (repeat (Z_to_bv 8 (-8)) 40)]
                    ++ map C1 (firstn 90 (skipn 44 m3a_sh_in)) ++ [CB 54 (repeat (Z_to_bv 8 (-8)) 54)]
                    ++ map C1 (firstn 7 (skipn 188 m3a_sh_in)) ++ skipn 195 m3a_sh_run)).
    { apply (rwc_join m1 (shad FR) (shad FR + 4)); [exact P1'| | vm_compute (cells_size _); lia].
      apply (rwc_join m1 (shad FR + 4) (shad FR + 44)); [exact N40| | cbn [cells_size csize]; lia].
      apply (rwc_join m1 (shad FR + 44) (shad FR + 134)); [exact P3'| | vm_compute (cells_size _); lia].
      apply (rwc_join m1 (shad FR + 134) (shad FR + 188)); [exact N54| | cbn [cells_size csize]; lia].
      apply (rwc_join m1 (shad FR + 188) (shad FR + 195)); [exact P5'| exact P6'| vm_compute (cells_size _); lia]. }
    destruct (rw_cells_forget psegs m1 (shad FR) _ A6) as [j176 J176].
    assert (Z176 : cells_size (map C1 (firstn 4 m3a_sh_in) ++ [CB 40 (repeat (Z_to_bv 8 (-8)) 40)]
                    ++ map C1 (firstn 90 (skipn 44 m3a_sh_in)) ++ [CB 54 (repeat (Z_to_bv 8 (-8)) 54)]
                    ++ map C1 (firstn 7 (skipn 188 m3a_sh_in)) ++ skipn 195 m3a_sh_run) = 196%nat)
      by (vm_compute; reflexivity).
    rewrite Z176 in J176.
    change (wz lma_real_release) with (wz rta_shclr_pc).
    eapply evt_cut.
    { eapply (mret_evt _ s).
      apply (SHCLR [] (shad FR) (wz lma_ret_rr) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) (wz (shad FR)) (wz 196)
               a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz FK) s5 s6 s7 s8 s9 s10 (wz FR) t3 t4 t5 t6 Fr fc m1 c s lo).
      - exact (mesp [] s m1 HB1).
      - split; [reflexivity|]. split; [reflexivity|]. unfold rta_ff_sh.
        split; [pose proof (pca_shad_mono 0 FR ltac:(lia)); unfold shad, SHB in *; lia|].
        split; [lia|]. split; [apply pca_shad_mono; lia|].
        (* r9: the cleared shadow is that of the 1568 client bytes at the callees' sp (= FR on the real arm) *)
        assert (MEQ : msp = FR) by (destruct ARMG as [(_ & ESP & _)|(K1 & _)]; [exact ESP| lia]).
        rewrite USP. split; [rewrite MEQ; reflexivity|]. split; [clear - G16; Z.div_mod_to_equations; lia|].
        split; [| exists j176; exact J176].
        pose proof HB1 as (HE1 & _). eapply L_cown; [exact HE1| rewrite USP; lia| unfold rta_ff_size; lia].
      - rewrite USP. lia.
      - rewrite USP. exact G16.
      - exact FRM. }
    intros ms2 POST.
    destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                      & m2 & -> & FRM2 & E2 & FR2 & KP2 & CLR).
    cbv beta in E2, CLR.
    destruct (mcall_sh [] [] s s m1 m2 [(shad FR, shad FR + rta_ff_sh)] HB1 FR2 E2) as [HB2 AO2].
    { constructor; [cbn [fst snd]; unfold rta_ff_sh; lia| constructor]. }
    assert (TOP2 : mtop m2).
    { unfold mtop in *. eapply ao_carryK; [exact AO2| exact TOP1| |]; rewrite mtop_size.
      - intros x Hx. unfold mkept. left. lia.
      - cbn [disjoint_from]. unfold rta_ff_sh. lia. }
    rewrite ret_pc_even by (unfold lma_ret_rr; first [lia| reflexivity]).
    destruct (mw14_cells m2 TOP2) as (y0 & jk & W14C).
    pose proof HB2 as (E3 & FRA3 & ZF3 & _ & _ & ARM3 & _).
    pose proof (L_stk _ _ _ _ _ _ _ E3) as STK3.
    pose proof lma_w14r_proof as W14. unfold lma_w14r_stmt in W14.
    eapply evt_cut.
    { apply (W14 (wz lma_ret_rr) (wz msp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b s2 (wz (shad FR))
               (wz FK) s5 s6 s7 s8 s9 s10 (wz FR) t3b t4b t5b t6b rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x y0 jk
               Fb fcb m2 lo).
      - exact (proj1 (stk_split psegs m2 lo (bv_unsigned sp0 - 192) (bv_unsigned sp0) STK3 ltac:(lia))).
      - lia.
      - lia.
      - exact W14C.
      - exact (L_mi _ _ _ _ _ _ _ E3). }
    intros ms3 (-> & _).
    apply evt_done. unfold mm_postA.
    (* r12: the real arm names no cells *)
    exists t0b, t1b, t2b, a1b, a2b, a3b, a4b, a5b, a6b, a7b, t3b, t4b, t5b, t6b, Fb, fcb, m2, FR, (@nil (Z * Z)).
    split; [rewrite Z_to_bv_bv_unsigned; reflexivity|]. split; [exact FRM2|]. split; [exact E3|].
    split; [replace (fcellsA ffcells c FK FR) with (@nil (Z * Z)) in FRA3 by (unfold fcellsA; rewrite K0; reflexivity);
            exact FRA3|].
    split; [apply (mzfree_end s m2 E3 FRA3 ZF3 ARM3); intros _; unfold rta_ff_sh in CLR; exact CLR|].
    split; [exact (HREL K0 s m2)|].
    (* r11 G5: the real frame lies in the free stack *)
    split; [right; destruct ARMG as [(_ & _ & LF)|(K1 & _)]; [split; [lia| split; [lia| reflexivity]]| lia]| lia].
  - (* the fake arm: __asan_stack_free(FR, 1568) *)
    cbv iota.
    assert (EFK : FK = FR) by (destruct HFK as [(K1 & _)|(K1 & _)]; [lia| exact K1]).
    rewrite EFK.
    assert (FFR : ffr c s FR) by (destruct ARM as [(K1 & _)|(_ & _ & FFR & _)]; [lia| exact FFR]).
    (* r12: the slot is held at the release (the walk's invariant) *)
    assert (HLD1 : ffheld c s m1 FR).
    { pose proof HB1 as (_ & _ & _ & _ & _ & _ & H1). destruct H1 as [K1|H1]; [exfalso; lia| exact H1]. }
    change (wz lma_fake_release) with (wz rta_fsfree_pc).
    eapply evt_cut.
    { eapply (mret_evt _ s).
      apply (FSFREE c [] FR (wz lma_ret_rf) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) (wz FR) (wz 1568)
               a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz FR) s5 s6 s7 s8 s9 s10 (wz FR) t3 t4 t5 t6 Fr fc m1 c s lo).
      - exact (mesp [] s m1 HB1).
      - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact FFR| exact HLD1].
      - rewrite USP. lia.
      - rewrite USP. exact G16.
      - exact FRM. }
    intros ms2 POST.
    destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                      & m2 & -> & FRM2 & E2 & FR2 & KP2 & REL).
    cbv beta in E2.
    (* r12: the release's footprint names the cells; the slot is released after it (mrel, not mcall_sh) *)
    destruct (mrel [] [] s s m1 m2 HB1 FR2 E2 K0) as (E3 & FRA3 & ZF3 & AO2).
    assert (TOP2 : mtop m2).
    { unfold mtop in *. eapply ao_carryK; [exact AO2| exact TOP1| |]; rewrite mtop_size.
      - intros x Hx. unfold mkept. left. lia.
      - apply ws_dj_app; [cbn [disjoint_from]; lia|].
        eapply (ffcells_dj env client ffr ffcells LF9); [exact (proj1 HB1)| exact FFR| lia]. }
    rewrite ret_pc_even by (unfold lma_ret_rf; first [lia| reflexivity]).
    destruct (mw14_cells m2 TOP2) as (y0 & jk & W14C).
    pose proof (L_stk _ _ _ _ _ _ _ E3) as STK3.
    pose proof lma_w14f_proof as W14. unfold lma_w14f_stmt in W14.
    eapply evt_cut.
    { apply (W14 (wz lma_ret_rf) (wz msp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b s2 (wz (shad FR))
               (wz FR) s5 s6 s7 s8 s9 s10 (wz FR) t3b t4b t5b t6b rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x y0 jk
               Fb fcb m2 lo).
      - exact (proj1 (stk_split psegs m2 lo (bv_unsigned sp0 - 192) (bv_unsigned sp0) STK3 ltac:(lia))).
      - lia.
      - lia.
      - exact W14C.
      - exact (L_mi _ _ _ _ _ _ _ E3). }
    intros ms3 (-> & _).
    apply evt_done. unfold mm_postA.
    (* r12: the fake arm names the slot's cells *)
    exists t0b, t1b, t2b, a1b, a2b, a3b, a4b, a5b, a6b, a7b, t3b, t4b, t5b, t6b, Fb, fcb, m2, FR, (ffcells c FR).
    assert (FCK : fcellsA ffcells c FK FR = ffcells c FR)
      by (unfold fcellsA; destruct (Z.eqb_spec FK 0); [lia| reflexivity]).
    split; [rewrite Z_to_bv_bv_unsigned; reflexivity|]. split; [exact FRM2|]. split; [exact E3|].
    split; [rewrite FCK in FRA3; exact FRA3|].
    split; [apply (mzfree_end s m2 E3 FRA3 ZF3 ARM); intros K1; lia|].
    split; [exact REL|].
    (* r11 G5: the frame is the handed-out fake frame; r12: with its cells *)
    split; [left; split; [exact FFR| reflexivity]| lia].
Qed.

(** ** 6. stream_done, the check that every byte was compared, run_end, the exit *)

(** a call with an empty footprint (stream_done) keeps mhm *)
Lemma mread_call : forall r s s' m m', mhm r s m -> frame c s s' m m' (wz msp) [] ->
  env c s' m' (rown r) (wz msp) tp lo -> rcore r s' m' (FR + 32) (FR + 1072) -> mhm r s' m'.
Proof using CLAWS HDIN HE0 HFK HGEO HLEN HLO0 HLOS HLOSP HN HP HPN HS1 HSHF HSHL HSPB LAWS LF8 LF9 LFC LFF LSA LSF LSFREE L_cmono L_cown.
  intros r s s' m m' (HB & RC & ES & EW & [j J] & II & MC) F E' RC'.
  destruct (mcall_fr (rown r) (rown r) s s' m m' [] HB F E' ltac:(constructor)) as [HB' AO].
  { intros a _ HO. exfalso. apply HO. exact I. }
  split; [exact HB'|]. split; [exact RC'|].
  split.
  { destruct (m_es z r) as [exp off| fd eb buf]; cbn [es_whole] in EW; [| contradiction].
    cbn [es_relA] in ES |- *. destruct ES as (C1 & C2 & R3).
    split; [| split; [| exact R3]].
    - eapply ao_carryK; [exact AO| exact C1| | cbn [disjoint_from]; exact I].
      cbn [cells_size csize]. intros x Hx. unfold mkept. right; left. lia.
    - eapply ao_carryK; [exact AO| exact C2| | cbn [disjoint_from]; exact I].
      cbn [cells_size csize]. intros x Hx. unfold mkept. right; left. lia. }
  split; [exact EW|].
  split; [exists j; eapply ao_carryK; [exact AO| exact J| | cbn [disjoint_from]; exact I];
          cbn [cells_size csize]; intros x Hx; unfold mkept; right; left; lia|].
  split; [exact II| exact (mcells_ao [] m m' AO MC ltac:(constructor))].
Qed.

(** From stream_done's call: stream_done, the check exp_off = len (W12), run_end, the exit.  [N7] is the length the
    registers carry (0 in the no-data path, whose W9z states it literally) *)
Lemma memA_sd : forall (N7 : Z) (r : mrun z) (s : St) (m : mem)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32),
  N7 = N -> mhm r s m -> frm0 fc ->
  implM psegs (e_bind e (mstream_done e z r N) (fun _ =>
                e_bind e (match m_es z r with
                          | MWhole _ off => if off =? N then e_ret e tt else e_abort e
                          | MFile _ _ _ => e_ret e tt
                          end)
                  (fun _ => mrun_end e z r true)))
    s (fun _ s' ms' => evt psegs (mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                                    s9x s10x s11x s') ms')
    (MS (mkR (wz lma_ret_sd) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 32)) (wz N7) a2 a3 a4 a5 a6 a7
             s2 (wz (shad FR)) (wz FK) s5 (wz (FR + 32)) (wz N7) s8 s9 s10 s11 t3 t4 t5 t6) Fr (wz rta_stream_done_entry) fc
        None m (seg_rom psegs)).
Proof using CLAWS FSFREE HDIN HE0 HFK HFS HGEO HHS HLEN HLO0 HLOS HLOSP HN HP HPN HREL HS1 HSHF HSHL HSPB HZ0 LAWS LF8 LF9 LFC LFF LSA LSF LSFREE LSOWN L_cmono L_cown MON RUNEND SDONE SHCLR.
  intros N7 r s m t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s5 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc HN7 HM FRM. subst N7.
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof HM as (HB & RC & ES & EW & J & II & MC).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  (* stream_done: reads the core *)
  apply mebind. eapply implM_mono.
  { apply (SDONE [] r (FR + 32) (FR + 1072) N (wz lma_ret_sd) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 32)) (wz N)
             a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz FK) s5 (wz (FR + 32)) (wz N) s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m c s lo).
    - exact (mesp _ s m HB).
    - split; [reflexivity|]. split; [reflexivity|]. split; [exact RC|]. split; [lia|]. split; [lia|].
      split; [unfold RT_RUN; lia|]. split; [exact (proj1 (mrsha m MC))|].
      exact (mcl_at _ s m HB (FR + 32) RT_RUN ltac:(lia) ltac:(unfold RT_RUN; lia) ltac:(unfold RT_RUN; lia)).
    - rewrite USP. pose proof (HHS HStreamDone). lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & RC1).
  cbn [app] in ENV1.
  pose proof (mread_call r s s1 m m1 HM FRAME1 ENV1 RC1) as HM1.
  rewrite ret_pc_even by (unfold lma_ret_sd; first [lia| reflexivity]).
  cbv beta.
  destruct HM1 as (HB1 & RC1' & ES1 & EW1 & J1 & II1 & MC1).
  (* the comparison                    mode against the data *)
  destruct (m_es z r) as [exp off| fd eb buf] eqn:EES; cbn [es_whole] in EW1; [| contradiction].
  subst exp. cbn [es_relA] in ES1. destruct ES1 as (C1 & C2 & OFFR & PE0 & PEN).
  destruct (Z.eqb_spec off N) as [OK|NO].
  2:{ apply mebind. apply meabort. }
  subst off.
  change [C8 (wz P); C8 (wz (rlen (map (fun b => bv_unsigned b) rest))); C8 (wz N); C4 (wz (-1))]
    with ([C8 (wz P); C8 (wz (rlen (map (fun b => bv_unsigned b) rest)))] ++ [C8 (wz N)] ++ [C4 (wz (-1))]) in C1.
  apply rwc_app in C1. destruct C1 as [_ C1']. apply rwc_app in C1'. destruct C1' as [OFFC _].
  (* W12: on to run_end(&r, 1) *)
  pose proof lma_w12_proof as W12. unfold lma_w12_stmt in W12.
  eapply implM_evt.
  { apply (W12 (wz lma_ret_sd) (wz msp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
             s2 (wz (shad FR)) (wz FK) s5 s8 s9 s10 s11 t3b t4b t5b t6b Fb fcb m1 N FR); [exact mlenv| | lia].
    eapply roc_eq; [exact (proj1 OFFC)| cbn [cells_size csize]; lia]. }
  intros ms2 ->.
  apply mebind. apply meret. apply evt_done.
  (* run_end: ends both streams, frees the buffers; the run owns nothing after it *)
  eapply implM_mono.
  { apply (RUNEND [] r (FR + 32) (FR + 1072) true (wz lma_ret_re) (wz msp) gp tp t0b t1b t2b sp0 (wz S1) (wz (FR + 32))
             (wz 1) a2b a3b a4b a5b a6b a7b s2 (wz (shad FR)) (wz FK) s5 (wz (FR + 32)) (wz N) s8 s9 s10 s11
             t3b t4b t5b t6b Fb fcb m1 c s1 lo).
    - exact (mesp _ s1 m1 HB1).
    - split; [reflexivity|]. split; [reflexivity|]. split; [exact RC1'|]. split; [lia|].
      split; [unfold RT_RUN; lia|]. split; [exact J1|].
      split; [split; [exact (mcl_at _ s1 m1 HB1 (FR + 32) RT_RUN ltac:(lia) ltac:(unfold RT_RUN; lia)
                                ltac:(unfold RT_RUN; lia))| Z.div_mod_to_equations; lia]|].
      exact (proj1 (mrsha m1 MC1)).
    - rewrite USP. pose proof (HHS HRunEnd). lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [] s2' ms3 POST.
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & [j2 J2]).
  cbv beta in ENV2.
  destruct (mrun_call (rown r) [] s1 s2' m1 m2 [(FR + 32, FR + 32 + RT_ES)] j2 HB1 MC1 FRAME2 ENV2
              ltac:(constructor; [cbn [fst snd]; unfold RT_ES; lia| constructor]) J2) as [HB2 MC2].
  rewrite ret_pc_even by (unfold lma_ret_re; first [lia| reflexivity]).
  exact (mexit s2' m2 t0c t1c t2c a0c a1c a2c a3c a4c a5c a6c a7c s2 s5 (wz (FR + 32)) (wz N) s8 s9 s10 s11
           t3c t4c t5c t6c Fc fcc HB2 MC2 FRM2).
Qed.

(** ** 7. The closing step (Z_FINISH with no input), from deflate_step's call, then the end *)
Lemma memA_close : forall (fuel : nat) (N7 : Z) (r : mrun z) (QE room : Z)
    (t0 t1 t2 a5 a6 a7 s2 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  N7 = N -> 1 <= room <= RT_PIECE_MAX -> QE = P + N ->
  zc_itout z (m_is z r) = es_off (m_es z r) -> 0 <= zc_dtin z (m_ds z r) <= N -> mhm r s m -> frm0 fc ->
  implM psegs (e_bind e (e_bind e (mdeflate_step e z pl fuel r [] RZ_FINISH room)
                                    (fun x => match x with (_, r0) => e_ret e r0 end))
                 (fun r2 => e_bind e (mstream_done e z r2 N) (fun _ =>
                              e_bind e (match m_es z r2 with
                                        | MWhole _ off => if off =? N then e_ret e tt else e_abort e
                                        | MFile _ _ _ => e_ret e tt
                                        end)
                                (fun _ => mrun_end e z r2 true))))
    s (fun _ s' ms' => evt psegs (mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                                    s9x s10x s11x s') ms')
    (MS (mkR (wz lma_ret_dsf) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 32)) (wz QE) (wz 0) (wz 4) (wz room) a5 a6 a7
             s2 (wz (shad FR)) (wz FK) s5 (wz (FR + 32)) (wz N7) s8 s9 s10 s11 t3 t4 t5 t6) Fr (wz rta_deflate_step_entry) fc
        None m (seg_rom psegs)).
Proof using CLAWS DEFSTEP FSFREE HDIN HE0 HFK HFS HGEO HHS HLEN HLO0 HLOS HLOSP HN HP HPN HPOK HREL HS1 HSHF HSHL HSPB HZ0 LAWS LF8 LF9 LFC LFF LSA LSF LSFREE LSOWN L_cmono L_cown MON RUNEND SDONE SHCLR.
  intros fuel N7 r QE room t0 t1 t2 a5 a6 a7 s2 s5 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc s m HN7 HRM HQE HIO HDT HM FRM.
  subst QE.
  apply mebind. apply mebind.
  eapply (mds_call fuel r s m [] (P + N) 0 RZ_FINISH room); [reflexivity| exact HM| exact FRM| | constructor| lia| | | |
                                                              | exact HIO| |].
  - unfold bytes_at. cbn [zbytes map length]. split; [lia| split; [lia| intros i Hi; lia]].
  - change (rlen (@nil Z)) with 0. lia.
  - unfold RZ_FINISH. lia.
  - exact HRM.
  - change (rlen (@nil Z)) with 0. unfold RT_PIECE_MAX. lia.
  - lia.
  - intros [go r'] s1 m1 t0b t1b t2b a0b a1b a2b a3b a4b a5b a6b a7b t3b t4b t5b t6b Fb fcb HM1 FRM1 IO1 DT1.
    cbn [snd] in HM1.
    rewrite ret_pc_even by (unfold lma_ret_dsf; first [lia| reflexivity]).
    cbv beta iota. apply meret. apply evt_done.
    (* W11: on to stream_done(&r, len) *)
    pose proof lma_w11_proof as W11. unfold lma_w11_stmt in W11.
    eapply implM_evt.
    { apply (W11 (wz lma_ret_dsf) (wz msp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
               s2 (wz (shad FR)) (wz FK) s5 s8 s9 s10 s11 t3b t4b t5b t6b Fb fcb m1 N7 FR). exact mlenv. }
    intros ms2 ->.
    exact (memA_sd N7 r' s1 m1 t0b t1b t2b a2b a3b a4b a5b a6b a7b s2 s5 s8 s9 s10 s11 t3b t4b t5b t6b Fb fcb
             HN7 HM1 FRM1).
Qed.

(** ** 8. From run_init's call: run_init, W9l / W9z, the first step, the loop, its two exits *)
Lemma mmain : forall (fuel : nat) (s : St) (m : mem)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s8 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (jf : list byte),
  mhb [] s m -> frm0 fc -> mtop m ->
  rw_cells psegs m FR ([C8 (wz 0x41b58ab3); C8 (wz m3a_desc); C8 (wz m3a_entry_pc)] ++ [CB 1048 jf]) ->
  plan_cellsA m (FR + 1072) pl -> rw_cells psegs m (shad FR) (firstn 195 m3a_sh_run) ->
  (FK = 0 -> rw_cells psegs m (shad FR + 195) (skipn 195 m3a_sh_run)) -> ro_cells psegs m P (map C1 rest) ->
  ro_cells psegs m S1 [C8 (wz FK)] ->
  implM psegs (mstream_mem e z pl fuel (map (fun b => bv_unsigned b) rest)) s
    (fun _ s' ms' => evt psegs (mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                                    s9x s10x s11x s') ms')
    (MS (mkR (wz m3a_ret_ri) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 32)) (wz (FR + 1072)) a2 a3 a4 a5 a6 a7
             s2 (wz (shad FR)) (wz FK) (wz SHB) (wz (FR + 32)) (wz N) s8 (wz P) s10 (wz FR) t3 t4 t5 t6)
        Fr (wz rta_run_init_entry) fc None m (seg_rom psegs)).
Proof using CLAWS DEFSTEP FSFREE HDIN HE0 HFK HFS HGEO HHS HLEN HLO0 HLOS HLOSP HN HP HPN HPOK HREL HS1 HSHF HSHL HSPB HZ0 LAWS LF8 LF9 LFC LFF LSA LSF LSFREE LSOWN L_cmono L_cown MON RCE RCX ROE RUNEND RUNINIT SDONE SHCLR.
  intros fuel s m t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s8 s10 t3 t4 t5 t6 Fr fc jf HB FRM TOP HDR PLC SH SH5 DAT SLm.
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  pose proof mlen as LD.
  apply rwc_app in HDR. destruct HDR as [HDR0 HJF].
  assert (HD : exists x0 : word, rw_cells psegs m FR [C8 x0]).
  { change [C8 (wz 0x41b58ab3); C8 (wz m3a_desc); C8 (wz m3a_entry_pc)] with ([C8 (wz 0x41b58ab3)] ++ [C8 (wz m3a_desc); C8 (wz m3a_entry_pc)])
      in HDR0.
    apply rwc_app in HDR0. destruct HDR0 as [H _]. exists (wz 0x41b58ab3). exact H. }
  assert (JF : rw_cells psegs m (FR + 24) [CB 1048 jf]) by (eapply rwc_eq; [exact HJF| cbn [cells_size csize]; lia]).
  assert (JR : rw_cells psegs m (FR + 32) [CB 320 (firstn 320 (skipn 8 jf))])
    by (eapply rwc_eq; [exact (rwc_cut m (FR + 24) 1048 jf 8 320 JF ltac:(lia))| lia]).
  assert (MC : mcells m) by (split; [exact TOP| split; [exact HD| split; [exact PLC| split; [exact SH| split; [exact SH5| split; [exact DAT| exact SLm]]]]]]).
  unfold mstream_mem.
  (* run_init *)
  apply mebind. eapply implM_mono.
  { apply (RUNINIT [] pl (FR + 32) (FR + 1072) (wz m3a_ret_ri) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 32))
             (wz (FR + 1072)) a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz FK) (wz SHB) (wz (FR + 32)) (wz N) s8 (wz P) s10 (wz FR)
             t3 t4 t5 t6 Fr fc m c s lo).
    - exact (mesp [] s m HB).
    - split; [reflexivity|]. split; [reflexivity|]. split; [exists (firstn 320 (skipn 8 jf)); exact JR|].
      split; [exact PLC|]. split; [exact (proj1 HPOK)|]. unfold RT_RUN.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
      split; [exact (mcl_at [] s m HB (FR + 32) 320 ltac:(lia) ltac:(lia) ltac:(lia))|].
      split; [Z.div_mod_to_equations; lia|].
      split; [exact (mrsha m MC)| exact (mcl_at [] s m HB (FR + 1072) 432 ltac:(lia) ltac:(lia) ltac:(lia))].
    - rewrite USP. pose proof (HHS HRunInit). lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros r0 s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (RC0 & ES0 & EES0 & IO0 & DT0 & II0 & [j0 J0])).
  cbv beta in ENV1. cbn [app] in ENV1.
  destruct (mrun_call [] (rown r0) s s1 m m1 [(FR + 32, FR + 32 + RT_RUN)] j0 HB MC FRAME1 ENV1
              ltac:(constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor]) J0) as [HB1 MC1].
  pose proof MC1 as (TOP1 & HD1 & PLC1 & SH1 & SH51 & DAT1 & SLm1).
  rewrite ret_pc_even by (unfold m3a_ret_ri; first [lia| reflexivity]).
  cbv beta. rewrite LD.
  (* the run's comparison source as run_init leaves it: exp = NULL, exp_n = 0, exp_off = 0, efd = -1 *)
  rewrite EES0 in ES0. cbn [es_relA] in ES0. destruct ES0 as (C1 & C2 & _ & _ & _).
  change [C8 (wz 0); C8 (wz (rlen (@nil Z))); C8 (wz 0); C4 (wz (-1))]
    with ([C8 (wz 0); C8 (wz (rlen (@nil Z)))] ++ [C8 (wz 0); C4 (wz (-1))]) in C1.
  apply rwc_app in C1. destruct C1 as [C1a C1b]. cbn [cells_size csize] in C1b.
  (* the owned blocks lie apart from the frame's client bytes *)
  assert (OWNA : Forall (fun iv => FR + 1560 <= fst iv \/ snd iv <= FR) (fp_of addr (rown r0))).
  { pose proof (L_csep _ _ _ _ _ _ _ FR 1560 (mesp _ s1 m1 HB1) (mcl_at _ s1 m1 HB1 FR 1560 ltac:(lia) ltac:(lia) ltac:(lia)))
      as H.
    eapply Forall_impl; [| exact H]. intros [l h]; cbn [fst snd]; lia. }
  (* the harness's write of exp / exp_n keeps the core and gives the comparison source over the data *)
  assert (AFTER9 : forall m2, munch [(FR + 296, FR + 312)] m1 m2 -> wmono psegs m1 m2 -> mem_inv psegs m2 ->
             rw_cells psegs m2 (FR + 296) [C8 (wz P); C8 (wz N)] ->
             mhm (mset_es z r0 (MWhole (map (fun b => bv_unsigned b) rest) 0)) s1 m2).
  { intros m2 MU WM MI CW.
    destruct (mwrite (rown r0) s1 m1 m2 [] [(FR + 296, FR + 312)] HB1 MU WM MI ltac:(constructor)
                ltac:(constructor; [cbn [fst snd]; lia| constructor])) as [HB2 AO2].
    split; [rewrite ROE; exact HB2|].
    split.
    { apply RCE. eapply RCX; [exact RC0| exact MU| exact WM| exact MI|].
      unfold apart_iv. constructor; [| constructor].
      constructor; [cbn [fst snd]; unfold RT_ES; lia|].
      eapply Forall_impl; [| exact OWNA]. intros [l h]; cbn [fst snd]; lia. }
    split.
    { cbn [m_es mset_es es_relA]. rewrite LD. split; [|split; [|split; [|split]]].
      - change [C8 (wz P); C8 (wz N); C8 (wz 0); C4 (wz (-1))] with ([C8 (wz P); C8 (wz N)] ++ [C8 (wz 0); C4 (wz (-1))]).
        eapply rwc_join;
          [ eapply rwc_eq; [exact CW| lia]
          | eapply rw_cells_transport; [exact C1b| exact MU| exact WM| cbn [cells_size csize disjoint_from]; lia]
          | cbn [cells_size csize]; lia].
      - eapply rw_cells_transport; [exact C2| exact MU| exact WM| cbn [cells_size csize disjoint_from]; lia].
      - lia.
      - exact HP.
      - lia. }
    split; [cbn [m_es mset_es es_whole]; reflexivity|].
    split.
    { pose proof (rwc_cut m1 (FR + 32) 320 j0 0 264 J0 ltac:(lia)) as JA.
      pose proof (rwc_cut m1 (FR + 32) 320 j0 280 40 J0 ltac:(lia)) as JB.
      assert (JA' : rw_cells psegs m2 (FR + 32) [CB 264 (firstn 264 (skipn 0 j0))]).
      { eapply rw_cells_transport; [eapply rwc_eq; [exact JA| lia]| exact MU| exact WM| cbn [cells_size csize disjoint_from]; lia]. }
      assert (JB' : rw_cells psegs m2 (FR + 312) [CB 40 (firstn 40 (skipn 280 j0))]).
      { eapply rw_cells_transport; [eapply rwc_eq; [exact JB| lia]| exact MU| exact WM| cbn [cells_size csize disjoint_from]; lia]. }
      assert (J3 : rw_cells psegs m2 (FR + 32) ([CB 264 (firstn 264 (skipn 0 j0))] ++ [C8 (wz P); C8 (wz N)]
                                                 ++ [CB 40 (firstn 40 (skipn 280 j0))])).
      { apply (rwc_join m2 (FR + 32) (FR + 296)); [exact JA'| | cbn [cells_size csize]; lia].
        apply (rwc_join m2 (FR + 296) (FR + 312)); [exact CW| exact JB'| cbn [cells_size csize]; lia]. }
      destruct (rw_cells_forget psegs m2 (FR + 32) _ J3) as [jj JJ]. cbn [cells_size csize app] in JJ.
      exists jj. exact JJ. }
    split; [cbn [m_iin mset_es]; exact II0|].
    exact (mcells_ao [(FR + 296, FR + 312)] m1 m2 AO2 MC1 ltac:(constructor; [cbn [fst snd]; lia| constructor])). }
  destruct fuel as [|f].
  { apply mebind. cbn [mmem_loop]. apply meunr. }
  destruct (mtop_rd m1 S1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ TOP1) as (_ & _ & R48 & R56).
  destruct (mplan_flags m1 (FR + 1072) pl PLC1) as [FL32 FL36].
  destruct (mdstep_slot m1 (FR + 1072) pl 0 PLC1 (proj1 HPOK)) as (SLOT0 & (SIN0 & SOUT0 & SFL0) & SF50 & NDR).
  set (st0 := nth (Nat.modulo 0 (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH)) in *.
  change (Z.of_nat 0) with 0 in SLOT0. rewrite Z.mod_0_l in SLOT0 by lia. rewrite Z.mul_0_r, Z.add_0_r in SLOT0.
  pose proof (mslot_zsh m1 0 MC1 ltac:(lia)) as ZS0. rewrite Z.mul_0_r, Z.add_0_r in ZS0.
  destruct (Z.eq_dec N 0) as [N0|NP].
  - (* no data: no loop step; the closing step *)
    assert (WN : wz N = wz 0) by (rewrite N0; reflexivity). rewrite WN.
    pose proof lma_w9z_proof as W9Z. unfold lma_w9z_stmt in W9Z.
    eapply implM_evt.
    { apply (W9Z (wz m3a_ret_ri) (wz msp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b s2 (wz (shad FR))
               (wz FK) s8 s10 (wz FR) t3b t4b t5b t6b (wz 0) (wz (rlen (@nil Z))) Fb fcb m1 P (Z.of_nat (p_nd pl)) (st_out st0) FR).
      - exact mlenv.
      - eapply rwc_eq; [exact C1a| lia].
      - rewrite US1. exact R56.
      - replace (FR + 1108) with (FR + 1072 + 36) by lia. exact FL36.
      - replace (FR + 1128) with (FR + 1072 + 48 + 8) by lia. exact (mslot_out _ _ _ _ _ SLOT0).
      - pose proof (zshR_sub m1 (FR + 1120) 3 1 1 ltac:(Z.div_mod_to_equations; lia) ltac:(lia) ZS0 ltac:(lia)) as H.
        replace (FR + 1120 + 8 * Z.of_nat 1) with (FR + 1128) in H by lia. exact H.
      - lia.
      - lia.
      - lia.
      - exact (L_mi _ _ _ _ _ _ _ (proj1 HB1)). }
    intros ms2 (m2 & -> & CW & MU & WM & MI).
    rewrite <- WN in CW.
    pose proof (AFTER9 m2 MU WM MI CW) as HM2.
    apply mebind. cbn [mmem_loop]. rewrite LD.
    replace (0 <? N) with false by (rewrite N0; reflexivity). cbv beta iota zeta.
    apply meret. apply evt_done. cbv beta iota.
    eapply (memA_close (S f) 0 _ (P + 0) (st_out st0)); [lia| unfold RT_PIECE_MAX; lia| lia| | | exact HM2| exact FRM1].
    + cbn [m_is m_es mset_es es_off]. exact IO0.
    + cbn [m_ds mset_es]. lia.
  - (* data: W9l, the first step, then the loop *)
    pose proof lma_w9l_proof as W9L. unfold lma_w9l_stmt in W9L.
    eapply implM_evt.
    { apply (W9L (wz m3a_ret_ri) (wz msp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b s2 (wz (shad FR))
               (wz FK) s8 s10 (wz FR) t3b t4b t5b t6b (wz 0) (wz (rlen (@nil Z))) Fb fcb m1 N P (Z.of_nat (p_nd pl))
               (Z.b2z (p_finlast pl)) (st_in st0) (st_out st0) (st_flush st0) FR).
      all: first [exact mlenv| (sp_ar; lia)| (sp_ar; destruct (p_finlast pl); cbn; lia)| idtac].
      - eapply rwc_eq; [exact C1a| lia].
      - rewrite US1. replace (FR + 1120) with (FR + 1072 + 48) by lia. exact R48.
      - rewrite US1. exact R56.
      - replace (FR + 1104) with (FR + 1072 + 32) by lia. exact FL32.
      - replace (FR + 1120) with (FR + 1072 + 48) by lia. exact SLOT0.
      - exact ZS0.
      - exact (L_mi _ _ _ _ _ _ _ (proj1 HB1)). }
    intros ms2 (m2 & -> & CW & MU & WM & MI).
    pose proof (AFTER9 m2 MU WM MI CW) as HM2.
    apply mebind. cbn [mmem_loop]. rewrite LD.
    destruct (Z.ltb_spec 0 N) as [_|NN]; [| lia].
    assert (EST : dstep pl 0 = st0) by reflexivity. rewrite EST.
    set (piece := Z.min (N - 0) (st_in st0)).
    assert (PCR : 1 <= piece <= N) by (unfold piece; lia).
    assert (EFL : lma_flush (Z.b2z (p_finlast pl)) N 0 (st_in st0) (st_flush st0)
                  = (if p_finlast pl && (0 + piece =? N) then RZ_FINISH else st_flush st0)).
    { unfold lma_flush, lma_piece. rewrite mflast_b2z. fold piece.
      rewrite (Z.add_comm piece 0). reflexivity. }
    assert (EPC : lma_piece N 0 (st_in st0) = piece) by reflexivity.
    rewrite EFL, EPC.
    set (fl := if p_finlast pl && (0 + piece =? N) then RZ_FINISH else st_flush st0) in *.
    assert (FLR : 0 <= fl <= 5) by (unfold fl; destruct (p_finlast pl && (0 + piece =? N)); unfold RZ_FINISH; lia).
    assert (LP : rlen (firstn (Z.to_nat piece) (skipn (Z.to_nat 0) (map (fun b => bv_unsigned b) rest))) = piece).
    { apply mrlen_piece; [lia| lia| rewrite LD; lia]. }
    pose proof HM2 as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & DAT2 & _)).
    apply mebind.
    eapply (mds_call f _ s1 m2 _ (P + 0) piece fl (st_out st0)); [exact LP| exact HM2| exact FRM1| | | lia| | lia| | | | | ].
    + rewrite skipn_map, firstn_map. replace (P + 0) with (P + Z.of_nat (Z.to_nat 0)) by lia.
      apply mpiece_bytes; [exact DAT2| lia].
    + rewrite skipn_map, firstn_map. apply ws_bytes_rng.
    + rewrite LP. lia.
    + unfold RT_PIECE_MAX in *. lia.
    + rewrite LP. unfold piece, RT_PIECE_MAX in *. lia.
    + cbn [m_is m_es mset_es es_off]. exact IO0.
    + cbn [m_ds mset_es]. lia.
    + intros [go r'] s3 m3 t0c t1c t2c a0c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c Fc fcc HM3 FRM3 IO3 DT3.
      cbn [snd] in HM3, IO3, DT3.
      rewrite ret_pc_even by (unfold lma_ret_ds; first [lia| reflexivity]).
      cbv beta iota.
      rewrite Z.add_0_l, Z.add_0_r.
      change (false || (fl =? RZ_FINISH)) with (false || (fl =? 4)).
      eapply (memA_loop f _ r' 0%nat false fl piece); [exact HM3| exact FRM3| lia| cbn; lia| lia| exact IO3|
                                                       rewrite LP in DT3; lia|].
      (* the loop's exit: OFF = N *)
      intros r4 K4 fin4 FL4 s4' m4 t0d t1d t2d a0d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d Fd fcd HM4 FRM4 HK4 HFL4
        HIO4 HDT4.
      cbv beta iota.
      destruct (fin4 || (FL4 =? 4)) eqn:EF.
      * (* Z_FINISH sent: W10s, on to stream_done *)
        pose proof HM4 as (_ & _ & _ & _ & _ & _ & MC4s). pose proof MC4s as (_ & _ & _ & _ & _ & _ & SLm4s).
        assert (US1s : bv_unsigned (wz S1) = S1) by exact US1.
        pose proof lma_w10s_proof as W10S. unfold lma_w10s_stmt in W10S.
        eapply implM_evt.
        { apply (W10S (wz lma_ret_ds) (wz msp) gp tp t0d t1d t2d sp0 (wz S1) a0d a1d a2d a3d a4d a5d a6d a7d (wz (shad FR))
                   (wz SHB) t3d t4d t5d t6d (wz FK) Fd fcd m4 N P (Z.of_nat K4) (Z.b2z fin4) FL4 FR);
            first [exact mlenv| (rewrite US1s; exact SLm4s)| lia| (destruct fin4; cbn; lia)|
                   (rewrite ms6_b2z, EF; reflexivity)]. }
        intros ms5 ->.
        cbv beta iota. apply mebind. apply meret. apply evt_done. cbv beta.
        exact (memA_sd N r4 s4' m4 t0d t1d t2d a2d (wz N) a4d a5d a6d a7d (wz FL4) (wz SHB) (wz (Z.of_nat K4 + 1))
                 (wz P) (wz 4) (wz 1) t3d t4d t5d t6d Fd fcd eq_refl HM4 FRM4).
      * (* no Z_FINISH yet: W10f, the closing step *)
        apply orb_false_iff in EF. destruct EF as [EF1 EF2]. subst fin4. apply Z.eqb_neq in EF2.
        pose proof HM4 as (HB4 & _ & _ & _ & _ & _ & MC4).
        pose proof MC4 as (TOP4 & _ & PLC4 & _).
        pose proof MC4 as (_ & _ & _ & _ & _ & _ & SLm4).
        destruct (mdstep_slot m4 (FR + 1072) pl (S K4) PLC4 (proj1 HPOK)) as (SLOT4 & (SIN4 & SOUT4 & SFL4) & _ & NDR4).
        destruct (mplan_flags m4 (FR + 1072) pl PLC4) as [_ FL36'].
        destruct (mtop_rd m4 S1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ TOP4) as (_ & _ & _ & R56').
        pose proof (Z.mod_pos_bound (Z.of_nat K4 + 1) (Z.of_nat (p_nd pl)) ltac:(lia)) as RJ.
        pose proof lma_w10f_proof as W10F. unfold lma_w10f_stmt in W10F.
        eapply implM_evt.
        { apply (W10F (wz lma_ret_ds) (wz msp) gp tp t0d t1d t2d sp0 (wz S1) a0d a1d a2d a3d a4d a5d a6d a7d (wz (shad FR))
                   t3d t4d t5d t6d (wz FK) Fd fcd m4 N P (Z.of_nat K4) FL4 (Z.of_nat (p_nd pl))
                   (st_out (nth (Nat.modulo (S K4) (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH))) FR).
          all: first [exact mlenv| (sp_ar; lia)| idtac].
          - rewrite US1. exact R56'.
          - rewrite US1. exact SLm4.
          - replace (FR + 1108) with (FR + 1072 + 36) by lia. exact FL36'.
          - replace (FR + 24 * ((Z.of_nat K4 + 1) mod Z.of_nat (p_nd pl)) + 1128)
              with (FR + 1072 + 48 + 24 * (Z.of_nat (S K4) mod Z.of_nat (p_nd pl)) + 8)
              by (rewrite Nat2Z.inj_succ, <- Z.add_1_r; lia).
            eapply mslot_out. exact SLOT4.
          - pose proof (mslot_zsh m4 ((Z.of_nat K4 + 1) mod Z.of_nat (p_nd pl)) MC4 ltac:(lia)) as Z3.
            pose proof (zshR_sub m4 (FR + 1120 + 24 * ((Z.of_nat K4 + 1) mod Z.of_nat (p_nd pl))) 3 1 1
                          ltac:(Z.div_mod_to_equations; lia) ltac:(lia) Z3 ltac:(lia)) as H.
            replace (FR + 1120 + 24 * ((Z.of_nat K4 + 1) mod Z.of_nat (p_nd pl)) + 8 * Z.of_nat 1)
              with (FR + 24 * ((Z.of_nat K4 + 1) mod Z.of_nat (p_nd pl)) + 1128) in H by lia.
            exact H. }
        intros ms5 ->.
        cbv beta iota.
        eapply (memA_close (S f) N r4 (P + N) (st_out (nth (Nat.modulo (S K4) (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH))));
          [reflexivity| unfold RT_PIECE_MAX; lia| reflexivity| exact HIO4| exact HDT4| exact HM4| exact FRM4].
Qed.

End SmallM.

(** the shadow of every address below sp lies below lo (RtM2WholeA's wa_shl_env, restated in this Section) *)
Lemma mshl_env : forall c s m (sp tp : word) lo, env c s m [] sp tp lo -> 0 <= lo < bv_unsigned sp ->
  forall x, 0 <= x < bv_unsigned sp -> shad x < lo.
Proof using LAWS LSP L_cown.
  intros c s m sp tp lo E HL x Hx.
  pose proof LAWS as (L_mi & _ & _ & _ & _ & L_push & _).
  pose proof (bv_unsigned_in_range 64 sp) as SR. unfold bv_modulus in SR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SR.
  assert (UL : bv_unsigned (wz lo) = lo) by (apply unsigned_lit; lia).
  assert (EL : env c s m [] (wz lo) tp lo).
  { eapply L_push; [exact E| rewrite UL; lia| apply munch_refl| apply wmono_refl| eapply L_mi; exact E]. }
  assert (CL : client c s (wz lo) lo (bv_unsigned sp - lo)) by (eapply L_cown; [exact E| rewrite UL; lia| lia]).
  destruct (Z_lt_ge_dec x lo) as [Hl|Hl].
  - pose proof (LSP c s m [] (wz lo) tp lo lo (bv_unsigned sp - lo) lo EL CL ltac:(lia)) as H.
    pose proof (pca_shad_mono x lo ltac:(lia)). lia.
  - exact (LSP c s m [] (wz lo) tp lo lo (bv_unsigned sp - lo) x EL CL ltac:(lia)).
Qed.

(** ** 9. M2-mem on the ASan image: RtM3DefsA's [m2_mem_stmtA] (d5) *)
Theorem m2_memA : m2_mem_stmtA e z env frame client hstk fsstk ffr ffrel ffcells ffheld.
Proof using CLAWS DEFSTEP FSFREE LAWS LF8 LF9 LFC LFF LFP LSA LSF LSFREE LSOWN LSP L_cmono L_cown MON RCE RCX ROE RUNEND RUNINIT SDONE SHCLR.
  unfold m2_mem_stmtA.
  intros fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s ms
    E00 AL SPB ZF00 LO0 LOSP HS FS RI POK IFL.
  unfold ri_preA in RI.
  destruct RI as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s8 & s10 & t3 & t4 & t5 & t6 & Fr & fc & m
                  & S1 & FR & FK & jA & jg & jf & jt & RIb).
  cbv zeta in RIb.
  destruct RIb as (-> & FRM & ES1 & LOS & GEO & ARM & TOP & HDR & PLC & TL & SH & SH5 & DAT & LEN & HP & HN & HPN & AC
                   & CLI & E & FRA & ZF & STK & MI & HLD & SLm).
  (* r11: the real arm's release, then the walk's own two-conjunct arm *)
  assert (HREL : FK = 0 -> forall s1 m1, ffrel s1 m1)
    by (intros K0; destruct ARM as [(_ & _ & R)|(EFK & FR0 & _)]; [exact R| lia]).
  apply arm_drop in ARM.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  pose proof (mshl_env c s m sp0 tp lo E ltac:(lia)) as SHL.
  pose proof GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  (* r12 (G7): LF1's third conjunct is the apart form *)
  assert (HFK : (FK = 0 /\ FR = S1 - 1568)
                \/ (FK = FR /\ 0 < FR /\ FR + 1568 <= lo /\ (shad FR + 196 <= FR \/ FR + 1568 <= shad FR))).
  { destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & _)]; [left; split; assumption| right].
    destruct (LFP _ _ _ _ _ _ _ _ E FFR) as (L1 & L2 & L3). unfold rta_ff_size, rta_ff_sh in *.
    split; [exact EFK|]. split; [exact FR0|]. split; [lia| exact L3]. }
  pose proof (pca_land32 (bv_unsigned sp0 - 192)) as L32. rewrite <- ES1 in L32.
  assert (SB : bv_unsigned sp0 - 223 <= S1 <= bv_unsigned sp0 - 192) by (rewrite L32; Z.div_mod_to_equations; lia).
  assert (HSHF : shad FR + 196 <= lo).
  { destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & _)].
    - pose proof (SHL (FR + 1567) ltac:(lia)) as H. replace (FR + 1567) with (FR + 8 * 195 + 7) in H by lia.
      assert (E7 : shad (FR + 8 * 195 + 7) = shad FR + 195) by (unfold shad; Z.div_mod_to_equations; lia). lia.
    - destruct (LFP _ _ _ _ _ _ _ _ E FFR) as (L1 & L2 & L3). unfold rta_ff_size, rta_ff_sh in *. lia. }
  assert (HDIN : P + N <= FR \/ FR + 1568 <= P).
  { destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & AA & AD & AC')]; lia. }
  eapply (mmain c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg);
    try eassumption.
  - split; assumption.
  - unfold mhb. split; [exact E|]. split; [exact FRA|]. split; [exact ZF|]. split; [exact CLI|].
    split; [exact AC|]. split; [exact ARM| exact HLD].
Qed.

End MemA.
