(*                    D17b/DP/Tr2/Sp/P_tails.v = 11-15 D17b/DP/Sp/P_tails.v retargeted to the r2 vocabulary (RULING      same
   module and lemma names). Proves the machine statements of                               (row P_H1_ACCT): cnt_ok, cnt_skip,
   cnt_liberr, tail_rc0, tail_rc0_s3 (NEW r2), tail_rc1, tail_rc2, tail_generic, each [Lemma <name> : <name>_r2_stmt].
   ROUTE: the 11-15 proofs (l.47-176) step for step, at the r2 offsets (symbol + offset only): the accounting tail
   target_run+0x3acc .. +0x3b28 (V = SPF+520; the prime LOADED from SPF+272, so the generic tail and rc1 / rc2 read prime_cell),
   counters +0x3af8 / +0x3b08 / +0x3b18, rc pieces +0x1f90 / +0x1f70 / +0x2a6c / +0x247c. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the tail's footprint with the V offset folded *)
Lemma tail_fp_lit : forall SPF, tail_fp SPF = [(SPF + 608, SPF + 640); (SPF + 680, SPF + 688)].
Proof. intros SPF. unfold tail_fp, P_V_OFF. f_equal; [f_equal; lia| f_equal; f_equal; lia]. Qed.

Local Ltac unf := unfold prime_cell, plregs, P_FNV_PRIME, P_VH_OFF, P_VH_END, P_V_OFF, P_PRIME_OFF, P_ARM_EXIT,
  P_TAIL_GENERIC, P_CNT_OK, P_CNT_SKIP, P_CNT_LIBERR, P_TAIL_RC0, P_TAIL_RC0_S3, P_TAIL_RC1, P_TAIL_RC2 in *.

(** 11-15 D17b/DP/Sp/P_mut_lib.v l.66 (RULING      a pure lemma restated, same name; P_mut_lib is image-dependent) *)
Lemma land_ones64' : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.

(** P_FNV_PRIME ^ 2 mod 2^64 as the r2 code builds it at target_run+0x1f78 .. +0x1f88 *)
Lemma fold0_sq : forall d op, 0 <= d -> 0 <= op ->
  (Z.lxor d op * 956575116354345) mod 18446744073709551616 = acct_digest d op 0.
Proof.
  intros d op Hd Hop. unfold acct_digest, P_FNV_PRIME. rewrite Z.lxor_0_r.
  rewrite Z.mul_mod_idemp_l by lia. rewrite <- Z.mul_assoc.
  replace 956575116354345 with ((1099511628211 * 1099511628211) mod 18446744073709551616) by reflexivity.
  rewrite Z.mul_mod_idemp_r by lia. reflexivity.
Qed.

(** *** the three counter blocks *)
Lemma cnt_ok : cnt_ok_r2_stmt.
Proof.
  unfold cnt_ok_r2_stmt. intros Q SPF cfg cfg_len v F fc WF.
  intros until m0. intros V MU WM MI K. unfold tailK in K. rewrite tail_fp_lit in MU, K. unf.
  pose proof (wf_n_ok v WF) as R1. unfold zu64 in R1.
  vat_open V. unfold set_digest_rc in V. vmcbn_in V.
  zstep. zstep. zstep. zstep.
  eapply K; [| exact MU| exact WM| exact MI].
  unfold acct_vmc. cbn [Z.eqb orb]. vat_close. exact V.
Qed.

Lemma cnt_skip : cnt_skip_r2_stmt.
Proof.
  unfold cnt_skip_r2_stmt. intros Q SPF cfg cfg_len v F fc WF.
  intros until m0. intros V MU WM MI K. unfold tailK in K. rewrite tail_fp_lit in MU, K. unf.
  pose proof (wf_n_skip v WF) as R1. unfold zu64 in R1.
  vat_open V. unfold set_digest_rc in V. vmcbn_in V.
  zstep. zstep. zstep. zstep.
  eapply K; [| exact MU| exact WM| exact MI].
  unfold acct_vmc. cbn [Z.eqb orb]. vat_close. exact V.
Qed.

Lemma cnt_liberr : cnt_liberr_r2_stmt.
Proof.
  unfold cnt_liberr_r2_stmt. intros Q SPF cfg cfg_len v F fc WF.
  intros until m0. intros V MU WM MI K. unfold tailK in K. rewrite tail_fp_lit in MU, K. unf.
  pose proof (wf_n_liberr v WF) as R1. unfold zu64 in R1.
  vat_open V. unfold set_digest_rc in V. vmcbn_in V.
  zstep. zstep. zstep. zstep. zstep.
  eapply K; [| exact MU| exact WM| exact MI].
  unfold acct_vmc. cbn [Z.eqb orb]. vat_close. exact V.
Qed.

(** *** tail_rc0 +0x1f90: [sw zero,last_rc; sd a0,digest; j +0x3af8] with a0 = the final digest *)
Lemma tail_rc0 : tail_rc0_r2_stmt.
Proof.
  unfold tail_rc0_r2_stmt. intros Q SPF cfg cfg_len v F fc WF.
  intros until x31. intros V MI K.
  pose proof (munch_refl (tail_fp SPF) m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (acct_digest_range (mv_digest v) op 0) as R0.
  pose proof (cnt_ok Q SPF cfg cfg_len v F fc WF) as CNT. unfold cnt_ok_r2_stmt in CNT.
  rewrite tail_fp_lit in MU. unfold tailK in K, CNT. rewrite tail_fp_lit in K, CNT. unf.
  vat_open V.
  zstep. zstep. zstep.
  eapply CNT; [| exact MU| exact WM| exact MI| exact K].
  unfold set_digest_rc. vat_close. exact V.
Qed.

(** *** NEW r2: tail_rc0_s3 +0x1f70: [ld a0,digest; xor a0,a0,s3; a1 = prime^2 (li/sll/add/sll/add); mul a0,a0,a1], then
    tail_rc0 *)
Lemma tail_rc0_s3 : tail_rc0_s3_r2_stmt.
Proof.
  unfold tail_rc0_s3_r2_stmt. intros Q SPF cfg cfg_len v F fc WF.
  intros until x31. intros OB V MI K.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  pose proof (tail_rc0 Q SPF cfg cfg_len v F fc WF m op) as RC0. unfold tail_rc0_r2_stmt in RC0.
  pose proof V as V0. unf. vat_open V0.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  replace (Z_to_bv 64 (acct_digest (mv_digest v) op 0) : word) with (Z_to_bv 64 (Z.lxor (mv_digest v) op * 956575116354345) : word) in RC0
    by (rewrite <- fold0_sq by lia; symmetry; apply Z_to_bv_mod64').
  eapply RC0; [exact V| exact MI| exact K].
Qed.

(** *** tail_rc1 +0x2a6c: [li a1,1; ld a2,prime; mul; xor 1; mul; sw a1,last_rc; sd a0,digest; j +0x3b18] *)
Lemma tail_rc1 : tail_rc1_r2_stmt.
Proof.
  unfold tail_rc1_r2_stmt. intros Q SPF cfg cfg_len v F fc WF.
  intros until x31. intros OB V PR MI K.
  pose proof (munch_refl (tail_fp SPF) m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  pose proof (cnt_liberr Q SPF cfg cfg_len v F fc WF) as CNT. unfold cnt_liberr_r2_stmt in CNT.
  rewrite tail_fp_lit in MU. unfold tailK in K, CNT. rewrite tail_fp_lit in K, CNT. unf.
  vat_open V.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply CNT; [| exact MU| exact WM| exact MI| exact K].
  unfold set_digest_rc, acct_digest, P_FNV_PRIME. vat_close. rewrite ?Z_to_bv_mod64'.
  rewrite ?land_ones64' in V. change (2^64) with 18446744073709551616 in V. rewrite ?Z_to_bv_mod64' in V. exact V.
Qed.

(** *** tail_rc2 +0x247c: [li a1,2; ld a2,prime; mul; xor 2; mul; sw; sd; ld s8,256(sp); li s5,1; add s4,sp,712; j +0x3b08] *)
Lemma tail_rc2 : tail_rc2_r2_stmt.
Proof.
  unfold tail_rc2_r2_stmt. intros Q SPF cfg cfg_len v F fc WF.
  intros until x31. intros OB V PC MI K.
  pose proof (munch_refl (tail_fp SPF) m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  pose proof (cnt_skip Q SPF cfg cfg_len v F fc WF) as CNT. unfold cnt_skip_r2_stmt in CNT.
  rewrite tail_fp_lit in MU. unfold tailK in K, CNT. rewrite tail_fp_lit in K, CNT.
  destruct PC as [PCA PCB]. unfold const_cells, P_BAND_OFF in PCA. unf. unfold PDSL_STATICS in *.
  vat_open V.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply CNT; [| exact MU| exact WM| exact MI| exact K].
  unfold set_digest_rc, acct_digest, P_FNV_PRIME. vat_close. rewrite ?Z_to_bv_mod64'.
  rewrite ?land_ones64' in V. change (2^64) with 18446744073709551616 in V. rewrite ?Z_to_bv_mod64' in V. exact V.
Qed.

(** *** tail_generic +0x3acc: [ld digest; xor op; li a1,1; ld a2,prime; mul; xor rc; mul; sw last_rc; sd digest], then
    [beq rc,1 -> +0x3b18; bnez rc -> +0x3b08; else +0x3af8] *)
Lemma tail_generic : tail_generic_r2_stmt.
Proof.
  unfold tail_generic_r2_stmt. intros Q SPF cfg cfg_len v F fc WF.
  intros until x31. intros OB RB V PR MI K.
  pose proof (munch_refl (tail_fp SPF) m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  pose proof (cnt_ok Q SPF cfg cfg_len v F fc WF) as CNT0. unfold cnt_ok_r2_stmt in CNT0.
  pose proof (cnt_liberr Q SPF cfg cfg_len v F fc WF) as CNT1. unfold cnt_liberr_r2_stmt in CNT1.
  pose proof (cnt_skip Q SPF cfg cfg_len v F fc WF) as CNT2. unfold cnt_skip_r2_stmt in CNT2.
  rewrite tail_fp_lit in MU. unfold tailK in K, CNT0, CNT1, CNT2. rewrite tail_fp_lit in K, CNT0, CNT1, CNT2. unf.
  vat_open V.
  (* ld digest ; xor op ; li 1 ; ld prime ; mul ; xor rc ; mul ; sw last_rc ; sd digest *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* beq rc,1 -> cnt_liberr ; bnez rc -> cnt_skip ; else cnt_ok *)
  zstep. destruct (Z.eq_dec rc 1) as [E1|N1].
  { br_t Br1. clear Br1. subst rc.
    eapply CNT1; [| exact MU| exact WM| exact MI| exact K].
    unfold set_digest_rc, acct_digest, P_FNV_PRIME. vat_close. rewrite ?Z_to_bv_mod64'.
    rewrite ?land_ones64' in V. change (2^64) with 18446744073709551616 in V. rewrite ?Z_to_bv_mod64' in V. exact V. }
  br_f Br1. clear Br1.
  zstep. destruct (Z.eq_dec rc 0) as [E0|N0].
  { br_f Br0. clear Br0. subst rc.
    eapply CNT0; [| exact MU| exact WM| exact MI| exact K].
    unfold set_digest_rc, acct_digest, P_FNV_PRIME. vat_close. rewrite ?Z_to_bv_mod64'.
    rewrite ?land_ones64' in V. change (2^64) with 18446744073709551616 in V. rewrite ?Z_to_bv_mod64' in V. exact V. }
  br_t Br0. clear Br0. assert (E2 : rc = 2) by lia. subst rc.
  eapply CNT2; [| exact MU| exact WM| exact MI| exact K].
  unfold set_digest_rc, acct_digest, P_FNV_PRIME. vat_close. rewrite ?Z_to_bv_mod64'.
  rewrite ?land_ones64' in V. change (2^64) with 18446744073709551616 in V. rewrite ?Z_to_bv_mod64' in V. exact V.
Qed.
