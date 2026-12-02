(*                                for        (                     ; the     's assignment of       ;            ,    ,    ):
                            = the UBSan (DU) twin of       's                          (md5         ; itself 11-15
   D17b/DP/Sp/P_tails.v at the r2 plain offsets). Same module and lemma names (   ). Proves the machine statements of
                                    (md5         ) that are walks of the tail itself: cnt_ok, cnt_skip, cnt_liberr, tail_generic,
   each [Lemma <name> : <name>_r2_stmt]. The r2 UBSan pin has no rc-specialised tails (the DU site states none): no tail_rc0,
   tail_rc0_s3, tail_rc1, tail_rc2 and no fold0_sq here.
   ROUTE: the DP text's proofs step for step at the r2 UBSan offsets (symbol + offset only; objdump of the pin, my
                     ): the accounting tail target_run+0x2944 .. +0x299c (V = SPF+504; op in s5, rc in s10; the digest folded in
   a1; [li a0,1] at +0x294c; the prime LOADED from SPF+256, prime_cell), the counters +0x2970 (ok: ld/add/sd/j), +0x2980 (liberr:
   ld/add/sd, [sw a0,616(sp)] = saw_liberr := 1, j), +0x2994 (skip: ld/add/sd, then falls into P_ARM_EXIT +0x29a0).
   Imports: the DP text's, DP -> DU (AddrU, DUImg, D17b.DU.Tr2.PSpFrame, the DU site), nothing else. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import acct_tailK_r2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the tail's footprint with the V offset folded (DU: V = SPF+504) *)
Lemma tail_fp_lit : forall SPF, tail_fp SPF = [(SPF + 592, SPF + 624); (SPF + 664, SPF + 672)].
Proof. intros SPF. unfold tail_fp, P_V_OFF. f_equal; [f_equal; lia| f_equal; f_equal; lia]. Qed.

Local Ltac unf := unfold prime_cell, plregs, P_FNV_PRIME, P_FNV_BASIS, P_VH_OFF, P_VH_END, P_V_OFF, P_PRIME_OFF, P_BANDB_OFF, P_ARM_EXIT,
  P_TAIL_GENERIC, P_CNT_OK, P_CNT_SKIP, P_CNT_LIBERR in *.

(** 11-15 D17b/DP/Sp/P_mut_lib.v l.66 (RULING      a pure lemma restated, same name, as the DP text) *)
Lemma land_ones64' : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.

(** *** the three counter blocks *)
(** +0x2970: ld a0,n_ok ; add a0,1 ; sd a0,n_ok ; j +0x29a0 *)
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

(** +0x2994: ld a0,n_skip ; add a0,1 ; sd a0,n_skip ; (falls into +0x29a0) *)
Lemma cnt_skip : cnt_skip_r2_stmt.
Proof.
  unfold cnt_skip_r2_stmt. intros Q SPF cfg cfg_len v F fc WF.
  intros until m0. intros V MU WM MI K. unfold tailK in K. rewrite tail_fp_lit in MU, K. unf.
  pose proof (wf_n_skip v WF) as R1. unfold zu64 in R1.
  vat_open V. unfold set_digest_rc in V. vmcbn_in V.
  zstep. zstep. zstep.
  eapply K; [| exact MU| exact WM| exact MI].
  unfold acct_vmc. cbn [Z.eqb orb]. vat_close. exact V.
Qed.

(** +0x2980: ld a1,n_liberr ; add a1,1 ; sd a1,n_liberr ; sw a0,saw_liberr (a0 = 1) ; j +0x29a0 *)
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

(** *** tail_generic +0x2944: [ld a0,digest; xor a1,a0,s5; li a0,1; ld a2,prime; mul; xor s10; mul; sw s10,last_rc; sd a1,digest],
    then [beq s10,a0 -> +0x2980; bnez s10 -> +0x2994; else +0x2970] *)
Lemma tail_generic : tail_generic_r2_stmt.
Proof.
  unfold tail_generic_r2_stmt. intros Q SPF cfg cfg_len v F fc WF.
  intros until x31. intros OB RB V PR MI K.
  pose proof (munch_refl (tail_fp SPF) m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  pose proof (cnt_ok Q SPF cfg cfg_len v F fc WF) as CNT0. unfold cnt_ok_r2_stmt in CNT0.
  pose proof (cnt_liberr Q SPF cfg cfg_len v F fc WF) as CNT1. unfold cnt_liberr_r2_stmt in CNT1.
  pose proof (cnt_skip Q SPF cfg cfg_len v F fc WF) as CNT2. unfold cnt_skip_r2_stmt in CNT2.
  rewrite tail_fp_lit in MU. unfold tailK in K, CNT0, CNT1, CNT2. rewrite tail_fp_lit in K, CNT0, CNT1, CNT2.
  (* the prime's word: band B's last word, SPF + 152 + 104 = SPF + 256, as a literal offset for the load *)
  unfold prime_cell, P_PRIME_OFF in PR. replace (SPF + (P_BANDB_OFF + 104)) with (SPF + 256) in PR by (unfold P_BANDB_OFF; lia).
  unf.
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
