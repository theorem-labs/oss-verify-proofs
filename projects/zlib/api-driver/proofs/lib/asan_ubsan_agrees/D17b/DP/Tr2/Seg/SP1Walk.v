(*                      (api r2          PLAIN, pin            , lps         ): D17b/DP/Tr2/Seg/SP1Walk.v = the r2 machine
   walks of the frame loop (the 11-15 D17b/DP/Sp/P_tr_L.v tr_JN / tr_D / tr_LH and P_tr_U0.v tr_U0_entry,            Orig
   edition r0b) over the r2 frame: V at SPF+520, the r2 loop register file (Tr2/PSpFrame.plregs: s4 = SPF+712, s5 = 1,
   s6 = cfg, s7 = SPF+1096, s8 = statics, s9 = FNV basis, s10 = cfg_len), the r2 cut points (target_run+0x3b30 join,
   +0x39c loop head, +0x3c00 unreached, +0x400 dispatch). *)
(*                         (    's order,            size gate), edit of          's text md5                                  
   tr_D's proof only. Its 28-residue case split was ONE sentence of 7.6 s; now tr_D_tail_stmt + one lemma per residue
   (tr_D_r0 .. tr_D_r27: the 8 instructions from target_run+0x430 to the arm entry) + tr_D_tail + a short tr_D proof.
   Every statement of the old text, tr_D's included, is unchanged (byte-identical). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import H_frame_hdr2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac unf := unfold plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_JOIN, P_ARM_EXIT, P_LOOP_HEAD, P_UNREACHED,
  P_U0_BODY, P_TD_HEAD, P_VOP_HEAD, P_DISPATCH, P_OP_TABLE in *.

(** ** tr_JN: from the JOIN target_run+0x3b30 (x27 = 255): pc := frame_end; loop test on frame_end < prog_len *)
Lemma tr_JN : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  (forall (m' : word -> option byte), mv_frame_end v < mv_prog_len v ->
     VAT psegs m' (SPF + 520) (set_pc v (mv_frame_end v)) -> munch [(SPF + 536, SPF + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_prog_len v)) x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 P_LOOP_HEAD) fc None m' (seg_rom psegs))) ->
  (forall (m' : word -> option byte), mv_prog_len v <= mv_frame_end v ->
     VAT psegs m' (SPF + 520) (set_pc v (mv_frame_end v)) -> munch [(SPF + 536, SPF + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_prog_len v)) x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 P_UNREACHED) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_JOIN) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI K1 K2. unf.
  pose proof (munch_refl [(SPF + 536, SPF + 544)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_prog_len v WF) as R1. pose proof (wf_frame_end v WF) as R2. unfold zu64 in R1, R2.
  vat_open V.
  (* ld fe ; ld pl ; sd pc := fe ; sltu ; bgeu fe,pl -> unreached ; j head *)
  zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_frame_end v) (mv_prog_len v)) as [LT|GE].
  - try replace (mv_frame_end v <? mv_prog_len v) with true by (symmetry; apply Z.ltb_lt; exact LT). cbn [Z.b2z].
    zstep. br_f Br. clear Br. zstep.
    eapply K1; [exact LT| vat_close; exact V| exact MU| exact WM| exact MI].
  - try replace (mv_frame_end v <? mv_prog_len v) with false by (symmetry; apply Z.ltb_ge; exact GE). cbn [Z.b2z].
    zstep. br_t Br. clear Br.
    eapply K2; [exact GE| vat_close; exact V| exact MU| exact WM| exact MI].
Qed.

(** ** tr_U0_entry: target_run+0x3c00: x19 := 16; nothing to walk (x10 = 0) -> teardown; else n := 0 and into the loop *)
Lemma tr_U0_entry : forall (Q : machine_state -> Prop) (SPF cfg cfgl flag : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  0 <= flag <= 1 ->
  (flag = 0 -> evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 16) (Z_to_bv 64 255) x28 x29 x30 x31)
                         F (Z_to_bv 64 P_TD_HEAD) fc None m (seg_rom psegs))) ->
  (flag = 1 -> evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 (Z_to_bv 64 1) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 16) (Z_to_bv 64 255) x28 x29 x30 x31)
                         F (Z_to_bv 64 P_U0_BODY) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 flag) x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_UNREACHED) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros FR K0 K1. unf.
  zstep. zstep. destruct (Z.eq_dec flag 0) as [E0|E1].
  - br_t Br. clear Br. rewrite E0. apply K0. exact E0.
  - br_f Br. clear Br. zstep. replace flag with 1 by lia. apply K1. lia.
Qed.

(** the 28 residues *)
Lemma z28_cases : forall z, 0 <= z < 28 -> z = 0 \/ z = 1 \/ z = 2 \/ z = 3 \/ z = 4 \/ z = 5 \/ z = 6 \/ z = 7 \/ z = 8 \/ z = 9 \/ z = 10 \/ z = 11 \/ z = 12 \/ z = 13 \/ z = 14 \/ z = 15 \/ z = 16 \/ z = 17 \/ z = 18 \/ z = 19 \/ z = 20 \/ z = 21 \/ z = 22 \/ z = 23 \/ z = 24 \/ z = 25 \/ z = 26 \/ z = 27.
Proof. intros z H. lia. Qed.

(** the op computation of the dispatch block (slli 56 / srli 58 / mul 37 / srli 8 / slli 5,2 / sub / add / zext.b = raw mod 28 for a byte) *)
Lemma op_mod28_P : forall raw, 0 <= raw < 256 ->
  Z.land ((raw + (Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl raw 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 2 mod 18446744073709551616 - Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl raw 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 5 mod 18446744073709551616)) mod 18446744073709551616) 255 = raw mod 28.
Proof.
  intros raw H.
  pose proof (byte_cases (fun r => Z.land ((r + (Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl r 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 2 mod 18446744073709551616 - Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl r 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 5 mod 18446744073709551616)) mod 18446744073709551616) 255 =? r mod 28) ltac:(vm_compute; reflexivity) raw H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

Definition inc_steps (v : vmc) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v + 1) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

(** ** the dispatch tail target_run+0x430 .. the arm entry, one lemma per residue k (            , RULING      the 11-15
    single 28-way case split of tr_D was one 7.6 s sentence). From target_run+0x430 with s3 = k and a2 = the op table:
    slli 2 ; add ; lw table[k] ; ld steps ; add ; addi ; sd steps ; jr (a0 a1 clobbered, a3 kept). *)
Definition tr_D_tail_stmt (k : Z) : Prop :=
  forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mv_steps v + 1 < 2^64 -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (y10 : word),
     VAT psegs m' (SPF + 520) (inc_steps v) -> munch [(SPF + 600, SPF + 608)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 y10 (Z_to_bv 64 (mv_steps v + 1)) (Z_to_bv 64 P_OP_TABLE) x13 x14 x15 x16 x17 x18 (Z_to_bv 64 k) (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 (P_ARM_ENTRY (Z.to_N k))) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 (Z_to_bv 64 P_OP_TABLE) x13 x14 x15 x16 x17 x18 (Z_to_bv 64 k) (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x430))) fc None m (seg_rom psegs)).

Local Ltac tail_tac kv :=
  unfold tr_D_tail_stmt;
  intros Q SPF cfg cfgl v m F fc x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 SP0 SPB V WF SB MI K; unf;
  pose proof (munch_refl [(SPF + 600, SPF + 608)] m) as MU; pose proof (wmono_refl psegs m) as WM;
  pose proof (wf_steps v WF) as R1; unfold zu64 in R1;
  vat_open V;
  zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep;
  let e := eval vm_compute in (P_ARM_ENTRY (Z.to_N kv)) in change (Z_to_bv 64 e) with (Z_to_bv 64 (P_ARM_ENTRY (Z.to_N kv)));
  eapply K; [unfold inc_steps; vat_close; exact V| exact MU| exact WM| exact MI].

Lemma tr_D_r0 : tr_D_tail_stmt 0. Proof. tail_tac 0. Qed.
Lemma tr_D_r1 : tr_D_tail_stmt 1. Proof. tail_tac 1. Qed.
Lemma tr_D_r2 : tr_D_tail_stmt 2. Proof. tail_tac 2. Qed.
Lemma tr_D_r3 : tr_D_tail_stmt 3. Proof. tail_tac 3. Qed.
Lemma tr_D_r4 : tr_D_tail_stmt 4. Proof. tail_tac 4. Qed.
Lemma tr_D_r5 : tr_D_tail_stmt 5. Proof. tail_tac 5. Qed.
Lemma tr_D_r6 : tr_D_tail_stmt 6. Proof. tail_tac 6. Qed.
Lemma tr_D_r7 : tr_D_tail_stmt 7. Proof. tail_tac 7. Qed.
Lemma tr_D_r8 : tr_D_tail_stmt 8. Proof. tail_tac 8. Qed.
Lemma tr_D_r9 : tr_D_tail_stmt 9. Proof. tail_tac 9. Qed.
Lemma tr_D_r10 : tr_D_tail_stmt 10. Proof. tail_tac 10. Qed.
Lemma tr_D_r11 : tr_D_tail_stmt 11. Proof. tail_tac 11. Qed.
Lemma tr_D_r12 : tr_D_tail_stmt 12. Proof. tail_tac 12. Qed.
Lemma tr_D_r13 : tr_D_tail_stmt 13. Proof. tail_tac 13. Qed.
Lemma tr_D_r14 : tr_D_tail_stmt 14. Proof. tail_tac 14. Qed.
Lemma tr_D_r15 : tr_D_tail_stmt 15. Proof. tail_tac 15. Qed.
Lemma tr_D_r16 : tr_D_tail_stmt 16. Proof. tail_tac 16. Qed.
Lemma tr_D_r17 : tr_D_tail_stmt 17. Proof. tail_tac 17. Qed.
Lemma tr_D_r18 : tr_D_tail_stmt 18. Proof. tail_tac 18. Qed.
Lemma tr_D_r19 : tr_D_tail_stmt 19. Proof. tail_tac 19. Qed.
Lemma tr_D_r20 : tr_D_tail_stmt 20. Proof. tail_tac 20. Qed.
Lemma tr_D_r21 : tr_D_tail_stmt 21. Proof. tail_tac 21. Qed.
Lemma tr_D_r22 : tr_D_tail_stmt 22. Proof. tail_tac 22. Qed.
Lemma tr_D_r23 : tr_D_tail_stmt 23. Proof. tail_tac 23. Qed.
Lemma tr_D_r24 : tr_D_tail_stmt 24. Proof. tail_tac 24. Qed.
Lemma tr_D_r25 : tr_D_tail_stmt 25. Proof. tail_tac 25. Qed.
Lemma tr_D_r26 : tr_D_tail_stmt 26. Proof. tail_tac 26. Qed.
Lemma tr_D_r27 : tr_D_tail_stmt 27. Proof. tail_tac 27. Qed.

Lemma tr_D_tail : forall k, 0 <= k < 28 -> tr_D_tail_stmt k.
Proof.
  intros k Hk.
  destruct (z28_cases k Hk) as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]]]]]]]]]]]]]; subst k;
    [exact tr_D_r0| exact tr_D_r1| exact tr_D_r2| exact tr_D_r3| exact tr_D_r4| exact tr_D_r5| exact tr_D_r6| exact tr_D_r7
    | exact tr_D_r8| exact tr_D_r9| exact tr_D_r10| exact tr_D_r11| exact tr_D_r12| exact tr_D_r13| exact tr_D_r14| exact tr_D_r15
    | exact tr_D_r16| exact tr_D_r17| exact tr_D_r18| exact tr_D_r19| exact tr_D_r20| exact tr_D_r21| exact tr_D_r22| exact tr_D_r23
    | exact tr_D_r24| exact tr_D_r25| exact tr_D_r26| exact tr_D_r27].
Qed.

(** ** tr_D: the dispatch target_run+0x400 -> P_ARM_ENTRY (raw mod 28) with s3 = raw mod 28 and steps++ (a0 a1 a2 a3 clobbered) *)
Lemma tr_D : forall (Q : machine_state -> Prop) (SPF cfg cfgl raw : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> 0 <= raw < 255 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mv_steps v + 1 < 2^64 -> mem_inv psegs m ->
  (forall (k : Z) (m' : word -> option byte) (y10 y13 : word), 0 <= k < 28 -> raw mod 28 = k ->
     VAT psegs m' (SPF + 520) (inc_steps v) -> munch [(SPF + 600, SPF + 608)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 y10 (Z_to_bv 64 (mv_steps v + 1)) (Z_to_bv 64 P_OP_TABLE) y13 x14 x15 x16 x17 x18 (Z_to_bv 64 k) (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 (P_ARM_ENTRY (Z.to_N k))) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 raw) x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_DISPATCH) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RB V WF SB MI K. unf.
  (* slli 56 ; auipc ; srli 58 ; addi ; li 37 ; mul ; srli 8 ; slli 5 ; slli 2 ; sub ; add ; zext.b (no memory access) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (op_mod28_P raw) by lia.
  pose proof (Z.mod_pos_bound raw 28 ltac:(lia)) as OPB.
  (* per residue: slli 2 ; add ; lw table[k] ; ld steps ; add ; addi ; sd steps ; jr (tr_D_tail,             ) *)
  eapply (tr_D_tail (raw mod 28) OPB); [exact SP0| exact SPB| exact V| exact WF| exact SB| exact MI|].
  intros m' y10 V' MU WM MI'. exact (K (raw mod 28) m' y10 _ OPB eq_refl V' MU WM MI').
Qed.

(** ** tr_LH: the loop head target_run+0x39c: budget test, dsl_frame_hdr (a leaf: no stack), nbits := 0, budget++, dispatch on
    raw == 255. Entered with x10 = 1 and x27 = 255. *)
Definition l0_vmc (v : vmc) (payload : list byte) : vmc :=
  let v1 := hdr_post_vmc v payload in
  VMC (mv_prog v1) (mv_prog_len v1) (mv_pc v1) (mv_op_off v1) (mv_frame_end v1) (mv_cfg v1) (mv_cfg_len v1) (mv_repeats v1) (mv_terse v1) (mv_step_max v1)
      (mv_budget v1 + 1) (mv_steps v1) (mv_n_ok v1) (mv_n_liberr v1) (mv_n_skip v1) (mv_saw_liberr v1) (mv_last_rc v1) (mv_n_chk v1) (mv_n_fail v1)
      (mv_failed v1) (mv_alloc_base v1) (mv_out_bytes v1) (mv_out_written v1) (mv_digest v1) (mv_rng v1) (mv_arena v1) (mv_live v1)
      (mv_h v1) (mv_bits v1) 0 (mv_scratch v1).

Lemma l0_wf : forall v payload, vmc_wf v -> mv_pc v <= mv_prog_len v -> mv_budget v + 1 < 2^64 -> vmc_wf (l0_vmc v payload).
Proof.
  intros v payload WF LE B. pose proof (hdr_post_wf v payload WF LE) as W1. unfold l0_vmc.
  pose proof (wf_budget _ W1) as R. cbn in R. unfold zu64 in R.
  destruct W1; split; cbn in *; try assumption; unfold zu64, zu32 in *; lia.
Qed.

(** r2 footprint: dsl_frame_hdr's (V+16, V+40), budget (V+72), nbits (V+580) *)
Definition lh_fp (SPF : Z) : list (Z * Z) := [(SPF + 536, SPF + 560); (SPF + 592, SPF + 600); (SPF + 1100, SPF + 1104)].

Lemma tr_LH : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 ->
  VAT psegs m (SPF + 520) v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> hdr_pre (SPF + 520) v payload ->
  mv_budget v <= mv_step_max v ->
  (* exit 1: budget exhausted -> dsl_unreached target_run+0x3c00 with x10 = 1 *)
  (mv_step_max v <= mv_budget v ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) (Z_to_bv 64 (mv_step_max v)) (Z_to_bv 64 (mv_budget v)) x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 P_UNREACHED) fc None m (seg_rom psegs))) ->
  (* exit 2: a VM frame (raw = 255) -> target_run+0x3c8 *)
  (forall (m' : word -> option byte) (y12 y13 y14 y15 y16 y17 : word), mv_budget v < mv_step_max v -> hdr_raw (mv_prog_len v) payload (mv_pc v) = 255 ->
     VAT psegs m' (SPF + 520) (l0_vmc v payload) -> u8ro psegs m' (mv_prog v) payload ->
     munch (lh_fp SPF) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_HDR_RA) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 255) (Z_to_bv 64 (mv_budget v + 1)) y12 y13 y14 y15 y16 y17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 P_VOP_HEAD) fc None m' (seg_rom psegs))) ->
  (* exit 3: a library op (raw <> 255) -> the dispatch target_run+0x400 *)
  (forall (m' : word -> option byte) (y12 y13 y14 y15 y16 y17 : word), mv_budget v < mv_step_max v -> hdr_raw (mv_prog_len v) payload (mv_pc v) <> 255 ->
     VAT psegs m' (SPF + 520) (l0_vmc v payload) -> u8ro psegs m' (mv_prog v) payload ->
     munch (lh_fp SPF) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_HDR_RA) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (hdr_raw (mv_prog_len v) payload (mv_pc v))) (Z_to_bv 64 (mv_budget v + 1)) y12 y13 y14 y15 y16 y17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 P_DISPATCH) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_LOOP_HEAD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V PB MI PRE BUD K1 K2 K3. unf. unfold P_HDR_RA in *.
  pose proof PRE as (WF & _ & _ & PL & PCPL & PP & SEP). unfold VSIZE in *.
  pose proof (munch_refl (lh_fp SPF) m) as MU. pose proof (wmono_refl psegs m) as WM. unfold lh_fp in MU.
  pose proof (wf_step_max v WF) as R1. pose proof (wf_budget v WF) as R2. pose proof (wf_pc v WF) as R3. pose proof (wf_prog_len v WF) as R4.
  unfold zu64 in R1, R2, R3, R4.
  vat_open V.
  (* ld step_max ; ld budget ; bltu budget, step_max *)
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_budget v) (mv_step_max v)) as [BLT|BGE].
  2:{ br_f Br. clear Br. zstep. apply K1. lia. }
  br_t Br. clear Br.
  (* addi a0 = &V ; jal dsl_frame_hdr *)
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx (SPF + 520) v) by (vat_close; exact V) end. clear V.
  call (P_dsl_frame_hdr_spec (SPF + 520) v payload); [exact V1| exact PB| exact MI| exact PRE|].
  clear V1. try clear PB. rename PC into V. rename POST into PB. rename MI0 into MI.
  pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as (HB1 & HB2 & HB3).
  vat_open V. unfold hdr_post_vmc in V. vmcbn_in V.
  (* ld budget ; sw nbits := 0 ; addi ; sd budget ; bne raw,255 *)
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec (hdr_raw (mv_prog_len v) payload (mv_pc v)) 255) as [E255|N255].
  - br_f Br. clear Br. rewrite E255.
    eapply K2; [exact BLT| exact E255| unfold l0_vmc, hdr_post_vmc; vat_close; exact V| exact PB| exact MU| exact WM| exact MI].
  - br_t Br. clear Br.
    eapply K3; [exact BLT| exact N255| unfold l0_vmc, hdr_post_vmc; vat_close; exact V| exact PB| exact MU| exact WM| exact MI].
Qed.
