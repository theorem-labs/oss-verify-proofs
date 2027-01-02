(*                         (api r2         , ASan pin         , lps         ;                ): the machine walk of segment A_S04_FL's own
   instructions, the dispatch block target_run+0x898 .. target_run+0x8e8 (21 instructions), r2 ASan. Port of the 11-15
   D17b/DUA/Sp/A_tr_FL.v (A_tr_FL0, inc_stepsA; relabelled base            relabel/e5/D17b/DUA/Tr2/Sp/A_tr_FL.v) over the r2 ASan
   vocabulary (          's D17b/DUA/Tr2 ASpInv.lregsA, ArmStmtA.arm_regsA / A_ARM_ENTRY, Seg/A_SegBase.A_TR_FL). r2 changes:
   the op index goes to s4 (11-15: s5); &V.steps is the frame word 504(s1) (11-15: 480(s1)); the footprint ranges are the
   ones ArmStmtA.fpA gives (V, the image, the frame word).      the 11-15 single 28-way case split is cut into the head
   (12 instructions, target_run+0x898 .. +0x8c4), 28 tail lemmas tr_DA_t<k> (9 instructions, target_run+0x8c8 .. +0x8e8, the
   table word k) and tr_DA_tail_all. The op = raw mod 28 by enumeration over the byte (USpTac.byte_cases), as 11-15. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** steps++ (11-15 A_tr_FL.inc_stepsA, word for word) *)
Definition inc_stepsA (v : vmc) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v + 1) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

(** the dispatch block's second half: target_run+0x8c8 [sll a0,s4,2] *)
Definition A_TR_D2 : Z := AddrA.f_target_run + 0x8c8.

Section Walk.
  Context {rc : runConstT}.

  (** the tail for residue [kv]: sll 2 ; add ; lw table[kv] ; ld a3,504(s1) ; ld a1,0(a3) ; add ; add ; sd a1,0(a3) ; jr a0 *)
  Definition tr_DA_tail_stmt (kv : Z) : Prop :=
    forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (v : vmc)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V_A F -> VAT psegs m (V_A F) v -> 0 <= mv_steps v < 2^64 -> mv_steps v + 1 < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (ac_s1 F + 504) [C8 (Z_to_bv 64 (V_A F + 80))] ->
    (ac_s1 F + 512 <= V_A F \/ V_A F + A_V_SIZE <= ac_s1 F + 504) ->
    ExecF.rng RNG (V_A F) A_V_SIZE -> ExecF.rng RNG (ac_s1 F + 504) 8 -> ExecF.rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall (m' : word -> option byte) (y10 y11 y12 y13 : word),
       VAT psegs m' (V_A F) (inc_stepsA v) -> munch [(V_A F + 80, V_A F + 88)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q
         (MS (arm_regsA F x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) x5 x6 x7 (Z_to_bv 64 SPE) y10 y11 y12 y13 x14 x15 x16 x17
                        x18 x19 (Z_to_bv 64 kv) (Z_to_bv 64 1) x28 x29 x30 x31)
             FR (Z_to_bv 64 (A_ARM_ENTRY (Z.to_N kv))) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregsA F SPE x1 x5 x6 x7 x10 x11 (Z_to_bv 64 A_OP_TABLE) x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 kv)
                                       x28 x29 x30 x31)
                              FR (Z_to_bv 64 A_TR_D2) fc None m (seg_rom psegs)).

  Local Ltac tail_tac kv :=
    unfold tr_DA_tail_stmt;
    intros RNG Q F SPE v m FR fc x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 VI V0 R1 SB MI SL504 SEP RV RS RIMG K;
    unfold lregsA, arm_regsA in *; unfold A_V_SIZE, A_TR_D2, A_OP_TABLE in *;
    pose proof (munch_refl [(V_A F + 80, V_A F + 88)] m) as MU; pose proof (wmono_refl psegs m) as WM;
    vat_open V0;
    zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep;
    try (let e := eval vm_compute in (A_ARM_ENTRY (Z.to_N kv)) in change (Z_to_bv 64 e) with (Z_to_bv 64 (A_ARM_ENTRY (Z.to_N kv))));
    eapply K; [vat_close; exact V0| exact MU| exact WM| exact MI].

  Lemma tr_DA_t0 : tr_DA_tail_stmt 0. Proof. tail_tac 0. Qed.
  Lemma tr_DA_t1 : tr_DA_tail_stmt 1. Proof. tail_tac 1. Qed.
  Lemma tr_DA_t2 : tr_DA_tail_stmt 2. Proof. tail_tac 2. Qed.
  Lemma tr_DA_t3 : tr_DA_tail_stmt 3. Proof. tail_tac 3. Qed.
  Lemma tr_DA_t4 : tr_DA_tail_stmt 4. Proof. tail_tac 4. Qed.
  Lemma tr_DA_t5 : tr_DA_tail_stmt 5. Proof. tail_tac 5. Qed.
  Lemma tr_DA_t6 : tr_DA_tail_stmt 6. Proof. tail_tac 6. Qed.
  Lemma tr_DA_t7 : tr_DA_tail_stmt 7. Proof. tail_tac 7. Qed.
  Lemma tr_DA_t8 : tr_DA_tail_stmt 8. Proof. tail_tac 8. Qed.
  Lemma tr_DA_t9 : tr_DA_tail_stmt 9. Proof. tail_tac 9. Qed.
  Lemma tr_DA_t10 : tr_DA_tail_stmt 10. Proof. tail_tac 10. Qed.
  Lemma tr_DA_t11 : tr_DA_tail_stmt 11. Proof. tail_tac 11. Qed.
  Lemma tr_DA_t12 : tr_DA_tail_stmt 12. Proof. tail_tac 12. Qed.
  Lemma tr_DA_t13 : tr_DA_tail_stmt 13. Proof. tail_tac 13. Qed.
  Lemma tr_DA_t14 : tr_DA_tail_stmt 14. Proof. tail_tac 14. Qed.
  Lemma tr_DA_t15 : tr_DA_tail_stmt 15. Proof. tail_tac 15. Qed.
  Lemma tr_DA_t16 : tr_DA_tail_stmt 16. Proof. tail_tac 16. Qed.
  Lemma tr_DA_t17 : tr_DA_tail_stmt 17. Proof. tail_tac 17. Qed.
  Lemma tr_DA_t18 : tr_DA_tail_stmt 18. Proof. tail_tac 18. Qed.
  Lemma tr_DA_t19 : tr_DA_tail_stmt 19. Proof. tail_tac 19. Qed.
  Lemma tr_DA_t20 : tr_DA_tail_stmt 20. Proof. tail_tac 20. Qed.
  Lemma tr_DA_t21 : tr_DA_tail_stmt 21. Proof. tail_tac 21. Qed.
  Lemma tr_DA_t22 : tr_DA_tail_stmt 22. Proof. tail_tac 22. Qed.
  Lemma tr_DA_t23 : tr_DA_tail_stmt 23. Proof. tail_tac 23. Qed.
  Lemma tr_DA_t24 : tr_DA_tail_stmt 24. Proof. tail_tac 24. Qed.
  Lemma tr_DA_t25 : tr_DA_tail_stmt 25. Proof. tail_tac 25. Qed.
  Lemma tr_DA_t26 : tr_DA_tail_stmt 26. Proof. tail_tac 26. Qed.
  Lemma tr_DA_t27 : tr_DA_tail_stmt 27. Proof. tail_tac 27. Qed.

  Lemma tr_DA_tail_all : forall kv, 0 <= kv < 28 -> tr_DA_tail_stmt kv.
  Proof.
    intros kv H.
    assert (CASES : kv = 0 \/ kv = 1 \/ kv = 2 \/ kv = 3 \/ kv = 4 \/ kv = 5 \/ kv = 6 \/ kv = 7 \/ kv = 8 \/ kv = 9 \/ kv = 10 \/ kv = 11 \/ kv = 12
                    \/ kv = 13 \/ kv = 14 \/ kv = 15 \/ kv = 16 \/ kv = 17 \/ kv = 18 \/ kv = 19 \/ kv = 20 \/ kv = 21 \/ kv = 22 \/ kv = 23 \/ kv = 24
                    \/ kv = 25 \/ kv = 26 \/ kv = 27) by lia.
    destruct CASES as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]]]]]]]]]]]]];
      subst kv.
    (* one sentence per residue (   ) *)
    - exact tr_DA_t0.  - exact tr_DA_t1.  - exact tr_DA_t2.  - exact tr_DA_t3.  - exact tr_DA_t4.  - exact tr_DA_t5.  - exact tr_DA_t6.
    - exact tr_DA_t7.  - exact tr_DA_t8.  - exact tr_DA_t9.  - exact tr_DA_t10. - exact tr_DA_t11. - exact tr_DA_t12. - exact tr_DA_t13.
    - exact tr_DA_t14. - exact tr_DA_t15. - exact tr_DA_t16. - exact tr_DA_t17. - exact tr_DA_t18. - exact tr_DA_t19. - exact tr_DA_t20.
    - exact tr_DA_t21. - exact tr_DA_t22. - exact tr_DA_t23. - exact tr_DA_t24. - exact tr_DA_t25. - exact tr_DA_t26. - exact tr_DA_t27.
  Qed.

  (** ** tr_DA (11-15 A_tr_FL.A_tr_FL0, r2): the dispatch target_run+0x898 -> A_ARM_ENTRY (raw mod 28) with s4 = raw mod 28 and
      V.steps ++ through 504(s1); a0 a1 a2 a3 clobbered *)
  Lemma tr_DA : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (F : actxA) (SPE raw : Z) (v : vmc)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V_A F -> VAT psegs m (V_A F) v -> 0 <= mv_steps v < 2^64 -> mv_steps v + 1 < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (ac_s1 F + 504) [C8 (Z_to_bv 64 (V_A F + 80))] ->
    (ac_s1 F + 512 <= V_A F \/ V_A F + A_V_SIZE <= ac_s1 F + 504) ->
    ExecF.rng RNG (V_A F) A_V_SIZE -> ExecF.rng RNG (ac_s1 F + 504) 8 -> ExecF.rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    0 <= raw < 256 ->
    (forall (k : Z) (m' : word -> option byte) (y10 y11 y12 y13 : word), 0 <= k < 28 -> raw mod 28 = k ->
       VAT psegs m' (V_A F) (inc_stepsA v) -> munch [(V_A F + 80, V_A F + 88)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q
         (MS (arm_regsA F x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) x5 x6 x7 (Z_to_bv 64 SPE) y10 y11 y12 y13 x14 x15 x16 x17
                        x18 x19 (Z_to_bv 64 k) (Z_to_bv 64 1) x28 x29 x30 x31)
             FR (Z_to_bv 64 (A_ARM_ENTRY (Z.to_N k))) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 raw) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
                              FR (Z_to_bv 64 A_TR_FL) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI V0 R1 SB MI SL504 SEP RV RS RIMG RB K.
    unfold lregsA. unfold A_TR_FL.
    (* sll 56 ; auipc ; srl 58 ; add ; li 37 ; mul ; srl 8 ; sll 5 ; sll 2 ; sub ; add ; zext.b *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* s4 = raw mod 28: the reciprocal multiply by 37, by enumeration over the byte (11-15 A_tr_FL0's step, word for word) *)
    lazymatch goal with |- context [Z.land ?t 255] =>
      let f := eval pattern raw in (Z.land t 255) in
      lazymatch f with ?g raw =>
        let E := fresh "E" in
        pose proof (byte_cases (fun r => Z.eqb (g r) (r mod 28)) ltac:(vm_compute; reflexivity) raw RB) as E;
        cbv beta in E; apply Z.eqb_eq in E; rewrite E; clear E
      end
    end.
    pose proof (Z.mod_pos_bound raw 28 ltac:(lia)) as OPB.
    eapply (tr_DA_tail_all (raw mod 28) OPB RNG Q F SPE v m FR fc); [exact VI| exact V0| exact R1| exact SB| exact MI| exact SL504| exact SEP
                                                                 | exact RV| exact RS| exact RIMG|].
    intros m' y10 y11 y12 y13 V' MU WM MI'.
    eapply (K (raw mod 28)); [exact OPB| reflexivity| exact V'| exact MU| exact WM| exact MI'].
  Qed.
End Walk.
