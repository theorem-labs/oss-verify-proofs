(*                         (api r2          UBSAN, pin                     , lps         ): the machine walk of segment
   U_S04_FL's own instructions, the dispatch block target_run+0x2d8 .. target_run+0x324 (20 instructions), r2 UBSan.
                   11-15                     l.82-126 (z28_cases, op_mod28_P, inc_steps, tr_D), with the import set of the r2
   plain port                                        (md5         ), over the r2 UBSan frame (D17b/DU/Tr2/PSpFrame): V at
   SPF+504 (V.steps at SPF+584), frame 1312, the op index in s5 (x21), s10 (x26) untouched. A separate module, as SP1Walk: the
   walk needs the stepper the small import set gives.
       size gate: the 11-15 single 28-way case split (one 10 s sentence, a 2.3 s Qed) is cut into the head (12 instructions,
   target_run+0x2d8 .. +0x304), 28 per-residue tail lemmas tr_D_t<k> (8 instructions each, target_run+0x308 .. +0x324, the
   table word k) and tr_D_tail_all, which picks the tail of the residue. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac unf := unfold plregs, P_VH_OFF, P_VH_END, P_FNV_BASIS, P_DISPATCH in *.

(** the 28 residues (11-15 P_tr_L.v l.82) *)
Lemma z28_cases : forall z, 0 <= z < 28 -> z = 0 \/ z = 1 \/ z = 2 \/ z = 3 \/ z = 4 \/ z = 5 \/ z = 6 \/ z = 7 \/ z = 8 \/ z = 9 \/ z = 10 \/ z = 11 \/ z = 12 \/ z = 13 \/ z = 14 \/ z = 15 \/ z = 16 \/ z = 17 \/ z = 18 \/ z = 19 \/ z = 20 \/ z = 21 \/ z = 22 \/ z = 23 \/ z = 24 \/ z = 25 \/ z = 26 \/ z = 27.
Proof. intros z H. lia. Qed.

(** the op computation of the dispatch block (sll 56 / srl 58 / mul 37 / srl 8 / sll 5,2 / sub / add / zext.b = raw mod 28 for a
    byte; 11-15 P_tr_L.v l.86) *)
Lemma op_mod28_P : forall raw, 0 <= raw < 256 ->
  Z.land ((raw + (Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl raw 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 2 mod 18446744073709551616 - Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl raw 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 5 mod 18446744073709551616)) mod 18446744073709551616) 255 = raw mod 28.
Proof.
  intros raw H.
  pose proof (byte_cases (fun r => Z.land ((r + (Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl r 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 2 mod 18446744073709551616 - Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl r 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 5 mod 18446744073709551616)) mod 18446744073709551616) 255 =? r mod 28) ltac:(vm_compute; reflexivity) raw H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

(** V with steps + 1 (11-15 P_tr_L.v l.95) *)
Definition inc_steps (v : vmc) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v + 1) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

(** the dispatch block's second half: target_run+0x308 [sll a0,s5,2] *)
Definition P_D_TAIL : Z := (addr! (AddrU.f_target_run + 0x308)).

(** ** the tail for residue [kv]: sll 2 ; add ; lw table[kv] ; ld steps ; add ; addi ; sd steps ; jr -> P_ARM_ENTRY kv *)
Definition tr_D_tail_stmt (kv : Z) : Prop :=
  forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> VAT psegs m (SPF + 504) v -> 0 <= mv_steps v < 2^64 -> mv_steps v + 1 < 2^64 ->
  mem_inv psegs m ->
  (forall (m' : word -> option byte) (y10 y11 y12 y13 : word),
     VAT psegs m' (SPF + 504) (inc_steps v) -> munch [(SPF + 584, SPF + 592)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 y13 x14 x15 x16 x17 x18 (Z_to_bv 64 kv) x26 x28 x29 x30 x31)
           F (Z_to_bv 64 (P_ARM_ENTRY (Z.to_N kv))) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 (Z_to_bv 64 P_OP_TABLE) x13 x14 x15 x16 x17 x18 (Z_to_bv 64 kv) x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_D_TAIL) fc None m (seg_rom psegs)).

Local Ltac tail_tac kv :=
  unfold tr_D_tail_stmt;
  intros Q SPF cfg cfgl v m F fc x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x26 x28 x29 x30 x31 SP0 SPB V R1 SB MI K;
  unf; unfold P_OP_TABLE, P_D_TAIL in *;
  pose proof (munch_refl [(SPF + 584, SPF + 592)] m) as MU; pose proof (wmono_refl psegs m) as WM;
  vat_open V;
  zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep;
  let e := eval vm_compute in (P_ARM_ENTRY (Z.to_N kv)) in change (Z_to_bv 64 e) with (Z_to_bv 64 (P_ARM_ENTRY (Z.to_N kv)));
  eapply K; [unfold inc_steps; vat_close; exact V| exact MU| exact WM| exact MI].

Lemma tr_D_t0 : tr_D_tail_stmt 0. Proof. tail_tac 0. Qed.
Lemma tr_D_t1 : tr_D_tail_stmt 1. Proof. tail_tac 1. Qed.
Lemma tr_D_t2 : tr_D_tail_stmt 2. Proof. tail_tac 2. Qed.
Lemma tr_D_t3 : tr_D_tail_stmt 3. Proof. tail_tac 3. Qed.
Lemma tr_D_t4 : tr_D_tail_stmt 4. Proof. tail_tac 4. Qed.
Lemma tr_D_t5 : tr_D_tail_stmt 5. Proof. tail_tac 5. Qed.
Lemma tr_D_t6 : tr_D_tail_stmt 6. Proof. tail_tac 6. Qed.
Lemma tr_D_t7 : tr_D_tail_stmt 7. Proof. tail_tac 7. Qed.
Lemma tr_D_t8 : tr_D_tail_stmt 8. Proof. tail_tac 8. Qed.
Lemma tr_D_t9 : tr_D_tail_stmt 9. Proof. tail_tac 9. Qed.
Lemma tr_D_t10 : tr_D_tail_stmt 10. Proof. tail_tac 10. Qed.
Lemma tr_D_t11 : tr_D_tail_stmt 11. Proof. tail_tac 11. Qed.
Lemma tr_D_t12 : tr_D_tail_stmt 12. Proof. tail_tac 12. Qed.
Lemma tr_D_t13 : tr_D_tail_stmt 13. Proof. tail_tac 13. Qed.
Lemma tr_D_t14 : tr_D_tail_stmt 14. Proof. tail_tac 14. Qed.
Lemma tr_D_t15 : tr_D_tail_stmt 15. Proof. tail_tac 15. Qed.
Lemma tr_D_t16 : tr_D_tail_stmt 16. Proof. tail_tac 16. Qed.
Lemma tr_D_t17 : tr_D_tail_stmt 17. Proof. tail_tac 17. Qed.
Lemma tr_D_t18 : tr_D_tail_stmt 18. Proof. tail_tac 18. Qed.
Lemma tr_D_t19 : tr_D_tail_stmt 19. Proof. tail_tac 19. Qed.
Lemma tr_D_t20 : tr_D_tail_stmt 20. Proof. tail_tac 20. Qed.
Lemma tr_D_t21 : tr_D_tail_stmt 21. Proof. tail_tac 21. Qed.
Lemma tr_D_t22 : tr_D_tail_stmt 22. Proof. tail_tac 22. Qed.
Lemma tr_D_t23 : tr_D_tail_stmt 23. Proof. tail_tac 23. Qed.
Lemma tr_D_t24 : tr_D_tail_stmt 24. Proof. tail_tac 24. Qed.
Lemma tr_D_t25 : tr_D_tail_stmt 25. Proof. tail_tac 25. Qed.
Lemma tr_D_t26 : tr_D_tail_stmt 26. Proof. tail_tac 26. Qed.
Lemma tr_D_t27 : tr_D_tail_stmt 27. Proof. tail_tac 27. Qed.

Lemma tr_D_tail_all : forall kv, 0 <= kv < 28 -> tr_D_tail_stmt kv.
Proof.
  intros kv H.
  destruct (z28_cases kv H) as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]]]]]]]]]]]]];
    subst kv.
  (* one sentence per residue, in the order of z28_cases (     a [first] over 28 lemmas tries the wrong ones, 4.7 s) *)
  - exact tr_D_t0.  - exact tr_D_t1.  - exact tr_D_t2.  - exact tr_D_t3.  - exact tr_D_t4.  - exact tr_D_t5.  - exact tr_D_t6.
  - exact tr_D_t7.  - exact tr_D_t8.  - exact tr_D_t9.  - exact tr_D_t10. - exact tr_D_t11. - exact tr_D_t12. - exact tr_D_t13.
  - exact tr_D_t14. - exact tr_D_t15. - exact tr_D_t16. - exact tr_D_t17. - exact tr_D_t18. - exact tr_D_t19. - exact tr_D_t20.
  - exact tr_D_t21. - exact tr_D_t22. - exact tr_D_t23. - exact tr_D_t24. - exact tr_D_t25. - exact tr_D_t26. - exact tr_D_t27.
Qed.

(** ** tr_D (11-15 P_tr_L.v l.102), r2 UBSan: the dispatch target_run+0x2d8 -> P_ARM_ENTRY (raw mod 28) with s5 = raw mod 28 and
    V.steps (SPF+584) ++; a0 a1 a2 a3 clobbered *)
Lemma tr_D : forall (Q : machine_state -> Prop) (SPF cfg cfgl raw : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> 0 <= raw < 255 -> VAT psegs m (SPF + 504) v -> 0 <= mv_steps v -> mv_steps v + 1 < 2^64 ->
  mem_inv psegs m ->
  (forall (k : Z) (m' : word -> option byte) (y10 y11 y12 y13 : word), 0 <= k < 28 -> raw mod 28 = k ->
     VAT psegs m' (SPF + 504) (inc_steps v) -> munch [(SPF + 584, SPF + 592)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 y13 x14 x15 x16 x17 x18 (Z_to_bv 64 k) x26 x28 x29 x30 x31)
           F (Z_to_bv 64 (P_ARM_ENTRY (Z.to_N k))) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 raw) x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_DISPATCH) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RB V S0 SB MI K.
  assert (R1 : 0 <= mv_steps v < 2^64) by lia.
  unfold plregs, P_VH_OFF, P_VH_END, P_FNV_BASIS, P_DISPATCH.
  (* sll 56 ; auipc ; srl 58 ; add ; li 37 ; mul ; srl 8 ; sll 5 ; sll 2 ; sub ; add ; zext.b *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (op_mod28_P raw) by lia.
  pose proof (Z.mod_pos_bound raw 28 ltac:(lia)) as OPB.
  eapply (tr_D_tail_all (raw mod 28) OPB Q SPF cfg cfgl v m F fc); [exact SP0| exact SPB| exact V| exact R1| exact SB| exact MI|].
  intros m' y10 y11 y12 y13 V' MU WM MI'.
  eapply (K (raw mod 28)); [exact OPB| reflexivity| exact V'| exact MU| exact WM| exact MI'].
Qed.
