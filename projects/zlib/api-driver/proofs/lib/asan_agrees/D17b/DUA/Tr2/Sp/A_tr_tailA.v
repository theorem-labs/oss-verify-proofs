(*                     (claim                 ,                 ;           's        word): THE r2 PORT published as
   D17b/DUA/Tr2/Sp/A_tr_tailA.v (11-15 names A_tr_clamp, A_tr_tail, acct_vmcA, acct_digestA, norm_rcA, tregs). Text:          's
   draft (        , offered       ), built and checked by me; the header below is          's.
   EDITION 2 (additive, supersedes         ): set_drcA and set_drcA_wf appended at the end (see there). *)
(* EDITION 3 (         draft for         ,                  ;         's word       ): ADDITIVE over edition 2 (        ): the
   three counter entries of the r2 tail block (11-15 names), appended at the end (see there). *)
(*                      (          , row A_A17,             ; api r2         , ASan pin          =                            ,
   lps         ): THE SHARED ACCOUNTING TAIL of the inlined arms on the r2 ASan pin, machine walks in the footprint form,
   target_run+0x5660 .. +0x56c8, ending at the join target_run+0x56cc (ArmStmtA.A_ARM_EXIT). Symbol plus offset only.
   ROUTE: the 11-15 D17b/DUA/Sp/A_tr_tailA.v (       , replay-free by grep -c): A_tr_clamp and A_tr_tail, the same steps
   at the r2 instructions (                       asan target_run 0x5660 0x56e0):
     +0x5660 li a0,2 ; bltu s8,a0 -> +0x566c ; li s8,2                               (A_tr_clamp: rc = r if r <u 2, else 2)
     +0x566c ld a0,160(s10) ; xor a0,a0,s4 ; li a1,1 ; ld a2,528(s1) ; mul ; xor a0,a0,s8 ; mul ; sw s8,116(s10) ;
             sd a0,160(s10) ; beq s8,a1 -> +0x56b4 ; bnez s8 -> +0x56a0 ; ld a1,384(s1) ; j +0x56a4
     +0x56a0 ld a1,416(s1)
     +0x56a4 ld a0,0(a1) ; add a0,a0,1 ; sd a0,0(a1) ; j +0x56c8
     +0x56b4 ld a0,96(s10) ; li a1,1 ; add a0,a0,1 ; sd a0,96(s10) ; sw a1,112(s10)
     +0x56c8 ld s8,520(s1)                                                            (A_tr_tail: to the join +0x56cc)
   WHAT DIFFERS FROM 11-15: rc in s8 (11-15: s6), the op index in s4 (11-15: s5), V in s10 (11-15: s11); the tail ends by
   reloading s8 from the slot 520 (ArmStmtA.aflo_cells: the fake frame + 160, arm_regsA's s8) where 11-15 reloaded s6 = the
   FNV basis from 504; n_skip is reached through the slot 416 (11-15: 408); n_ok through 384 as in 11-15. V lies in
   target_run's fake frame (a fake-stack block), so V and the real frame are apart EITHER WAY (11-15: V below s1).
   The 11-15 rc-2 entry and the three counter entries have no r2 twin here (r2's other tails, +0x2ba0 and +0x2adc, are
   other code). Arms 17 .. 28 end at +0x5660 (the clamp); arms that store rc in 0 .. 2 themselves may enter at +0x566c. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import StepF.   (* LAST: the footprint-form zstep *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the 11-15 DUA/Sp/FpKitA's two branch tactics on an evtF goal (FpKitA is not built on r2; restated,    ) *)
Local Ltac brF_t K :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; [ zify_cond K | exfalso; zify_cond K; lia ]
  end.
Local Ltac brF_f K :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; [ exfalso; zify_cond K; lia | zify_cond K ]
  end.

Definition A_T_CLAMP : Z := (addr! (AddrA.f_target_run + 0x5660)).
Definition A_T_TAIL  : Z := (addr! (AddrA.f_target_run + 0x566c)).
Definition A_T_JOIN  : Z := (addr! (AddrA.f_target_run + 0x56cc)).   (** = ArmStmtA.A_ARM_EXIT *)

(** the register file of a tail over raw values: sp = s1 = the frame base, s10 = V; every other register is a parameter
    (ArmStmtA.arm_regsA unfolds to it). mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6 *)
Definition tregs (S1 V : Z)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  mkR x1 (Z_to_bv 64 S1) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
      (Z_to_bv 64 V) x27 x28 x29 x30 x31.

(** the accounting's V record (11-15 A_tr_tailA's, word for word) *)
Definition acct_digestA (d op rc : Z) : Z :=
  (Z.lxor ((Z.lxor d op * A_FNV_PRIME) mod 18446744073709551616) rc * A_FNV_PRIME) mod 18446744073709551616.

Definition acct_vmcA (v : vmc) (op rc : Z) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v)
      (if rc =? 0 then mv_n_ok v + 1 else mv_n_ok v)
      (if rc =? 1 then mv_n_liberr v + 1 else mv_n_liberr v)
      (if (rc =? 0) || (rc =? 1) then mv_n_skip v else mv_n_skip v + 1)%bool
      (if rc =? 1 then 1 else mv_saw_liberr v)
      rc (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (acct_digestA (mv_digest v) op rc) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

(** the clamp: DslRunD.norm_rc on an unsigned 64-bit value *)
Definition norm_rcA (r : Z) : Z := if r <? 2 then r else 2.
Lemma norm_rcA_range : forall r, 0 <= r -> 0 <= norm_rcA r <= 2.
Proof. intros r H. unfold norm_rcA. destruct (Z.ltb_spec r 2); lia. Qed.

(** THE TAIL, + 0x566c -> the join: s4 = op, s8 = rc (0 .. 2). Writes a0, a1, a2 and s8 (:= the slot 520's word) *)
Lemma A_tr_tail : forall (RNG : footprint) (Q : machine_state -> Prop) (S1 V op rc B160 : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
  AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegs m V v -> vmc_wf v -> rng RNG V VSIZE -> mem_inv psegs m ->
  0 <= S1 -> (V + VSIZE <= S1 \/ S1 + 704 <= V) -> S1 + 704 <= 2^64 -> rng RNG S1 672 ->
  rw_cells psegs m (S1 + 384) [C8 (Z_to_bv 64 (V + 88))] ->
  rw_cells psegs m (S1 + 416) [C8 (Z_to_bv 64 (V + 104))] ->
  rw_cells psegs m (S1 + 520) [C8 (Z_to_bv 64 B160)] ->
  rw_cells psegs m (S1 + 528) [C8 (Z_to_bv 64 A_FNV_PRIME)] ->
  0 <= op < 256 -> 0 <= rc <= 2 ->
  mv_n_ok v + 1 < 2^64 -> mv_n_liberr v + 1 < 2^64 -> mv_n_skip v + 1 < 2^64 ->
  (forall (m' : word -> option byte) (y10 y11 y12 : word),
     VAT psegs m' V (acct_vmcA v op rc) -> munch [(V + 88, V + 120); (V + 160, V + 168)] m m' -> wmono psegs m m' ->
     mem_inv psegs m' ->
     evtF psegs RNG Q
       (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 y10 y11 y12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 op) x21 x22 x23
                  (Z_to_bv 64 B160) x25 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 A_T_JOIN) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 op) x21 x22 x23
                              (Z_to_bv 64 rc) x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 A_T_TAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros VI VB V0 WF RV MI S10 VS1 S1B RS SL384 SL416 SL520 SL528 OB RB B1 B2 B3 K.
  unfold tregs in *. unfold VSIZE in *.
  pose proof (munch_refl [(V + 88, V + 120); (V + 160, V + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_digest v WF) as R1. pose proof (wf_n_ok v WF) as R2. pose proof (wf_n_liberr v WF) as R3.
  pose proof (wf_n_skip v WF) as R4. unfold zu64 in R1, R2, R3, R4.
  unfold A_T_TAIL. vat_open V0. unfold A_FNV_PRIME in *.
  (* ld digest ; xor op ; li a1,1 ; ld prime ; mul ; xor rc ; mul ; sw last_rc ; sd digest *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* beq s8,a1 *)
  zstep. destruct (Z.eq_dec rc 1) as [E1|N1].
  { brF_t Br1. clear Br1. subst rc.
    (* +0x56b4: ld n_liberr ; li a1,1 ; add ; sd ; sw saw_liberr ; ld s8,520(s1) *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; [| | exact WM| exact MI].
    - unfold acct_vmcA, acct_digestA, A_FNV_PRIME. cbn [Z.eqb orb]. vat_close.
      rewrite Z_to_bv_mod64'. exact V0.
    - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia. }
  brF_f Br1. clear Br1.
  (* bnez s8 *)
  zstep. destruct (Z.eq_dec rc 0) as [E0|N0].
  { brF_f Br0. clear Br0. subst rc.
    (* ld a1,384(s1) ; j ; ld a0,0(a1) ; add ; sd ; j ; ld s8,520(s1) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; [| | exact WM| exact MI].
    - unfold acct_vmcA, acct_digestA, A_FNV_PRIME. cbn [Z.eqb orb]. vat_close.
      rewrite Z_to_bv_mod64'. exact V0.
    - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia. }
  brF_t Br0. clear Br0. assert (E2 : rc = 2) by lia. subst rc.
  (* +0x56a0: ld a1,416(s1) ; ld a0,0(a1) ; add ; sd ; j ; ld s8,520(s1) *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [| | exact WM| exact MI].
  - unfold acct_vmcA, acct_digestA, A_FNV_PRIME. cbn [Z.eqb orb]. vat_close.
    rewrite Z_to_bv_mod64'. exact V0.
  - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
Qed.

(** the clamp, + 0x5660 -> THE TAIL: s8 = the raw value r; writes a0 and s8 *)
Lemma A_tr_clamp : forall (RNG : footprint) (Q : machine_state -> Prop) (S1 V r : Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
  0 <= r < 2^64 ->
  (forall (y10 : word),
     evtF psegs RNG Q
       (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 y10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                  (Z_to_bv 64 (norm_rcA r)) x25 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 A_T_TAIL) fc None m (seg_rom psegs))) ->
  evtF psegs RNG Q (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                              (Z_to_bv 64 r) x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 A_T_CLAMP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RB K. unfold tregs in *. unfold A_T_CLAMP, norm_rcA in *.
  (* li a0,2 ; bltu s8,a0 *)
  zstep. zstep.
  destruct (Z.ltb_spec r 2) as [LT|GE].
  - brF_t Br. clear Br. eapply K.
  - brF_f Br. clear Br.
    (* li s8,2 *)
    zstep. eapply K.
Qed.

(* ---- EDITION 2 (                   , ADDITIVE;            's request via                  ,     one home): the 11-15
   A_tr_tailA's set_drcA (        l.306, relabel/e7) and its well-formedness lemma (11-15 A_tr_closeA r1, relabel/e7 l.190),
   word for word. set_drcA is the pure V-record update after an arm's own digest and last_rc stores (digest := dg,
   last_rc := rc, every other field kept): no r2 register is involved. The relabelled A3_segA, A14_accA, A14_segA and A25_segA
   use set_drcA. Everything above this line is edition 1 (        ) unchanged. *)
Definition set_drcA (v : vmc) (dg rc : Z) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) rc (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) dg (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

(** the arm's own stores of the digest and last_rc keep V's record well formed *)
Lemma set_drcA_wf : forall v dg rc, vmc_wf v -> 0 <= dg < 2^64 -> 0 <= rc <= 2 -> vmc_wf (set_drcA v dg rc).
Proof.
  intros v dg rc W D R. destruct W. unfold set_drcA.
  constructor; cbn [mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
                     mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed
                     mv_alloc_base mv_out_bytes mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits
                     mv_scratch]; try assumption; unfold zu64, zi31; lia.
Qed.

(* ---- EDITION 3 (         draft for         ,           , ADDITIVE; for rows A_A00 / A_A14 / A_A03 / A_A25 / A_A26 through
   A14_accA): the 11-15 A_tr_tailA's THREE COUNTER ENTRIES (        l.196-316, relabel/e12), at their r2 addresses INSIDE
   this text's tail block. An arm that stores last_rc and the digest itself (A14_accA's accA_rc0 / accA_rc1 / accA_rc2)
   jumps to the counter of its rc:
     A_T_CNT0 +0x5698: ld a1,384(s1) ; j +0x56a4 ; ld a0,0(a1) ; add a0,a0,1 ; sd a0,0(a1) ; j +0x56c8 ; ld s8,520(s1)
     A_T_CNT2 +0x56a0: ld a1,416(s1) ; ld a0,0(a1) ; add a0,a0,1 ; sd a0,0(a1) ; j +0x56c8 ; ld s8,520(s1)
     A_T_CNT1 +0x56b4: ld a0,96(s10) ; li a1,1 ; add a0,a0,1 ; sd a0,96(s10) ; sw a1,112(s10) ; ld s8,520(s1)
   11-15 names and shapes: A_T_CNT0 / A_T_CNT1 / A_T_CNT2, inc_okA / inc_skipA / inc_liberrA, A_tr_cnt0 / A_tr_cnt1 /
   A_tr_cnt2, acct_cnt0 / acct_cnt1 / acct_cnt2. r2 roles as A_tr_tail above: V in s10; n_skip through the frame word 416
   (11-15: 408); each counter ends by s8 := the slot 520's word B160 (11-15: s6 := the FNV basis from 504), so the frame-word
   premise is rw_cells (S1 + 520) [C8 B160] and the post's s8 is B160; V and the frame are apart EITHER WAY (11-15: V below
   S1). Everything above this comment is edition 2 (25363404) unchanged. *)
Definition A_T_CNT0 : Z := (addr! (AddrA.f_target_run + 0x5698)).   (** the rc 0 counter (n_ok) *)
Definition A_T_CNT2 : Z := (addr! (AddrA.f_target_run + 0x56a0)).   (** the rc 2 counter (n_skip) *)
Definition A_T_CNT1 : Z := (addr! (AddrA.f_target_run + 0x56b4)).   (** the rc 1 counter (n_liberr, saw_liberr) *)

(** ** The three counter entries, for an arm that stored last_rc and the digest itself *)
Definition inc_okA (v : vmc) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v + 1) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).
Definition inc_skipA (v : vmc) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v + 1) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).
Definition inc_liberrA (v : vmc) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v + 1) (mv_n_skip v) 1 (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

(** + 0x5698 -> the join: n_ok++ through 384(s1). Writes a0, a1, s8 *)
Lemma A_tr_cnt0 : forall (RNG : footprint) (Q : machine_state -> Prop) (S1 V B160 : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegs m V v -> vmc_wf v -> rng RNG V VSIZE -> mem_inv psegs m ->
  0 <= S1 -> (V + VSIZE <= S1 \/ S1 + 704 <= V) -> S1 + 704 <= 2^64 -> rng RNG S1 672 ->
  rw_cells psegs m (S1 + 384) [C8 (Z_to_bv 64 (V + 88))] ->
  rw_cells psegs m (S1 + 520) [C8 (Z_to_bv 64 B160)] ->
  mv_n_ok v + 1 < 2^64 ->
  (forall (m' : word -> option byte) (y10 y11 : word),
     VAT psegs m' V (inc_okA v) -> munch [(V + 88, V + 120)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evtF psegs RNG Q
       (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 y10 y11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                  (Z_to_bv 64 B160) x25 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 A_T_JOIN) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                              x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 A_T_CNT0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros VI VB V0 WF RV MI S10 VS1 S1B RS SL384 SL520 B1 K.
  unfold tregs in *. unfold VSIZE in *.
  pose proof (munch_refl [(V + 88, V + 120)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_n_ok v WF) as R2. unfold zu64 in R2.
  unfold A_T_CNT0. vat_open V0.
  (* ld a1,384(s1) ; j ; ld a0,0(a1) ; add ; sd ; j ; ld s8,520(s1) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [| | exact WM| exact MI].
  - unfold inc_okA. vat_close. exact V0.
  - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
Qed.

(** + 0x56a0 -> the join: n_skip++ through 416(s1). Writes a0, a1, s8 *)
Lemma A_tr_cnt2 : forall (RNG : footprint) (Q : machine_state -> Prop) (S1 V B160 : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegs m V v -> vmc_wf v -> rng RNG V VSIZE -> mem_inv psegs m ->
  0 <= S1 -> (V + VSIZE <= S1 \/ S1 + 704 <= V) -> S1 + 704 <= 2^64 -> rng RNG S1 672 ->
  rw_cells psegs m (S1 + 416) [C8 (Z_to_bv 64 (V + 104))] ->
  rw_cells psegs m (S1 + 520) [C8 (Z_to_bv 64 B160)] ->
  mv_n_skip v + 1 < 2^64 ->
  (forall (m' : word -> option byte) (y10 y11 : word),
     VAT psegs m' V (inc_skipA v) -> munch [(V + 88, V + 120)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evtF psegs RNG Q
       (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 y10 y11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                  (Z_to_bv 64 B160) x25 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 A_T_JOIN) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                              x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 A_T_CNT2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros VI VB V0 WF RV MI S10 VS1 S1B RS SL416 SL520 B3 K.
  unfold tregs in *. unfold VSIZE in *.
  pose proof (munch_refl [(V + 88, V + 120)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_n_skip v WF) as R4. unfold zu64 in R4.
  unfold A_T_CNT2. vat_open V0.
  (* ld a1,416(s1) ; ld a0,0(a1) ; add ; sd ; j ; ld s8,520(s1) *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [| | exact WM| exact MI].
  - unfold inc_skipA. vat_close. exact V0.
  - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
Qed.

(** + 0x56b4 -> the join: n_liberr++ and saw_liberr := 1. Writes a0, a1, s8 *)
Lemma A_tr_cnt1 : forall (RNG : footprint) (Q : machine_state -> Prop) (S1 V B160 : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegs m V v -> vmc_wf v -> rng RNG V VSIZE -> mem_inv psegs m ->
  0 <= S1 -> (V + VSIZE <= S1 \/ S1 + 704 <= V) -> S1 + 704 <= 2^64 -> rng RNG S1 672 ->
  rw_cells psegs m (S1 + 520) [C8 (Z_to_bv 64 B160)] ->
  mv_n_liberr v + 1 < 2^64 ->
  (forall (m' : word -> option byte) (y10 y11 : word),
     VAT psegs m' V (inc_liberrA v) -> munch [(V + 88, V + 120)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evtF psegs RNG Q
       (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 y10 y11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                  (Z_to_bv 64 B160) x25 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 A_T_JOIN) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                              x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 A_T_CNT1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros VI VB V0 WF RV MI S10 VS1 S1B RS SL520 B2 K.
  unfold tregs in *. unfold VSIZE in *.
  pose proof (munch_refl [(V + 88, V + 120)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_n_liberr v WF) as R3. unfold zu64 in R3.
  unfold A_T_CNT1. vat_open V0.
  (* ld a0,96(s10) ; li a1,1 ; add ; sd a0,96(s10) ; sw a1,112(s10) ; ld s8,520(s1) *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [| | exact WM| exact MI].
  - unfold inc_liberrA. vat_close. exact V0.
  - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
Qed.

(** the tails' records against the accounting's: a counter after the arm's own digest and last_rc stores *)
Lemma acct_cnt0 : forall v op, inc_okA (set_drcA v (acct_digestA (mv_digest v) op 0) 0) = acct_vmcA v op 0.
Proof. reflexivity. Qed.
Lemma acct_cnt1 : forall v op, inc_liberrA (set_drcA v (acct_digestA (mv_digest v) op 1) 1) = acct_vmcA v op 1.
Proof. reflexivity. Qed.
Lemma acct_cnt2 : forall v op, inc_skipA (set_drcA v (acct_digestA (mv_digest v) op 2) 2) = acct_vmcA v op 2.
Proof. reflexivity. Qed.
