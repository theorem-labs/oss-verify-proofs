(*                           (api r2          UBSAN, pin                     , lps         ): the machine walks of the VM
   frame's CHECK arms count (sub 2, entry target_run+0x1ca8) and slot (sub 5, entry target_run+0x1c48), and their two
   after-the-line returns. Port of the 11-15 plain D17b/DP/Sp/P_tr_Vc.v tr_V2 (l.429), tr_V5 (l.318), tr_Twg_retA8 (l.404),
   tr_Twg_ret80 (l.303) to the r2 UBSan pin: the operand reads are OUT OF LINE (D17b/DU/Sp/U_u8.dsl_u8_spec,
   D17b/DU/Sp/U_u32.dsl_u32_spec, built); the slot arm's UBSan pointer-overflow check (target_run+0x258c, trap
   target_run+0x2c80) is shown not taken from band C's word ~(SPF+696). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg F_allocinj.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_V_stmts.
(*              's published walks (          tr_F_stub) and              's shared check library (          rd_ok, rdW, u32_pre_next) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U_S06_VOP_wH U_Vchk_lib.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** ** format strings and the pass/FAIL words (r2 UBSan, by AddrU name: the auipc/addi targets of the two arms) *)
Definition P_FMT_SLOT_SHORT : Z := AddrU.a_target_run_50.    (** target_run+0x1c5c: "expect slot short FAIL\n" *)
Definition P_FMT_COUNT_SHORT : Z := AddrU.a_target_run_54.   (** target_run+0x1cc0: "expect count short FAIL\n" *)
Definition P_FMT_SLOT_RANGE : Z := AddrU.a_target_run_57.    (** target_run+0x1e84: "expect slot slot=%u range FAIL\n" *)
Definition P_FMT_COUNT_UNKNOWN : Z := AddrU.a_target_run_61. (** target_run+0x1f2c: "expect count sel=%u unknown FAIL\n" *)
Definition P_FMT_COUNT : Z := AddrU.a_target_run_79.         (** target_run+0x272c: "expect count sel=%u want=%lu got=%lu %s\n" *)
Definition P_FMT_SLOT : Z := AddrU.a_target_run_80.          (** target_run+0x2760: "expect slot slot=%u want=%u got=%d %s\n" *)
Definition P_STR_PASS4 : Z := AddrU.a_target_run_73.         (** "pass" *)
Definition P_STR_FAIL4 : Z := AddrU.a_target_run_60.         (** "FAIL" *)
Definition pf_str4 (ok : bool) : Z := if ok then P_STR_PASS4 else P_STR_FAIL4.
(** the return points of the arms' note calls *)
Definition P_R_SHORT4 : Z := (addr! (AddrU.f_target_run + 0x1d10)).   (** after the short lines: j P_T_FAIL *)
Definition P_R_COUNT : Z := (addr! (AddrU.f_target_run + 0x2744)).    (** after the count line: bne s1,s2 -> fail *)
Definition P_R_SLOT : Z := (addr! (AddrU.f_target_run + 0x2778)).     (** after the slot line: bne s2,s1 -> fail *)

Local Ltac unf := unfold plregs, P_FNV_BASIS, P_JOIN, P_DSL_VNOTE, P_V_COUNT, P_V_SLOT, P_T_FAIL, P_R_SHORT4, P_R_COUNT, P_R_SLOT,
                         P_FMT_SLOT_SHORT, P_FMT_COUNT_SHORT, P_FMT_SLOT_RANGE, P_FMT_COUNT_UNKNOWN, P_FMT_COUNT, P_FMT_SLOT,
                         P_STR_PASS4, P_STR_FAIL4, P_VH_OFF, P_VH_END in *.

(** the read-state bundle [rd_ok], the read footprint [rdW] and [u32_pre_next] are U_Vchk_lib's (shared,              ) *)
Lemma stk_u8_4 : forall SPF lo m m', stk psegs m lo SPF -> munch [(SPF + P_V_OFF + 16, SPF + P_V_OFF + 24)] m m' -> wmono psegs m m' ->
  lo <= SPF -> stk psegs m' lo SPF.
Proof.
  intros SPF lo m m' S MU WM L. eapply stk_transport_disjoint; [exact S| exact MU| exact WM|].
  unfold P_V_OFF. cbn. split; [lia| exact I].
Qed.

Lemma cells_u8_4 : forall SPF A cs m m', rw_cells psegs m A cs -> munch [(SPF + P_V_OFF + 16, SPF + P_V_OFF + 24)] m m' -> wmono psegs m m' ->
  (A + Z.of_nat (cells_size cs) <= SPF + P_V_OFF + 16 \/ SPF + P_V_OFF + 24 <= A) -> rw_cells psegs m' A cs.
Proof.
  intros SPF A cs m m' H MU WM D. eapply rw_cells_transport; [exact H| exact MU| exact WM|].
  cbn. split; [lia| exact I].
Qed.

Lemma cells_rd_4 : forall SPF A cs m m', rw_cells psegs m A cs -> munch (rdW SPF) m m' -> wmono psegs m m' ->
  SPF <= A -> (A + Z.of_nat (cells_size cs) <= SPF + P_V_OFF + 16 \/ SPF + P_V_OFF + 24 <= A) -> rw_cells psegs m' A cs.
Proof.
  intros SPF A cs m m' H MU WM L D. eapply rw_cells_transport; [exact H| exact MU| exact WM|].
  unfold rdW. cbn. split; [lia| split; [lia| exact I]].
Qed.

(** u32_fun with all four bytes in the frame *)
Definition u32_at4 (payload : list byte) (pc : Z) : Z :=
  zbyte_at payload pc + 256 * zbyte_at payload (pc + 1) + 65536 * zbyte_at payload (pc + 2) + 16777216 * zbyte_at payload (pc + 3).
Lemma u32_fun_in4 : forall fe payload pc, pc + 4 <= fe -> u32_fun fe payload pc = (u32_at4 payload pc, pc + 4).
Proof.
  intros fe payload pc H. unfold u32_fun, obyte, u32_at4.
  replace (pc <? fe) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (pc + 1 <? fe) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (pc + 1 + 1 <? fe) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (pc + 1 + 1 + 1 <? fe) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (pc + 1 + 1) with (pc + 2) by lia. replace (pc + 2 + 1) with (pc + 3) by lia. f_equal. lia.
Qed.
Lemma u32_at4_range : forall payload pc, 0 <= u32_at4 payload pc < 2^32.
Proof.
  intros payload pc. unfold u32_at4.
  pose proof (zbyte_at_range payload pc). pose proof (zbyte_at_range payload (pc + 1)).
  pose proof (zbyte_at_range payload (pc + 2)). pose proof (zbyte_at_range payload (pc + 3)). lia.
Qed.

(** the counter the count arm compares against (11-15 P_tr_Vc.v:425) *)
Definition count_got4 (v : vmc) (sel : Z) : Z :=
  if sel =? 0 then mv_steps v else if sel =? 1 then mv_n_ok v else if sel =? 2 then mv_n_liberr v else mv_n_skip v.

Lemma lnot_val4 : forall x, 0 <= x < 2^64 -> bv_unsigned (Z_to_bv 64 (Z.lnot x)) = 2^64 - 1 - x.
Proof.
  intros x H. rewrite Z.lnot_eq_pred_opp. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  symmetry. apply (Z.mod_unique _ _ (-1)); lia.
Qed.

(* ------------------------------------------------------------------ *)
(** ** after the lines: "if (want != got) goto fail; goto join" *)
(* ------------------------------------------------------------------ *)
(** target_run+0x2744 (count): s1 = want, s2 = got *)
Lemma tr_Rcount : forall (Q : machine_state -> Prop) (SPF c cl want got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x26 x28 x29 x30 x31 : word),
  0 <= want < 2^64 -> 0 <= got < 2^64 ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 want) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 got) x21 x26 x28 x29 x30 x31)
                 F (Z_to_bv 64 (if want =? got then P_JOIN else P_T_FAIL)) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 want) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 got) x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_R_COUNT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RW RG K. unf.
  zstep. destruct (Z.eqb_spec want got) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.

(** target_run+0x2778 (slot): s1 = want, s2 = got *)
Lemma tr_Rslot : forall (Q : machine_state -> Prop) (SPF c cl want got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x26 x28 x29 x30 x31 : word),
  0 <= want < 2^64 -> 0 <= got < 2^64 ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 want) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 got) x21 x26 x28 x29 x30 x31)
                 F (Z_to_bv 64 (if got =? want then P_JOIN else P_T_FAIL)) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 want) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 got) x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_R_SLOT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RW RG K. unf.
  zstep. destruct (Z.eqb_spec got want) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.

(** the `j fail` stub after the short lines (target_run+0x1d10) is U_S06_VOP_wH.tr_F_stub *)
Lemma P_R_SHORT4_val : P_R_SHORT4 = (addr! (AddrU.f_target_run + 0x1d10)). Proof. reflexivity. Qed.

(** small facts about one in-frame operand byte and the cursor record *)
Lemma u8_val_in4 : forall v payload, mv_pc v < mv_frame_end v -> u8_val v payload = zbyte_at payload (mv_pc v).
Proof. intros v payload H. unfold u8_val. replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact H). reflexivity. Qed.
Lemma u8_pc_in4 : forall v, mv_pc v < mv_frame_end v -> u8_pc v = mv_pc v + 1.
Proof. intros v H. unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact H). reflexivity. Qed.
Lemma set_pc_pc4 : forall v p, mv_pc (set_pc v p) = p. Proof. reflexivity. Qed.
Lemma set_pc_fe4 : forall v p, mv_frame_end (set_pc v p) = mv_frame_end v. Proof. reflexivity. Qed.
Lemma set_pc_prog4 : forall v p, mv_prog (set_pc v p) = mv_prog v. Proof. reflexivity. Qed.
Lemma set_pc_h4 : forall v p, mv_h (set_pc v p) = mv_h v. Proof. reflexivity. Qed.
Lemma set_pc_set_pc4 : forall v a b, set_pc (set_pc v a) b = set_pc v b. Proof. reflexivity. Qed.
(** the slot offset 24 * slot as the code computes it: (slot << 5) - (slot << 3) *)
Lemma sl24_4 : forall s, 0 <= s < 256 -> Z.shiftl s 5 + - Z.land (Z.shiftl s 3) 18446744073709551615 = 24 * s.
Proof.
  intros s H. rewrite !Z.shiftl_mul_pow2 by lia. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change (2^5) with 32. change (2^3) with 8. rewrite Z.mod_small by lia. lia.
Qed.

(** two in-frame dsl_u8 reads back to back at V = SPF + 504 (the slot arm's operands, target_run+0x1e68 .. +0x1e7c and the
    count arm's first read): the state after the first read, as the walks use it *)
Lemma rd_ok_u8_4 : forall SPF lo v payload m m', rd_ok SPF lo v payload m -> mv_pc v < mv_frame_end v -> lo <= SPF ->
  VAT psegs m' (SPF + P_V_OFF) (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) payload -> mem_inv psegs m' ->
  munch [(SPF + P_V_OFF + 16, SPF + P_V_OFF + 24)] m m' -> wmono psegs m m' ->
  rd_ok SPF lo (set_pc v (mv_pc v + 1)) payload m'.
Proof.
  intros SPF lo v payload m m' (V & WF & MI & PB & PRE & ST) LT L V1 PB1 MI1 MU WM.
  pose proof (u8_pre_next _ _ _ PRE) as PRE1. rewrite (u8_pc_in4 v LT) in V1, PRE1.
  split; [exact V1|]. split; [exact (proj1 PRE1)|]. split; [exact MI1|]. split; [exact PB1|]. split; [exact PRE1|].
  eapply stk_u8_4; [exact ST| exact MU| exact WM| exact L].
Qed.

(* ------------------------------------------------------------------ *)
(** ** V_slot, target_run+0x1c48: "if (avail < 2) short-line else { slot = u8; kind = u8; if (slot >= 16) range-line
       else line(slot, kind, h[slot].kind, (unsigned)h[slot].kind == kind) }" (11-15 P_tr_Vc.v:318) *)
(* ------------------------------------------------------------------ *)
Lemma tr_V5u : forall (Q : machine_state -> Prop) (SPF c cl lo : Z) (k : pconst) (af rep : Z) (v : vmc) (payload : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word),
  AddrU.img_hi <= lo -> lo + 32 <= SPF -> SPF + P_TR_FRAME <= 2^64 -> mv_prog v + mv_prog_len v <= lo ->
  rd_ok SPF lo v payload m -> PCONSTS m SPF k af rep ->
  let slot := zbyte_at payload (mv_pc v) in let want := zbyte_at payload (mv_pc v + 1) in
  (* exit 1: fewer than 2 operand bytes: the short line (ra target_run+0x1d10) *)
  (mv_frame_end v - mv_pc v < 2 ->
     evt psegs Q (MS (plregs SPF c cl (Z_to_bv 64 P_R_SHORT4) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + P_V_OFF)) (Z_to_bv 64 P_FMT_SLOT_SHORT)
                          x12 x13 x14 x15 x16 x17 x18 x21 (Z_to_bv 64 16) x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs))) ->
  (* exit 2: slot out of range: the range FAIL line (ra = the FAIL tail), a2 = s0 = slot *)
  (forall (m' : word -> option byte) (y13 : word), 2 <= mv_frame_end v - mv_pc v -> 16 <= slot ->
     rd_ok SPF lo (set_pc v (mv_pc v + 2)) payload m' -> munch [(SPF + P_V_OFF + 16, SPF + P_V_OFF + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (plregs SPF c cl (Z_to_bv 64 P_T_FAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 slot) x9 (Z_to_bv 64 (SPF + P_V_OFF)) (Z_to_bv 64 P_FMT_SLOT_RANGE)
                          (Z_to_bv 64 slot) y13 x14 x15 x16 x17 x18 x21 (Z_to_bv 64 16) x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  (* exit 3: the line (ra target_run+0x2778): s0 = slot, s1 = want, s2 = h[slot].kind, a2..a5 = slot, want, kind, pass/FAIL *)
  (forall (m' : word -> option byte) (kd p n : Z), 2 <= mv_frame_end v - mv_pc v -> slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (kd, p, n) ->
     rd_ok SPF lo (set_pc v (mv_pc v + 2)) payload m' -> munch [(SPF + P_V_OFF + 16, SPF + P_V_OFF + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (plregs SPF c cl (Z_to_bv 64 P_R_SLOT) x3 x4 x5 x6 x7 (Z_to_bv 64 slot) (Z_to_bv 64 want) (Z_to_bv 64 (SPF + P_V_OFF))
                          (Z_to_bv 64 P_FMT_SLOT) (Z_to_bv 64 slot) (Z_to_bv 64 want) (Z_to_bv 64 kd) (Z_to_bv 64 (pf_str4 (kd =? want))) x16 x17
                          (Z_to_bv 64 kd) x21 (Z_to_bv 64 16) x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_SLOT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros LO0 LO SPB PLO RD (BC & BA & BB). cbv zeta. intros K1 K2 K3.
  pose proof RD as (V & WF & MI & PB & PRE & ST).
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
  unfold zu64 in R1, R2. unfold NHANDLES in HL.
  pose proof PRE as (_ & _ & _ & _ & PL & LE & FE & _).
  pose proof (zbyte_at_range payload (mv_pc v)) as BRs. pose proof (zbyte_at_range payload (mv_pc v + 1)) as BRw.
  unf. unfold P_V_OFF, P_TR_FRAME in *.
  vat_open V.
  (* ld pc ; ld fe ; sub avail ; bltu s11 (= 1),avail -> body *)
  zstep. zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 2) as [LT|GE].
  { br_f Br. clear Br. (* auipc ; addi fmt ; j ; addi a0 ; jal *) zstep. zstep. zstep. zstep. zstep. apply (K1 LT). }
  br_t Br. clear Br. clear V.
  (* target_run+0x1e68: addi a0 ; jal dsl_u8 (the slot) *)
  zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SPF + 504) v payload m); [exact (proj1 RD)| exact PB| exact MI| exact PRE]|].
  cbv beta. intros ms1 (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x1e70))) by (cbn; lia).
  rewrite (u8_val_in4 v payload) by lia.
  pose proof (rd_ok_u8_4 SPF lo v payload m m1 RD ltac:(lia) ltac:(lia) V1 PB1 MI1 MU1 WM1) as RD1. clear V1 PB1.
  pose proof RD1 as (V1 & WF1 & _ & PB1 & PRE1 & ST1).
  (* mv s0,a0 ; addi a0 ; jal dsl_u8 (the kind) *)
  zstep. zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SPF + 504) (set_pc v (mv_pc v + 1)) payload m1); [exact V1| exact PB1| exact MI1| exact PRE1]|].
  cbv beta. intros ms2 (z11 & z12 & z13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x1e7c))) by (cbn; lia).
  rewrite (u8_val_in4 (set_pc v (mv_pc v + 1)) payload) by (rewrite set_pc_pc4, set_pc_fe4; lia). rewrite set_pc_pc4.
  pose proof (rd_ok_u8_4 SPF lo (set_pc v (mv_pc v + 1)) payload m1 m2 RD1 ltac:(rewrite set_pc_pc4, set_pc_fe4; lia) ltac:(lia) V2 PB2 MI2 MU2 WM2) as RD2.
  rewrite set_pc_set_pc4, set_pc_pc4 in RD2. replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in RD2 by lia. clear V2 PB2.
  assert (MU : munch [(SPF + 504 + 16, SPF + 504 + 24)] m m2) by (eapply munch_trans; [exact MU1| exact MU2]).
  assert (WM : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
  (* bltu s0,s10 (= 16) -> the line *)
  zstep.
  destruct (Z.lt_ge_cases (zbyte_at payload (mv_pc v)) 16) as [SL|SG].
  2:{ br_f Br. clear Br. (* auipc ; addi fmt ; j ; addi a0 ; mv a2,s0 ; jal *) zstep. zstep. zstep. zstep. zstep. zstep.
      eapply (K2 m2); [lia| lia| exact RD2| exact MU| exact WM]. }
  br_t Br. clear Br.
  (* the bands in m2 *)
  assert (BC2 : rw_cells psegs m2 (SPF + P_BANDC_OFF) (const_cellsC SPF)).
  { eapply (cells_u8_4 SPF); [exact BC| exact MU| exact WM|]. unfold P_BANDC_OFF, P_V_OFF. cbn. lia. }
  assert (BB2 : rw_cells psegs m2 (SPF + P_BANDB_OFF) (const_cellsB k rep)).
  { eapply (cells_u8_4 SPF); [exact BB| exact MU| exact WM|]. unfold P_BANDB_OFF, P_V_OFF. rewrite const_cellsB_size. cbn. lia. }
  assert (EL : Z_to_bv 64 (Z.lnot (SPF + 696)) = Z_to_bv 64 (2^64 - 1 - (SPF + 696)) :> word).
  { apply bv_eq. rewrite lnot_val4 by lia. rewrite unsigned_lit by lia. reflexivity. }
  unfold const_cellsC, P_BANDC_OFF, P_VH_OFF in BC2. rewrite EL in BC2. unfold const_cellsB, P_BANDB_OFF in BB2.
  (* target_run+0x2578: mv s1,a0 ; slli 3 ; slli 5 ; sub ; ld a0,48(sp) ; bltu a0,a1 -> UBSan trap (not taken) *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (sl24_4 (zbyte_at payload (mv_pc v))) by lia.
  br_f Br. clear Br.
  (* the handle cell h[slot] of V *)
  destruct (nth_error (mv_h v) (Z.to_nat (zbyte_at payload (mv_pc v)))) as [[[kd p] n]|] eqn:NTH.
  2:{ exfalso. apply nth_error_None in NTH. lia. }
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  pose proof (proj1 RD2) as V2.
  apply (proj1 (VAT_hsplit psegs _ (SPF + P_V_OFF) (set_pc v (mv_pc v + 2)) HL)) in V2. destruct V2 as (VLO & VH & VHI).
  rewrite set_pc_h4 in VH.
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegs _ (SPF + P_V_OFF + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell, P_V_OFF in VE. clear VLO VHI VH1 VH2.
  replace (SPF + 504 + 192 + 24 * zbyte_at payload (mv_pc v)) with (SPF + 696 + 24 * zbyte_at payload (mv_pc v)) in VE by lia.
  unfold P_FNV_BASIS in BB2.
  (* slli 3 ; slli 5 ; sub ; add a1,s6,a1 ; lw s2,0(a1) *)
  zstep. zstep. zstep. rewrite (sl24_4 (zbyte_at payload (mv_pc v))) by lia. zstep.
  remember (SPF + 696 + 24 * zbyte_at payload (mv_pc v)) as hA eqn:EhA.
  zstep. rewrite (sx32_small kd) by lia. subst hA.
  (* beq s2,s1 *)
  zstep.
  pose proof (K3 m2 kd p n) as K3'. clear K3.
  destruct (Z.eqb_spec kd (zbyte_at payload (mv_pc v + 1))) as [E|NE].
  - br_t Br. clear Br.
    (* target_run+0x274c: auipc ; addi pass ; li s4,8 ; ld s3,224(sp) ; auipc ; addi fmt ; addi a0 ; mv a2 ; mv a3 ; mv a4 ; jal *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    try rewrite (proj2 (Z.eqb_eq _ _) E) in K3'. cbv beta iota delta [pf_str4 P_STR_PASS4 P_STR_FAIL4] in K3'.
    eapply K3'; [lia| lia| reflexivity| exact RD2| exact MU| exact WM].
  - br_f Br. clear Br.
    (* auipc ; addi FAIL ; j ; then as above from li s4,8 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    try rewrite (proj2 (Z.eqb_neq _ _) NE) in K3'. cbv beta iota delta [pf_str4 P_STR_PASS4 P_STR_FAIL4] in K3'.
    eapply K3'; [lia| lia| reflexivity| exact RD2| exact MU| exact WM].
Qed.

(* ------------------------------------------------------------------ *)
(** ** V_count, target_run+0x1ca8: "if (avail < 5) short-line else { sel = u8; want = u32; if (sel > 3) unknown-line
       else line(sel, want, counter[sel], want == counter[sel]) }" (11-15 P_tr_Vc.v:429) *)
(* ------------------------------------------------------------------ *)
Lemma tr_V2u : forall (Q : machine_state -> Prop) (SPF c cl lo : Z) (v : vmc) (payload : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word),
  AddrU.img_hi <= lo -> lo + 32 <= SPF -> SPF + P_TR_FRAME <= 2^64 -> mv_prog v + mv_prog_len v <= lo ->
  rd_ok SPF lo v payload m ->
  let sel := zbyte_at payload (mv_pc v) in let want := u32_at4 payload (mv_pc v + 1) in let got := count_got4 v sel in
  (* exit 1: fewer than 5 operand bytes: the short line (ra target_run+0x1d10) *)
  (mv_frame_end v - mv_pc v < 5 ->
     evt psegs Q (MS (plregs SPF c cl (Z_to_bv 64 P_R_SHORT4) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + P_V_OFF)) (Z_to_bv 64 P_FMT_COUNT_SHORT)
                          x12 x13 x14 x15 x16 x17 x18 x21 (Z_to_bv 64 16) x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs))) ->
  (* exit 2: sel > 3: the unknown FAIL line (ra = the FAIL tail), a2 = s0 = sel, s1 = want *)
  (forall (m' : word -> option byte) (y13 : word), 5 <= mv_frame_end v - mv_pc v -> 4 <= sel ->
     rd_ok SPF lo (set_pc v (mv_pc v + 5)) payload m' -> munch (rdW SPF) m m' -> wmono psegs m m' ->
     evt psegs Q (MS (plregs SPF c cl (Z_to_bv 64 P_T_FAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 sel) (Z_to_bv 64 want) (Z_to_bv 64 (SPF + P_V_OFF))
                          (Z_to_bv 64 P_FMT_COUNT_UNKNOWN) (Z_to_bv 64 sel) y13 x14 x15 x16 x17 x18 x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                      F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  (* exit 3: the line (ra target_run+0x2744): s0 = sel, s1 = want, s2 = got, a2..a5 = sel, want, got, pass/FAIL *)
  (forall (m' : word -> option byte), 5 <= mv_frame_end v - mv_pc v -> sel <= 3 ->
     rd_ok SPF lo (set_pc v (mv_pc v + 5)) payload m' -> munch (rdW SPF) m m' -> wmono psegs m m' ->
     evt psegs Q (MS (plregs SPF c cl (Z_to_bv 64 P_R_COUNT) x3 x4 x5 x6 x7 (Z_to_bv 64 sel) (Z_to_bv 64 want) (Z_to_bv 64 (SPF + P_V_OFF))
                          (Z_to_bv 64 P_FMT_COUNT) (Z_to_bv 64 sel) (Z_to_bv 64 want) (Z_to_bv 64 got) (Z_to_bv 64 (pf_str4 (want =? got))) x16 x17
                          (Z_to_bv 64 got) x21 (Z_to_bv 64 16) x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_COUNT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros LO0 LO SPB PLO RD. cbv zeta. intros K1 K2 K3.
  pose proof RD as (V & WF & MI & PB & PRE & ST).
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2.
  pose proof (wf_steps v WF) as C0. pose proof (wf_n_ok v WF) as C1. pose proof (wf_n_liberr v WF) as C2. pose proof (wf_n_skip v WF) as C3.
  unfold zu64 in R1, R2, C0, C1, C2, C3.
  pose proof PRE as (_ & _ & _ & _ & PL & LE & FE & _).
  pose proof (zbyte_at_range payload (mv_pc v)) as BRs. pose proof (u32_at4_range payload (mv_pc v + 1)) as WR.
  unf. unfold P_V_OFF, P_TR_FRAME in *.
  vat_open V.
  (* ld pc ; ld fe ; sub avail ; li 4 ; bltu 4,avail -> body *)
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 5) as [LT|GE].
  { br_f Br. clear Br. (* auipc ; addi fmt ; j ; addi a0 ; jal *) zstep. zstep. zstep. zstep. zstep. apply (K1 LT). }
  br_t Br. clear Br. clear V.
  (* target_run+0x1f08: addi a0 ; jal dsl_u8 (sel) *)
  zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SPF + 504) v payload m); [exact (proj1 RD)| exact PB| exact MI| exact PRE]|].
  cbv beta. intros ms1 (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x1f10))) by (cbn; lia).
  rewrite (u8_val_in4 v payload) by lia.
  pose proof (rd_ok_u8_4 SPF lo v payload m m1 RD ltac:(lia) ltac:(lia) V1 PB1 MI1 MU1 WM1) as RD1. clear V1 PB1.
  pose proof RD1 as (V1 & WF1 & _ & PB1 & PRE1 & ST1).
  (* mv s0,a0 ; addi a0 ; jal dsl_u32 (want) *)
  zstep. zstep. zstep.
  eapply evt_cut; [eapply (dsl_u32_spec SPF (SPF + 504) (set_pc v (mv_pc v + 1)) payload lo); [exact V1| exact PB1| exact MI1| exact PRE1| exact ST1| lia| lia| vmcbn; lia]|].
  cbv beta. intros ms2 (z1 & z11 & z12 & z13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x1f1c))) by (cbn; lia).
  assert (EU : u32_fun (mv_frame_end v) payload (mv_pc v + 1) = (u32_at4 payload (mv_pc v + 1), mv_pc v + 5)).
  { rewrite u32_fun_in4 by lia. f_equal. lia. }
  pose proof (u32_pre_next _ _ _ PRE1) as PRE2.
  unfold u32_val, u32_pc in *. rewrite set_pc_fe4, set_pc_pc4, EU in *. cbn [fst snd] in *. rewrite set_pc_set_pc4 in V2, PRE2.
  assert (RD2 : rd_ok SPF lo (set_pc v (mv_pc v + 5)) payload m2).
  { split; [exact V2|]. split; [exact (proj1 PRE2)|]. split; [exact MI2|]. split; [exact PB2|]. split; [exact PRE2| exact ST2]. }
  assert (MU : munch (rdW SPF) m m2).
  { eapply munch_trans; [| exact MU2]. eapply munch_weaken; [| exact MU1]. intros x Hx. unfold rdW in *. cbn in *. tauto. }
  assert (WM : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
  clear MU1 MU2 PB1 PB2.
  (* mv s1,a0 ; li a0,4 ; bltu s0,a0 -> the line *)
  zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (zbyte_at payload (mv_pc v)) 4) as [SL|SG].
  2:{ br_f Br. clear Br. (* auipc ; addi fmt ; addi a0 ; mv a2,s0 ; jal *) zstep. zstep. zstep. zstep. zstep.
      eapply (K2 m2); [lia| lia| exact RD2| exact MU| exact WM]. }
  br_t Br. clear Br.
  pose proof (K3 m2) as K3'. clear K3.
  pose proof (proj1 RD2) as V3. unfold P_V_OFF in V3. vat_open V3.
  (* target_run+0x261c: the counter select: addi a0,sp,584 ; beqz s0 -> ld *)
  zstep. zstep.
  Local Ltac count_tail4 K3' w g :=
    let Br := fresh "Br" in
    zstep; zstep; destruct (Z.eqb_spec w g) as [EQ|NEQ];
    [ br_t Br; clear Br; do 9 zstep; try rewrite (proj2 (Z.eqb_eq _ _) EQ) in K3'; cbv beta iota delta [pf_str4 P_STR_PASS4 P_STR_FAIL4] in K3'
    | br_f Br; clear Br; do 10 zstep; try rewrite (proj2 (Z.eqb_neq _ _) NEQ) in K3'; cbv beta iota delta [pf_str4 P_STR_PASS4 P_STR_FAIL4] in K3' ].
  destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 0) as [S0|N0].
  { br_t Br. clear Br. rewrite S0 in K3' |- *. cbn [count_got4 Z.eqb] in K3'.
    count_tail4 K3' (u32_at4 payload (mv_pc v + 1)) (mv_steps v); (eapply K3'; [lia| lia| exact RD2| exact MU| exact WM]). }
  br_f Br. clear Br.
  (* addi a0,sp,600 ; li a1,2 ; beq s0,a1 -> ld *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 2) as [S2|N2].
  { br_t Br. clear Br. rewrite S2 in K3' |- *. cbn [count_got4 Z.eqb Pos.eqb] in K3'.
    count_tail4 K3' (u32_at4 payload (mv_pc v + 1)) (mv_n_liberr v); (eapply K3'; [lia| lia| exact RD2| exact MU| exact WM]). }
  br_f Br. clear Br.
  (* addi a0,sp,592 ; beq s0,s11 (= 1) -> ld *)
  zstep. zstep.
  destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 1) as [S1|N1].
  { br_t Br. clear Br. rewrite S1 in K3' |- *. cbn [count_got4 Z.eqb Pos.eqb] in K3'.
    count_tail4 K3' (u32_at4 payload (mv_pc v + 1)) (mv_n_ok v); (eapply K3'; [lia| lia| exact RD2| exact MU| exact WM]). }
  br_f Br. clear Br.
  (* addi a0,sp,608 (sel = 3) *)
  zstep.
  assert (S3 : zbyte_at payload (mv_pc v) = 3) by lia. rewrite S3 in K3' |- *. cbn [count_got4 Z.eqb Pos.eqb] in K3'.
  count_tail4 K3' (u32_at4 payload (mv_pc v + 1)) (mv_n_skip v); (eapply K3'; [lia| lia| exact RD2| exact MU| exact WM]).
Qed.
