(*                          (api r2          UBSAN, pin                     , lps         ): the machine walks of the VM
   frame's head, fetch / dispatch, allocs, unknown and FAIL tail (target_run+0x2a0 .. ). Port of the 11-15 plain
   D17b/DP/Sp/P_tr_V.v (tr_VH, tr_Tfail, tr_VD, tr_V8, tr_VU, tr_J_stub) to the r2 UBSan pin: V at SPF+504, frame 1312;
   dsl_u8 is OUT OF LINE in the UBSan pin (U_u8.dsl_u8_spec, built in w2); the short / allocs format pointers are loaded
   from the constant bands (PSpFrame.const_cells / const_cellsB). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg F_allocinj.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_V_stmts.   (* the fixed VM labels: P_V_FETCH .. P_T_FAIL, P_V_ENTRY *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** ** the VM frame's cut points (r2 UBSan): U_V_stmts' P_V_FETCH +0x394, P_V_SNAP +0x3ac, P_V_ALLOCS +0x49c, P_V_UNKNOWN +0x1c98,
    P_T_FAIL +0x1f3c, P_V_ENTRY sub (the VM sub-op table word sub - 1) *)
Definition P_FMT_UNKNOWN : Z := AddrU.a_target_run_53.               (** "expect unknown sub=%u FAIL\n" *)

Local Ltac unf := unfold plregs, P_FNV_BASIS, P_VOP_HEAD, P_JOIN, P_DSL_VNOTE, P_V_FETCH, P_V_SNAP, P_V_ALLOCS, P_V_UNKNOWN, P_T_FAIL,
                         P_FMT_UNKNOWN, P_FMT_SHORT, P_FMT_ALLOCS, P_VH_OFF, P_VH_END, P_BAND_OFF, P_BANDB_OFF in *.

(** ** V after the VM's own bookkeeping steps (11-15 P_tr_V.v, unchanged) *)
Definition chk_vmc (v : vmc) : vmc :=          (* n_chk++ *)
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v + 1) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).
Definition fail_vmc (v : vmc) : vmc :=         (* n_fail++, failed := 1 *)
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v + 1)
      1 (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

Lemma chk_wf : forall v, vmc_wf v -> mv_n_chk v + 1 < 2^64 -> vmc_wf (chk_vmc v).
Proof. intros v WF B. pose proof (wf_n_chk v WF) as R. unfold zu64 in R. destruct WF; split; cbn; try assumption. unfold zu64. lia. Qed.
Lemma fail_wf : forall v, vmc_wf v -> mv_n_fail v + 1 < 2^64 -> vmc_wf (fail_vmc v).
Proof. intros v WF B. pose proof (wf_n_fail v WF) as R. unfold zu64 in R. destruct WF; split; cbn; try assumption; unfold zu64, zi31; lia. Qed.

(** ** VH, target_run+0x2a0: "if (frame_end == pc) { n_chk++; n_fail++; failed = 1; dsl_vnote(V, "expect short sub=- FAIL\n"); return; }"
    (the note site: ra = target_run+0x2d4, a `j join`); else on to the fetch target_run+0x394 with a0 = pc, a1 = frame_end *)
Lemma tr_VH : forall (Q : machine_state -> Prop) (SPF c cl : Z) (k : pconst) (rep : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + P_TR_FRAME <= 2^64 -> VAT psegs m (SPF + P_V_OFF) v -> vmc_wf v -> mem_inv psegs m ->
  rw_cells psegs m (SPF + P_BANDB_OFF) (const_cellsB k rep) ->
  mv_n_chk v + 1 < 2^64 -> mv_n_fail v + 1 < 2^64 ->
  (* exit 1: the empty frame *)
  (forall (m' : word -> option byte), mv_frame_end v = mv_pc v ->
     VAT psegs m' (SPF + P_V_OFF) (fail_vmc (chk_vmc v)) -> munch [(SPF + 624, SPF + 644)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (SPF + P_BANDB_OFF) (const_cellsB k rep) ->
     evt psegs Q (MS (plregs SPF c cl (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2d4))) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + P_V_OFF)) (Z_to_bv 64 P_FMT_SHORT)
                          x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  (* exit 2: operands present: the fetch *)
  (mv_frame_end v <> mv_pc v ->
     evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_frame_end v)) x12 x13 x14 x15 x16 x17 x18 x21 x26
                          x28 x29 x30 x31) F (Z_to_bv 64 P_V_FETCH) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 255) x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_VOP_HEAD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI BB B1 B2 K1 K2. unf. unfold P_V_OFF, P_TR_FRAME in *.
  pose proof (munch_refl [(SPF + 624, SPF + 644)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_n_chk v WF) as R3. pose proof (wf_n_fail v WF) as R4.
  unfold zu64 in R1, R2, R3, R4.
  pose proof BB as BB0. unfold const_cellsB in BB.
  vat_open V.
  (* ld pc ; ld frame_end ; bne fe,pc -> fetch *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec (mv_frame_end v) (mv_pc v)) as [EQ|NE].
  2:{ br_t Br. clear Br. apply (K2 NE). }
  br_f Br. clear Br.
  (* ld n_chk ; ld n_fail ; +1 ; +1 ; sd ; sd ; sw s11 (failed) ; addi a0 ; ld a1 (the short format, band B) ; jal vnote *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply (K1 _ EQ); [unfold fail_vmc, chk_vmc; vat_close; exact V| exact MU| exact WM| exact MI|].
  unfold const_cellsB. exact BB.
Qed.

(** the `j join` stubs after the VM's note sites (head short line, allocs line) and the `j fail` stub after the short lines *)
Lemma tr_J_stub : forall (Q : machine_state -> Prop) (a : Z) (R : bvmap 5 word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  In a [(addr! (AddrU.f_target_run + 0x2d4)); (addr! (AddrU.f_target_run + 0x4b4)); (addr! (AddrU.f_target_run + 0x1f4c))] ->
  evt psegs Q (MS R F (Z_to_bv 64 P_JOIN) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS R F (Z_to_bv 64 a) fc None m (seg_rom psegs)).
Proof.
  intros Q a R F fc m HIN K. unf.
  destruct HIN as [<-|[<-|[<-|[]]]]; (zstep; exact K).
Qed.
Lemma tr_F_stub : forall (Q : machine_state -> Prop) (R : bvmap 5 word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  evt psegs Q (MS R F (Z_to_bv 64 P_T_FAIL) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS R F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1d10))) fc None m (seg_rom psegs)).
Proof. intros Q R F fc m K. unf. zstep. exact K. Qed.

(** ** the FAIL tail, target_run+0x1f3c: "n_fail++; failed = 1" then the join *)
Lemma tr_Tfail : forall (Q : machine_state -> Prop) (SPF c cl : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + P_TR_FRAME <= 2^64 -> VAT psegs m (SPF + P_V_OFF) v -> vmc_wf v -> mem_inv psegs m -> mv_n_fail v + 1 < 2^64 ->
  (forall (m' : word -> option byte),
     VAT psegs m' (SPF + P_V_OFF) (fail_vmc v) -> munch [(SPF + 632, SPF + 644)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_n_fail v + 1)) x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 P_JOIN) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_T_FAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI B K. unf. unfold P_V_OFF, P_TR_FRAME in *.
  pose proof (munch_refl [(SPF + 632, SPF + 644)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_n_fail v WF) as R4. unfold zu64 in R4.
  vat_open V.
  zstep. zstep. zstep. zstep. zstep.
  eapply K; [unfold fail_vmc; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.

(** ** VD, target_run+0x394: "sub = dsl_u8(V)" (pc < frame_end here: the byte is read, pc++), then the dispatch:
    8 -> V_allocs; 0 -> V_snap; otherwise n_chk++ and 1..7 -> the vop table (P_VOP_ENTRY (sub - 1)), else V_unknown *)
Lemma z7_cases : forall z, 1 <= z <= 7 -> z = 1 \/ z = 2 \/ z = 3 \/ z = 4 \/ z = 5 \/ z = 6 \/ z = 7.
Proof. intros z Hz. lia. Qed.
(** the table exit of tr_VD: the jump target as [P_V_ENTRY sub], then exit D *)
Local Ltac tab_close E KD V1 MU2 WM1 MI1 :=
  lazymatch type of E with _ = ?kv =>
    let e := eval vm_compute in (P_V_ENTRY kv) in change (Z_to_bv 64 e) with (Z_to_bv 64 (P_V_ENTRY kv));
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      eapply (KD mx); [lia| unfold chk_vmc, set_pc; vat_close; exact V1| exact MU2| exact WM1| exact MI1] end end.
(** zext.b of a byte value *)
Lemma land255 : forall b, 0 <= b < 256 -> Z.land b 255 = b.
Proof. intros b H. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma tr_VD : forall (Q : machine_state -> Prop) (SPF c cl : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + P_TR_FRAME <= 2^64 -> VAT psegs m (SPF + P_V_OFF) v -> vmc_wf v -> mem_inv psegs m ->
  u8ro psegs m (mv_prog v) payload -> u8_pre (SPF + P_V_OFF) v payload ->
  mv_pc v < mv_frame_end v -> mv_n_chk v + 1 < 2^64 ->
  let sub := zbyte_at payload (mv_pc v) in
  let v1 := set_pc v (mv_pc v + 1) in
  (* exit A: sub = 8 -> V_allocs *)
  (forall (m' : word -> option byte) (y1 y11 y13 : word), sub = 8 ->
     VAT psegs m' (SPF + P_V_OFF) v1 -> u8ro psegs m' (mv_prog v) payload ->
     munch [(SPF + P_V_OFF + 16, SPF + P_V_OFF + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF c cl y1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 8) y11 (Z_to_bv 64 8) y13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                     F (Z_to_bv 64 P_V_ALLOCS) fc None m' (seg_rom psegs))) ->
  (* exit B: sub = 0 -> V_snap *)
  (forall (m' : word -> option byte) (y1 y11 y13 : word), sub = 0 ->
     VAT psegs m' (SPF + P_V_OFF) v1 -> u8ro psegs m' (mv_prog v) payload ->
     munch [(SPF + P_V_OFF + 16, SPF + P_V_OFF + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF c cl y1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) y11 (Z_to_bv 64 0) y13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                     F (Z_to_bv 64 P_V_SNAP) fc None m' (seg_rom psegs))) ->
  (* exit C: sub >= 9: V_unknown, n_chk bumped, a2 = sub *)
  (forall (m' : word -> option byte) (y1 y10 y11 y13 : word), 9 <= sub ->
     VAT psegs m' (SPF + P_V_OFF) (chk_vmc v1) ->
     munch [(SPF + P_V_OFF + 16, SPF + P_V_OFF + 24); (SPF + 624, SPF + 632)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF c cl y1 x3 x4 x5 x6 x7 x8 x9 y10 y11 (Z_to_bv 64 sub) y13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                     F (Z_to_bv 64 P_V_UNKNOWN) fc None m' (seg_rom psegs))) ->
  (* exit D: sub in 1..7: the table entry sub - 1, n_chk bumped *)
  (forall (m' : word -> option byte) (y1 y10 y11 y13 : word), 1 <= sub <= 7 ->
     VAT psegs m' (SPF + P_V_OFF) (chk_vmc v1) ->
     munch [(SPF + P_V_OFF + 16, SPF + P_V_OFF + 24); (SPF + 624, SPF + 632)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF c cl y1 x3 x4 x5 x6 x7 x8 x9 y10 y11 (Z_to_bv 64 sub) y13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                     F (Z_to_bv 64 (P_V_ENTRY sub)) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_FETCH) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PRE PCFE BC. cbv zeta. intros KA KB KC KD. unf. unfold P_V_OFF, P_TR_FRAME in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_n_chk v WF) as R3.
  unfold zu64 in R1, R2, R3.
  pose proof (zbyte_at_range payload (mv_pc v)) as BR.
  (* addi a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SPF + 504) v payload m); [exact V| exact PB| exact MI| exact PRE]|].
  cbv beta. intros ms1 (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x39c))) by (cbn; lia).
  unfold u8_val in *. unfold u8_pc in V1. replace (mv_pc v <? mv_frame_end v) with true in * by (symmetry; apply Z.ltb_lt; exact PCFE).
  (* mv a2,a0 ; zext.b a0 ; beq a0,s4(8) -> allocs *)
  zstep. zstep. zstep. rewrite (land255 (zbyte_at payload (mv_pc v))) by lia.
  destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 8) as [E8|N8].
  { br_t Br. clear Br. rewrite E8. eapply (KA m1); [exact E8| exact V1| exact PB1| exact MU1| exact WM1| exact MI1]. }
  br_f Br. clear Br.
  (* bnez a0 -> checks *)
  zstep.
  destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 0) as [E0|N0].
  { br_f Br. clear Br. rewrite E0. eapply (KB m1); [exact E0| exact V1| exact PB1| exact MU1| exact WM1| exact MI1]. }
  br_t Br. clear Br.
  (* target_run+0x4b8: ld n_chk ; addi +1 ; addi sub-1 ; sd n_chk ; li 6 ; bgeu 6,sub-1 -> table *)
  assert (MU2 : munch [(SPF + 504 + 16, SPF + 504 + 24); (SPF + 624, SPF + 632)] m m1).
  { eapply munch_weaken; [| exact MU1]. intros x Hx. cbn in *. tauto. }
  clear MU1 PB1.
  vat_open V1.
  zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.le_gt_cases (zbyte_at payload (mv_pc v)) 7) as [LE7|GT7].
  2:{ br_f Br. clear Br. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
        eapply (KC mx); [lia| unfold chk_vmc, set_pc; vat_close; exact V1| exact MU2| exact WM1| exact MI1] end. }
  br_t Br. clear Br.
  (* slli 2 ; auipc ; addi table ; add ; lw ; add ; jr *)
  destruct (z7_cases (zbyte_at payload (mv_pc v)) ltac:(lia)) as [E|[E|[E|[E|[E|[E|E]]]]]].
  all: rewrite E in *.
  all: zstep. all: zstep. all: zstep. all: zstep.
  - zstep. zstep. zstep. tab_close E KD V1 MU2 WM1 MI1.
  - zstep. zstep. zstep. tab_close E KD V1 MU2 WM1 MI1.
  - zstep. zstep. zstep. tab_close E KD V1 MU2 WM1 MI1.
  - zstep. zstep. zstep. tab_close E KD V1 MU2 WM1 MI1.
  - zstep. zstep. zstep. tab_close E KD V1 MU2 WM1 MI1.
  - zstep. zstep. zstep. tab_close E KD V1 MU2 WM1 MI1.
  - zstep. zstep. zstep. tab_close E KD V1 MU2 WM1 MI1.
Qed.

(** ** V_unknown, target_run+0x1c98: a1 = "expect unknown sub=%u FAIL\n" (a2 = sub from the dispatch), then the shared FAIL note
    target_run+0x1f38 (jal dsl_vnote, ra = the FAIL tail) *)
Lemma tr_VU : forall (Q : machine_state -> Prop) (SPF c cl : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  evt psegs Q (MS (plregs SPF c cl (Z_to_bv 64 P_T_FAIL) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + P_V_OFF)) (Z_to_bv 64 P_FMT_UNKNOWN) x12 x13 x14 x15 x16 x17
                       x18 x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_UNKNOWN) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unf. unfold P_V_OFF in *.
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** "subw" on the schedule count and V's alloc_base (an lw): the %u conversion only reads the low 32 bits (11-15 P_tr_V.v) *)
Lemma swrap32_mod32 : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof.
  intros z. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2^31). change (bv_modulus 32) with (2^32).
  pose proof (Z.div_mod (z + 2^31) (2^32) ltac:(lia)) as E.
  replace ((z + 2 ^ 31) mod 2 ^ 32 - 2 ^ 31) with (z + (- ((z + 2^31) / 2^32)) * 2^32) by lia.
  apply Z_mod_plus_full.
Qed.
Lemma mod64_mod32 : forall z, (z mod 2^64) mod 2^32 = z mod 2^32.
Proof. intros z. symmetry. apply Znumtheory.Zmod_div_mod; [lia| lia|]. exists (2^32). reflexivity. Qed.
Lemma subw_mod32 : forall n ab, bv_unsigned (Z_to_bv 64 (bv_swrap 32 (n - bv_unsigned (sx32 (Z_to_bv 64 ab))))) mod 2^32 = (n - ab) mod 2^32.
Proof.
  intros n ab. unfold sx32. rewrite !unsigned_lit_wrap. rewrite mod64_mod32, swrap32_mod32.
  rewrite Zminus_mod. rewrite mod64_mod32, swrap32_mod32, mod64_mod32. rewrite <- Zminus_mod. reflexivity.
Qed.

(** ** V_allocs, target_run+0x49c: "dsl_vnote(V, "allocs n=%u\n", tramp_alloc_count() - V->alloc_base)" (ra target_run+0x4b4, a `j join`);
    the format pointer is band A's word 4 *)
Lemma tr_V8 : forall (Q : machine_state -> Prop) (SPF c cl : Z) (k : pconst) (af rep n : Z) (v : vmc) (bits : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + P_TR_FRAME <= 2^64 -> VAT psegs m (SPF + P_V_OFF) v -> vmc_wf v -> mem_inv psegs m ->
  rw_cells psegs m (SPF + P_BAND_OFF) (const_cells k af rep) ->
  rw_cells psegs m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 n)] -> 0 <= n < 2^31 ->
  (forall (y12 : word), bv_unsigned y12 mod 2^32 = (n - mv_alloc_base v) mod 2^32 ->
     evt psegs Q (MS (plregs SPF c cl (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x4b4))) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + P_V_OFF)) (Z_to_bv 64 P_FMT_ALLOCS)
                          y12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_ALLOCS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI BA AEF NB K. unf. unfold P_V_OFF, P_TR_FRAME in *.
  pose proof (wf_alloc_base v WF) as R1. unfold zu32 in R1.
  (* jal tramp_alloc_count *)
  zstep.
  eapply evt_cut; [eapply (aef_alloc_count_spec); [exact AEF| exact NB]|]. cbv beta. intros ms1 ->.
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x4a0))) by (cbn; lia).
  vat_open V. unfold const_cells in BA.
  (* lw alloc_base ; subw ; addi a0 ; ld a1 (band A) ; jal vnote *)
  zstep. zstep. zstep. zstep. zstep.
  eapply K. apply subw_mod32.
Qed.
