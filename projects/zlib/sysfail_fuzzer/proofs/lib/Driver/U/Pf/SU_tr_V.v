(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32.       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_V_stmts.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition SU_FMT_UNKNOWN : Z := AddrUS.a_target_run_16.      

Local Ltac unf := unfold slregsSU, SU_FNV_PRIME, SU_FNV_BASIS, SU_VOP_HEAD, SU_JOIN, SU_FAIL_TAIL, SU_DSL_VNOTE, SU_V_SNAP, SU_V_ALLOCS,
                         SU_V_UNKNOWN, SU_V_FETCH, SU_V_CHK, SU_T_NOTE_FAIL, SU_FMT_SHORT, SU_FMT_UNKNOWN, SU_FMT_ALLOCS, SU_VOP_TABLE,
                         SU_VH_OFF, SU_VH_END in *.

 
Definition chk_vmc (v : vmc) : vmc :=           
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v + 1) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).
Definition fail_vmc (v : vmc) : vmc :=          
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v + 1)
      1 (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

Lemma chk_wf : forall v, vmc_wf v -> mv_n_chk v + 1 < 2^64 -> vmc_wf (chk_vmc v).
Proof. intros v WF B. pose proof (wf_n_chk v WF) as R. unfold zu64 in R. destruct WF; split; cbn; try assumption. unfold zu64. lia. Qed.
Lemma fail_wf : forall v, vmc_wf v -> mv_n_fail v + 1 < 2^64 -> vmc_wf (fail_vmc v).
Proof. intros v WF B. pose proof (wf_n_fail v WF) as R. unfold zu64 in R. destruct WF; split; cbn; try assumption; unfold zu64, zi31; lia. Qed.



Lemma tr_VHSU : forall (Q : machine_state -> Prop) (SPF rep : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> VAT psegsUS m (SPF + 432) v -> vmc_wf v -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SPF + 176) [C8 (Z_to_bv 64 SU_FMT_SHORT)] ->
  mv_n_chk v + 1 < 2^64 -> mv_n_fail v + 1 < 2^64 ->
   
  (forall (m' : word -> option byte), mv_frame_end v = mv_pc v ->
     VAT psegsUS m' (SPF + 432) (fail_vmc (chk_vmc v)) -> munch [(SPF + 552, SPF + 572)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x298))) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432))
                          (Z_to_bv 64 SU_FMT_SHORT) x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m' (seg_rom psegsUS))) ->
   
  (mv_frame_end v <> mv_pc v ->
     evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_frame_end v)) x12 x13 x14 x15 x16 x17
                          x20 x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_V_FETCH) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_VOP_HEAD) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI FS B1 B2 K1 K2. unfold SU_TR_FRAME in SPB. unf.
  pose proof (munch_refl [(SPF + 552, SPF + 572)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_n_chk v WF) as R3. pose proof (wf_n_fail v WF) as R4.
  unfold zu64 in R1, R2, R3, R4.
  vat_open V.
   
  zstep. zstep. zstep.
  destruct (Z.eq_dec (mv_frame_end v) (mv_pc v)) as [EQ|NE].
  2:{ br_t Br. clear Br. apply (K2 NE). }
  br_f Br. clear Br.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply (K1 _ EQ); [unfold fail_vmc, chk_vmc; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.

 
Lemma tr_J_stubSU : forall (Q : machine_state -> Prop) (a : Z) (R : bvmap 5 word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  In a [(addr! (AddrUS.f_target_run + 0x298)); (addr! (AddrUS.f_target_run + 0x44c))] ->
  evt psegsUS Q (MS R F (Z_to_bv 64 SU_JOIN) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS R F (Z_to_bv 64 a) fc None m (seg_rom psegsUS)).
Proof.
  intros Q a R F fc m HIN K. unf.
  destruct HIN as [<-|[<-|[]]]; (zstep; exact K).
Qed.

 
Lemma tr_F_stubSU : forall (Q : machine_state -> Prop) (R : bvmap 5 word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  evt psegsUS Q (MS R F (Z_to_bv 64 SU_FAIL_TAIL) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS R F (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x56c))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q R F fc m K. unf. zstep. exact K.
Qed.

 
Lemma tr_TfailSU : forall (Q : machine_state -> Prop) (SPF rep : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> VAT psegsUS m (SPF + 432) v -> vmc_wf v -> mem_inv psegsUS m -> mv_n_fail v + 1 < 2^64 ->
  (forall (m' : word -> option byte),
     VAT psegsUS m' (SPF + 432) (fail_vmc v) -> munch [(SPF + 560, SPF + 572)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (mv_n_fail v + 1)) x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_JOIN) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_FAIL_TAIL) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI B K. unfold SU_TR_FRAME in SPB. unf.
  pose proof (munch_refl [(SPF + 560, SPF + 572)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  pose proof (wf_n_fail v WF) as R4. unfold zu64 in R4.
  vat_open V.
  zstep. zstep. zstep. zstep.
  eapply K; [unfold fail_vmc; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.



Lemma z7_cases : forall z, 1 <= z <= 7 -> z = 1 \/ z = 2 \/ z = 3 \/ z = 4 \/ z = 5 \/ z = 6 \/ z = 7.
Proof. intros z Hz. lia. Qed.

Lemma tr_VDSU : forall (Q : machine_state -> Prop) (SPF rep : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> VAT psegsUS m (SPF + 432) v -> mem_inv psegsUS m ->
  u8ro psegsUS m (mv_prog v) payload -> u8_pre (SPF + 432) v payload ->
  mv_pc v < mv_frame_end v -> mv_n_chk v + 1 < 2^64 ->
  let sub := zbyte_at payload (mv_pc v) in
  let v1 := set_pc v (mv_pc v + 1) in
  let RA := Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x310)) in
  let W := [(SPF + 432 + 16, SPF + 432 + 24); (SPF + 552, SPF + 560)] in
   
  (forall (m' : word -> option byte) (y13 : word), sub = 8 ->
     VAT psegsUS m' (SPF + 432) v1 -> u8ro psegsUS m' (mv_prog v) payload -> munch W m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (slregsSU SPF rep RA x3 x4 x5 x6 x7 (Z_to_bv 64 8) (Z_to_bv 64 8) (Z_to_bv 64 8) y13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_V_ALLOCS) fc None m' (seg_rom psegsUS))) ->
   
  (forall (m' : word -> option byte) (y13 : word), sub = 0 ->
     VAT psegsUS m' (SPF + 432) v1 -> u8ro psegsUS m' (mv_prog v) payload -> munch W m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (slregsSU SPF rep RA x3 x4 x5 x6 x7 (Z_to_bv 64 0) (Z_to_bv 64 8) (Z_to_bv 64 0) y13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_V_SNAP) fc None m' (seg_rom psegsUS))) ->
   
  (forall (m' : word -> option byte) (y10 y11 y13 : word), 9 <= sub ->
     VAT psegsUS m' (SPF + 432) (chk_vmc v1) -> u8ro psegsUS m' (mv_prog v) payload -> munch W m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (slregsSU SPF rep RA x3 x4 x5 x6 x7 y10 y11 (Z_to_bv 64 sub) y13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_V_UNKNOWN) fc None m' (seg_rom psegsUS))) ->
   
  (forall (m' : word -> option byte) (y10 y11 y12 y13 : word), 1 <= sub <= 7 ->
     VAT psegsUS m' (SPF + 432) (chk_vmc v1) -> u8ro psegsUS m' (mv_prog v) payload -> munch W m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (slregsSU SPF rep RA x3 x4 x5 x6 x7 y10 y11 y12 y13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 (SU_V_ENTRY sub)) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_V_FETCH) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB V MI PB PRE PCFE BC. cbv zeta. intros KA KB KC KD. unfold SU_TR_FRAME in SPB. unf.
  pose proof PRE as (WF & _).
  pose proof (wf_n_chk v WF) as R3. unfold zu64 in R3.
   
  assert (PBW : forall m', munch [(SPF + 432 + 16, SPF + 432 + 24); (SPF + 552, SPF + 560)] m m' -> u8ro psegsUS m' (mv_prog v) payload).
  { intros m' MU'. eapply u8ro_transport; [exact PB| exact MU'|].
    destruct PRE as (_ & _ & _ & VB & PL & _ & _ & _ & SEP). unfold VSIZE in VB. cbn [disjoint_from]. rewrite PL.
    unfold VSIZE in SEP. destruct SEP; repeat split; lia. }
   
  zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SPF + 432) v payload m F fc); [exact V| exact PB| exact MI| exact PRE]|].
  cbv beta. intros ms1 (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x310))) by (cbn; lia).
  unfold u8_val, u8_pc in *. replace (mv_pc v <? mv_frame_end v) with true in * by (symmetry; apply Z.ltb_lt; exact PCFE).
  pose proof (zbyte_at_range payload (mv_pc v)) as BR.
  set (sub := zbyte_at payload (mv_pc v)) in *.
  assert (MUW : munch [(SPF + 432 + 16, SPF + 432 + 24); (SPF + 552, SPF + 560)] m m1)
    by (eapply munch_weaken; [| exact MU1]; unfold sub_fp; intros x (H1 & _); exact (conj H1 I)).
   
  zstep. zstep.
  replace (Z.land sub 255) with sub in * by (change 255 with (Z.ones 8); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
  zstep. zstep.
  destruct (Z.eq_dec sub 8) as [E8|N8].
  { br_t Br. clear Br. rewrite E8. eapply (KA m1 y13 E8); [exact V1| exact PB1| exact MUW| exact WM1| exact MI1]. }
  br_f Br. clear Br.
   
  zstep.
  destruct (Z.eq_dec sub 0) as [E0|N0].
  { br_f Br. clear Br. rewrite E0. eapply (KB m1 y13 E0); [exact V1| exact PB1| exact MUW| exact WM1| exact MI1]. }
  br_t Br. clear Br.
   
  clear MU1. vat_open V1.
  zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.le_gt_cases sub 7) as [LE7|GT7].
  2:{ br_t Br. clear Br.
      eapply KC; [lia| unfold chk_vmc, set_pc; vat_close; exact V1| apply PBW; exact MUW| exact MUW| exact WM1| exact MI1]. }
  br_f Br. clear Br.
   
  destruct (z7_cases sub ltac:(lia)) as [E|[E|[E|[E|[E|[E|E]]]]]].
  all: rewrite E.
  Local Ltac vd_caseU E KD V1 PBW MUW WM1 MI1 :=
    zstep; zstep; zstep; zstep; zstep; zstep; zstep;
    lazymatch type of E with _ = ?kv =>
      let e := eval vm_compute in (SU_V_ENTRY kv) in change (Z_to_bv 64 e) with (Z_to_bv 64 (SU_V_ENTRY kv)); rewrite E in KD;
      eapply KD; [lia| unfold chk_vmc, set_pc; vat_close; exact V1| apply PBW; exact MUW| exact MUW| exact WM1| exact MI1] end.
  - vd_caseU E KD V1 PBW MUW WM1 MI1.
  - vd_caseU E KD V1 PBW MUW WM1 MI1.
  - vd_caseU E KD V1 PBW MUW WM1 MI1.
  - vd_caseU E KD V1 PBW MUW WM1 MI1.
  - vd_caseU E KD V1 PBW MUW WM1 MI1.
  - vd_caseU E KD V1 PBW MUW WM1 MI1.
  - vd_caseU E KD V1 PBW MUW WM1 MI1.
Qed.



Lemma tr_VUSU : forall (Q : machine_state -> Prop) (SPF rep : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_FAIL_TAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_UNKNOWN) x12 x13 x14 x15 x16
                          x17 x20 x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_DSL_VNOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_V_UNKNOWN) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unf.
   
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma swrap32_mod32U : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof.
  intros z. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2^31). change (bv_modulus 32) with (2^32).
  pose proof (Z.div_mod (z + 2^31) (2^32) ltac:(lia)) as E.
  replace ((z + 2 ^ 31) mod 2 ^ 32 - 2 ^ 31) with (z + (- ((z + 2^31) / 2^32)) * 2^32) by lia.
  apply Z_mod_plus_full.
Qed.
Lemma mod64_mod32U : forall z, (z mod 2^64) mod 2^32 = z mod 2^32.
Proof. intros z. symmetry. apply Znumtheory.Zmod_div_mod; [lia| lia|]. exists (2^32). reflexivity. Qed.
Lemma subw_mod32U : forall n ab, bv_unsigned (Z_to_bv 64 (bv_swrap 32 (n - bv_unsigned (sx32 (Z_to_bv 64 ab))))) mod 2^32 = (n - ab) mod 2^32.
Proof.
  intros n ab. unfold sx32. rewrite !unsigned_lit_wrap. rewrite mod64_mod32U, swrap32_mod32U.
  rewrite Zminus_mod. rewrite mod64_mod32U, swrap32_mod32U, mod64_mod32U. rewrite <- Zminus_mod. reflexivity.
Qed.



Lemma tr_V8SU : forall (Q : machine_state -> Prop) (SPF rep n : Z) (v : vmc) (bits : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> VAT psegsUS m (SPF + 432) v -> vmc_wf v -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SPF + 96) [C8 (Z_to_bv 64 SU_FMT_ALLOCS)] ->
  rw_cells psegsUS m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 n)] -> 0 <= n < 2^31 ->
  (forall (y12 : word), bv_unsigned y12 mod 2^32 = (n - mv_alloc_base v) mod 2^32 ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x44c))) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432))
                          (Z_to_bv 64 SU_FMT_ALLOCS) y12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_V_ALLOCS) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI FA AEF NB K. unfold SU_TR_FRAME in SPB. unf.
  pose proof (wf_alloc_base v WF) as R1. unfold zu32 in R1.
   
  zstep.
  eapply evt_cut; [eapply (aef_alloc_count_spec); [exact AEF| exact NB]|]. cbv beta. intros ms1 ->.
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x438))) by (cbn; lia).
  vat_open V.
   
  zstep. zstep. zstep. zstep. zstep.
  eapply K. apply subw_mod32U.
Qed.

 
 
 
 
Definition rd_okSU (SPF lo : Z) (v : vmc) (payload : list byte) (m : word -> option byte) : Prop :=
  VAT psegsUS m (SPF + 432) v /\ vmc_wf v /\ mem_inv psegsUS m /\ u8ro psegsUS m (mv_prog v) payload /\ u8_pre (SPF + 432) v payload
  /\ stk psegsUS m lo SPF.
 
Definition rdWSU (SPF : Z) : list (Z * Z) := [(SPF + 432 + 16, SPF + 432 + 24); (SPF - 32, SPF)].

Lemma stk_u8SU : forall SPF lo m m', stk psegsUS m lo SPF -> munch [(SPF + 432 + 16, SPF + 432 + 24)] m m' -> wmono psegsUS m m' ->
  lo <= SPF -> stk psegsUS m' lo SPF.
Proof.
  intros SPF lo m m' S MU WM L. eapply stk_transport_disjoint; [exact S| exact MU| exact WM|].
  cbn. split; [lia| exact I].
Qed.

Lemma cells_u8SU : forall SPF A cs m m', rw_cells psegsUS m A cs -> munch [(SPF + 432 + 16, SPF + 432 + 24)] m m' -> wmono psegsUS m m' ->
  (A + Z.of_nat (cells_size cs) <= SPF + 432 + 16 \/ SPF + 432 + 24 <= A) -> rw_cells psegsUS m' A cs.
Proof.
  intros SPF A cs m m' H MU WM D. eapply rw_cells_transport; [exact H| exact MU| exact WM|].
  cbn. split; [lia| exact I].
Qed.

Lemma cells_rdSU : forall SPF A cs m m', rw_cells psegsUS m A cs -> munch (rdWSU SPF) m m' -> wmono psegsUS m m' ->
  SPF <= A -> (A + Z.of_nat (cells_size cs) <= SPF + 432 + 16 \/ SPF + 432 + 24 <= A) -> rw_cells psegsUS m' A cs.
Proof.
  intros SPF A cs m m' H MU WM L D. eapply rw_cells_transport; [exact H| exact MU| exact WM|].
  unfold rdWSU. cbn. split; [lia| split; [lia| exact I]].
Qed.

 
Lemma u8_val_inSU : forall v payload, mv_pc v < mv_frame_end v -> u8_val v payload = zbyte_at payload (mv_pc v).
Proof. intros v payload H. unfold u8_val. replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact H). reflexivity. Qed.
Lemma u8_pc_inSU : forall v, mv_pc v < mv_frame_end v -> u8_pc v = mv_pc v + 1.
Proof. intros v H. unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact H). reflexivity. Qed.
Lemma set_pc_pcSU : forall v p, mv_pc (set_pc v p) = p. Proof. reflexivity. Qed.
Lemma set_pc_feSU : forall v p, mv_frame_end (set_pc v p) = mv_frame_end v. Proof. reflexivity. Qed.
Lemma set_pc_progSU : forall v p, mv_prog (set_pc v p) = mv_prog v. Proof. reflexivity. Qed.
Lemma set_pc_hSU : forall v p, mv_h (set_pc v p) = mv_h v. Proof. reflexivity. Qed.
Lemma set_pc_set_pcSU : forall v a b, set_pc (set_pc v a) b = set_pc v b. Proof. reflexivity. Qed.

 
Lemma u32_pre_nextSU : forall vA v payload, u8_pre vA v payload -> u8_pre vA (set_pc v (u32_pc v payload)) payload.
Proof.
  intros vA v payload PRE. pose proof PRE as (WF & AL & VP & VB & PL & LE & FE & PP & SEP).
  pose proof (u32_wf v payload WF LE) as WF2.
  pose proof (u32_bounds (mv_frame_end v) payload (mv_pc v) LE) as [_ B].
  unfold u32_pc in *. set (q := snd (u32_fun (mv_frame_end v) payload (mv_pc v))) in *.
  split; [exact WF2|]. vmcbn. repeat split; try assumption; lia.
Qed.

 
Lemma rd_ok_u8SU : forall SPF lo v payload m m', rd_okSU SPF lo v payload m -> mv_pc v < mv_frame_end v -> lo <= SPF ->
  VAT psegsUS m' (SPF + 432) (set_pc v (u8_pc v)) -> u8ro psegsUS m' (mv_prog v) payload -> mem_inv psegsUS m' ->
  munch [(SPF + 432 + 16, SPF + 432 + 24)] m m' -> wmono psegsUS m m' ->
  rd_okSU SPF lo (set_pc v (mv_pc v + 1)) payload m'.
Proof.
  intros SPF lo v payload m m' (V & WF & MI & PB & PRE & ST) LT L V1 PB1 MI1 MU WM.
  pose proof (u8_pre_next _ _ _ PRE) as PRE1. rewrite (u8_pc_inSU v LT) in V1, PRE1.
  split; [exact V1|]. split; [exact (proj1 PRE1)|]. split; [exact MI1|]. split; [exact PB1|]. split; [exact PRE1|].
  eapply stk_u8SU; [exact ST| exact MU| exact WM| exact L].
Qed.

 
Definition u32_at4SU (payload : list byte) (pc : Z) : Z :=
  zbyte_at payload pc + 256 * zbyte_at payload (pc + 1) + 65536 * zbyte_at payload (pc + 2) + 16777216 * zbyte_at payload (pc + 3).
Lemma u32_fun_in4SU : forall fe payload pc, pc + 4 <= fe -> u32_fun fe payload pc = (u32_at4SU payload pc, pc + 4).
Proof.
  intros fe payload pc H. unfold u32_fun, obyte, u32_at4SU.
  replace (pc <? fe) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (pc + 1 <? fe) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (pc + 1 + 1 <? fe) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (pc + 1 + 1 + 1 <? fe) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (pc + 1 + 1) with (pc + 2) by lia. replace (pc + 2 + 1) with (pc + 3) by lia. f_equal. lia.
Qed.
Lemma u32_at4SU_range : forall payload pc, 0 <= u32_at4SU payload pc < 2^32.
Proof.
  intros payload pc. unfold u32_at4SU.
  pose proof (zbyte_at_range payload pc). pose proof (zbyte_at_range payload (pc + 1)).
  pose proof (zbyte_at_range payload (pc + 2)). pose proof (zbyte_at_range payload (pc + 3)). lia.
Qed.

 
Lemma rd_ok_u32SU : forall SPF lo v payload m m', rd_okSU SPF lo v payload m -> mv_pc v + 4 <= mv_frame_end v ->
  VAT psegsUS m' (SPF + 432) (set_pc v (u32_pc v payload)) -> u8ro psegsUS m' (mv_prog v) payload -> mem_inv psegsUS m' ->
  stk psegsUS m' lo SPF ->
  u32_val v payload = u32_at4SU payload (mv_pc v) /\ rd_okSU SPF lo (set_pc v (mv_pc v + 4)) payload m'.
Proof.
  intros SPF lo v payload m m' (V & WF & MI & PB & PRE & ST) LE4 V1 PB1 MI1 ST1.
  pose proof (u32_pre_nextSU _ _ _ PRE) as PRE1.
  assert (EU : u32_fun (mv_frame_end v) payload (mv_pc v) = (u32_at4SU payload (mv_pc v), mv_pc v + 4)) by (apply u32_fun_in4SU; lia).
  unfold u32_val, u32_pc in *. rewrite EU in *. cbn [fst snd] in *.
  split; [reflexivity|].
  split; [exact V1|]. split; [exact (proj1 PRE1)|]. split; [exact MI1|]. split; [exact PB1|]. split; [exact PRE1| exact ST1].
Qed.

 
Lemma lnot_valSU : forall x, 0 <= x < 2^64 -> bv_unsigned (Z_to_bv 64 (Z.lnot x)) = 2^64 - 1 - x.
Proof.
  intros x H. rewrite Z.lnot_eq_pred_opp. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  symmetry. apply (Z.mod_unique _ _ (-1)); lia.
Qed.
 
Lemma sl24SU : forall s, 0 <= s < 256 -> Z.shiftl s 5 + - Z.land (Z.shiftl s 3) 18446744073709551615 = 24 * s.
Proof.
  intros s H. rewrite !Z.shiftl_mul_pow2 by lia. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change (2^5) with 32. change (2^3) with 8. rewrite Z.mod_small by lia. lia.
Qed.
