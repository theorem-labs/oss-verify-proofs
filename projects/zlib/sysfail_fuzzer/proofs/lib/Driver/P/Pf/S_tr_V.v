(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_V_stmts.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition S_FMT_UNKNOWN : Z := AddrPS.a_target_run_16.      
Definition S_FMT_ALLOCS : Z := AddrPS.a_target_run_10.       

Local Ltac unf := unfold slregs, S_FNV_PRIME, S_FNV_BASIS, S_VOP_HEAD, S_JOIN, S_DSL_VNOTE, S_V_SNAP, S_V_ALLOCS, S_V_UNKNOWN, S_V_FETCH,
                         S_V_CHK, S_T_FAIL, S_T_NOTE_FAIL, S_FMT_SHORT, S_FMT_UNKNOWN, S_FMT_ALLOCS, S_VOP_TABLE, S_VH_OFF, S_VH_END in *.

 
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



Lemma tr_VHS : forall (Q : machine_state -> Prop) (SPF : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> VAT psegsS m (SPF + 480) v -> vmc_wf v -> mem_inv psegsS m ->
  rw_cells psegsS m (SPF + 224) [C8 (Z_to_bv 64 S_FMT_SHORT)] ->
  mv_n_chk v + 1 < 2^64 -> mv_n_fail v + 1 < 2^64 ->
   
  (forall (m' : word -> option byte), mv_frame_end v = mv_pc v ->
     VAT psegsS m' (SPF + 480) (fail_vmc (chk_vmc v)) -> munch [(SPF + 600, SPF + 620)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x3f0))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480)) (Z_to_bv 64 S_FMT_SHORT)
                          x12 x13 (Z_to_bv 64 (mv_pc v)) x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m' (seg_rom psegsS))) ->
   
  (mv_frame_end v <> mv_pc v ->
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 (Z_to_bv 64 (mv_frame_end v)) x12 x13 (Z_to_bv 64 (mv_pc v)) x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_V_FETCH) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_VOP_HEAD) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI FS B1 B2 K1 K2. unfold S_TR_FRAME in SPB. unf.
  pose proof (munch_refl [(SPF + 600, SPF + 620)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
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

 
Lemma tr_J_stubS : forall (Q : machine_state -> Prop) (a : Z) (R : bvmap 5 word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  In a [(addr! (AddrPS.f_target_run + 0x3f0)); (addr! (AddrPS.f_target_run + 0x5b8))] ->
  evt psegsS Q (MS R F (Z_to_bv 64 S_JOIN) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS R F (Z_to_bv 64 a) fc None m (seg_rom psegsS)).
Proof.
  intros Q a R F fc m HIN K. unf.
  destruct HIN as [<-|[<-|[]]]; (zstep; exact K).
Qed.

 
Lemma tr_F_stubS : forall (Q : machine_state -> Prop) (R : bvmap 5 word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  evt psegsS Q (MS R F (Z_to_bv 64 S_T_FAIL) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS R F (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x6a4))) fc None m (seg_rom psegsS)).
Proof.
  intros Q R F fc m K. unf. zstep. exact K.
Qed.

 
Lemma tr_TfailS : forall (Q : machine_state -> Prop) (SPF : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> VAT psegsS m (SPF + 480) v -> vmc_wf v -> mem_inv psegsS m -> mv_n_fail v + 1 < 2^64 ->
  (forall (m' : word -> option byte),
     VAT psegsS m' (SPF + 480) (fail_vmc v) -> munch [(SPF + 608, SPF + 620)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (mv_n_fail v + 1)) x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_JOIN) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_T_FAIL) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI B K. unfold S_TR_FRAME in SPB. unf.
  pose proof (munch_refl [(SPF + 608, SPF + 620)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  pose proof (wf_n_fail v WF) as R4. unfold zu64 in R4.
  vat_open V.
  zstep. zstep. zstep. zstep.
  eapply K; [unfold fail_vmc; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.



Lemma z7_cases : forall z, 1 <= z <= 7 -> z = 1 \/ z = 2 \/ z = 3 \/ z = 4 \/ z = 5 \/ z = 6 \/ z = 7.
Proof. intros z Hz. lia. Qed.

Lemma tr_VDS : forall (Q : machine_state -> Prop) (SPF : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> VAT psegsS m (SPF + 480) v -> vmc_wf v -> mem_inv psegsS m ->
  u8ro psegsS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SPF ->
  mv_pc v < mv_frame_end v -> mv_frame_end v <= mv_prog_len v -> mv_n_chk v + 1 < 2^64 ->
  let sub := zbyte_at payload (mv_pc v) in
  let v1 := set_pc v (mv_pc v + 1) in
   
  (forall (m' : word -> option byte), sub = 8 ->
     VAT psegsS m' (SPF + 480) v1 -> munch [(SPF + 496, SPF + 504); (SPF + 600, SPF + 608)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 8) (Z_to_bv 64 (mv_pc v + 1))
                          (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 8) x16 x17 x20 x25 x26 x28 x29 x30 x31) F (Z_to_bv 64 S_V_ALLOCS) fc None m' (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte), sub = 0 ->
     VAT psegsS m' (SPF + 480) v1 -> munch [(SPF + 496, SPF + 504); (SPF + 600, SPF + 608)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 0) (Z_to_bv 64 (mv_pc v + 1))
                          (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 8) x16 x17 x20 x25 x26 x28 x29 x30 x31) F (Z_to_bv 64 S_V_SNAP) fc None m' (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (y16 : word), 9 <= sub ->
     VAT psegsS m' (SPF + 480) (chk_vmc v1) -> munch [(SPF + 496, SPF + 504); (SPF + 600, SPF + 608)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 sub) (Z_to_bv 64 (mv_pc v + 1))
                          (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (sub - 1)) y16 x17 x20 x25 x26 x28 x29 x30 x31) F (Z_to_bv 64 S_V_UNKNOWN) fc None m' (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (y12 y15 y16 : word), 1 <= sub <= 7 ->
     VAT psegsS m' (SPF + 480) (chk_vmc v1) -> munch [(SPF + 496, SPF + 504); (SPF + 600, SPF + 608)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v)) y12 (Z_to_bv 64 (mv_pc v + 1))
                          (Z_to_bv 64 (mv_pc v)) y15 y16 x17 x20 x25 x26 x28 x29 x30 x31) F (Z_to_bv 64 (S_V_ENTRY sub)) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 (Z_to_bv 64 (mv_frame_end v)) x12 x13 (Z_to_bv 64 (mv_pc v)) x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_V_FETCH) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PL PLO PCFE FEPL BC. cbv zeta. intros KA KB KC KD. unfold S_TR_FRAME in SPB. unf.
  pose proof (munch_refl [(SPF + 496, SPF + 504); (SPF + 600, SPF + 608)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_n_chk v WF) as R3. pose proof (wf_prog v WF) as R5. pose proof (wf_prog_len v WF) as R6.
  unfold zu64 in R1, R2, R3, R5, R6.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  vat_open V.
   
  zstep. br_f Br. clear Br.
  zstep. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
  pose proof (zbyte_at_range payload (mv_pc v)) as BR.
  zstep. cbn beta. rewrite <- ZB.
   
  zstep. zstep.
  destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 8) as [E8|N8].
  { br_t Br. clear Br. rewrite E8. eapply (KA _ E8); [unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI]. }
  br_f Br. clear Br.
   
  zstep.
  destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 0) as [E0|N0].
  { br_f Br. clear Br. rewrite E0. eapply (KB _ E0); [unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI]. }
  br_t Br. clear Br.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.le_gt_cases (zbyte_at payload (mv_pc v)) 7) as [LE7|GT7].
  2:{ br_t Br. clear Br. replace (zbyte_at payload (mv_pc v) + -1) with (zbyte_at payload (mv_pc v) - 1) by lia.
      eapply KC; [lia| unfold chk_vmc, set_pc; vat_close; exact V| exact MU| exact WM| exact MI]. }
  br_f Br. clear Br.
   
  destruct (z7_cases (zbyte_at payload (mv_pc v)) ltac:(lia)) as [E|[E|[E|[E|[E|[E|E]]]]]].
  all: rewrite E.
  Local Ltac vd_case E KD V MU WM MI :=
    zstep; zstep; zstep; zstep; zstep; zstep; zstep;
    lazymatch type of E with _ = ?kv =>
      let e := eval vm_compute in (S_V_ENTRY kv) in change (Z_to_bv 64 e) with (Z_to_bv 64 (S_V_ENTRY kv)); rewrite E in KD;
      eapply KD; [lia| unfold chk_vmc, set_pc; vat_close; exact V| exact MU| exact WM| exact MI] end.
  - vd_case E KD V MU WM MI.
  - vd_case E KD V MU WM MI.
  - vd_case E KD V MU WM MI.
  - vd_case E KD V MU WM MI.
  - vd_case E KD V MU WM MI.
  - vd_case E KD V MU WM MI.
  - vd_case E KD V MU WM MI.
Qed.

 
Lemma tr_VUS : forall (Q : machine_state -> Prop) (SPF : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S_T_FAIL) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480)) (Z_to_bv 64 S_FMT_UNKNOWN) x12 x13 x14 x15 x16 x17
                          x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_DSL_VNOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_V_UNKNOWN) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unf.
  zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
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

 
Lemma tr_V8S : forall (Q : machine_state -> Prop) (SPF n : Z) (v : vmc) (bits : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> VAT psegsS m (SPF + 480) v -> vmc_wf v -> mem_inv psegsS m ->
  rw_cells psegsS m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 n)] -> 0 <= n < 2^31 ->
  (forall (y12 : word), bv_unsigned y12 mod 2^32 = (n - mv_alloc_base v) mod 2^32 ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x5b8))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480)) (Z_to_bv 64 S_FMT_ALLOCS)
                          y12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31) F (Z_to_bv 64 S_DSL_VNOTE) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_V_ALLOCS) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI AEF NB K. unfold S_TR_FRAME in SPB. unf.
  pose proof (wf_alloc_base v WF) as R1. unfold zu32 in R1.
   
  zstep.
  eapply evt_cut; [eapply (aef_alloc_count_spec); [exact AEF| exact NB]|]. cbv beta. intros ms1 ->.
  rewrite (ret_pc_even (addr! (AddrPS.f_target_run + 0x5a0))) by (cbn; lia).
  vat_open V.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K. apply subw_mod32.
Qed.
