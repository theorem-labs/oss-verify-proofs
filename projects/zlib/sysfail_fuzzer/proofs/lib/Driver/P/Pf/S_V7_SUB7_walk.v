(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_tr_V.             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_V4_SUB14_walk.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Definition S_FMT_ALLOC_SHORT : Z := AddrPS.a_target_run_19.    
Definition S_FMT_ALLOC : Z := AddrPS.a_target_run_28.          

Local Ltac unf := unfold slregs, S_FNV_PRIME, S_FNV_BASIS, S_JOIN, S_DSL_VNOTE, S_V_ALLOC, S_T_FAIL, S_VH_OFF, S_VH_END,
                         S_FMT_ALLOC_SHORT, S_FMT_ALLOC, S_STR_PASS, S_STR_FAIL in *.

 
Lemma land_ones32 : forall x, Z.land x 4294967295 = x mod 2^32.
Proof. intros x. change 4294967295 with (Z.ones 32). apply Z.land_ones. lia. Qed.
Lemma subw_land32 : forall n ab, Z.land (Z.land (bv_swrap 32 (n - bv_unsigned (sx32 (Z_to_bv 64 ab)))) 18446744073709551615) 4294967295 = (n - ab) mod 2^32.
Proof.
  intros n ab. rewrite land_ones32, land_ones64. rewrite <- (unsigned_lit_wrap (bv_swrap 32 _)). apply subw_mod32.
Qed.

 
Lemma tr_ret_allocS : forall (Q : machine_state -> Prop) (SPF want got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 : word),
  0 <= want < 2^64 -> 0 <= got < 2^64 ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 got) x25 (Z_to_bv 64 want) x28 x29 x30 x31)
                  F (Z_to_bv 64 (if want =? got then S_JOIN else S_T_FAIL)) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 got) x25 (Z_to_bv 64 want) x28 x29 x30 x31)
                   F (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xa94))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RW RG K. unf.
  zstep. destruct (Z.eqb_spec want got) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.



Lemma tr_S7 : forall (Q : machine_state -> Prop) (SPF n : Z) (v : vmc) (payload : list byte) (bits : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> VAT psegsS m (SPF + 480) v -> vmc_wf v -> mem_inv psegsS m ->
  u8ro psegsS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SPF ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  rw_cells psegsS m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 n)] -> 0 <= n < 2^31 ->
  let got := (n - mv_alloc_base v) mod 2^32 in
  let want := u32_at payload (mv_pc v) in
   
  (mv_frame_end v - mv_pc v < 4 ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x6a4))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480))
                          (Z_to_bv 64 S_FMT_ALLOC_SHORT) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 3) x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                     F (Z_to_bv 64 S_DSL_VNOTE) fc None m (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (y15 y16 : word), 4 <= mv_frame_end v - mv_pc v ->
     VAT psegsS m' (SPF + 480) (set_pc v (mv_pc v + 4)) -> munch [(SPF + 496, SPF + 504)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xa94))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480))
                          (Z_to_bv 64 S_FMT_ALLOC) (Z_to_bv 64 want) (Z_to_bv 64 got) (Z_to_bv 64 (pf_strS (want =? got))) y15 y16 x17
                          (Z_to_bv 64 got) x25 (Z_to_bv 64 want) x28 x29 x30 x31) F (Z_to_bv 64 S_DSL_VNOTE) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_V_ALLOC) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PL PLO PCFE FEPL AEF NB. cbv zeta. intros K1 K2. unfold S_TR_FRAME in SPB. unf.
  pose proof (munch_refl [(SPF + 496, SPF + 504)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_alloc_base v WF) as R3. pose proof (wf_prog v WF) as R5.
  unfold zu64, zu32 in R1, R2, R3, R5.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
   
  zstep.
  eapply evt_cut; [eapply (aef_alloc_count_spec); [exact AEF| exact NB]|]. cbv beta. intros ms1 ->.
  rewrite (ret_pc_even (addr! (AddrPS.f_target_run + 0x680))) by (cbn; lia).
  vat_open V.
   
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 4) as [LT|GE].
  { br_f Br. clear Br.   zstep. zstep. zstep. zstep. apply (K1 LT). }
  br_t Br. clear Br.
   
  zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
  pose proof (zbyte_at_range payload (mv_pc v)) as BR0.
  zstep. zstep. br_t Br. clear Br.
   
  zstep. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
  pose proof (zbyte_at_range payload (mv_pc v + 1)) as BR1.
  zstep. zstep. zstep. br_f Br. clear Br.
   
  zstep. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v + 2) b2 (wa (mv_prog v + (mv_pc v + 2))) PB NB2 ltac:(lia) eq_refl) as RD2.
  pose proof (zbyte_at_range payload (mv_pc v + 2)) as BR2.
  zstep. zstep. br_f Br. clear Br.
   
  zstep. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 3) ltac:(lia) ltac:(lia)) as (b3 & NB3 & ZB3).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v + 3) b3 (wa (mv_prog v + (mv_pc v + 3))) PB NB3 ltac:(lia) eq_refl) as RD3.
  pose proof (zbyte_at_range payload (mv_pc v + 3)) as BR3.
  zstep. zstep.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite !lor_shl8 by lia. rewrite lor_shl16 by lia. rewrite subw_land32.
  cbn beta. rewrite <- ZB0, <- ZB1, <- ZB2, <- ZB3.
  change (zbyte_at payload (mv_pc v) + 256 * zbyte_at payload (mv_pc v + 1) + 65536 * (zbyte_at payload (mv_pc v + 2) + 256 * zbyte_at payload (mv_pc v + 3)))
    with (u32_at payload (mv_pc v)).
  pose proof (u32_at_range payload (mv_pc v)) as WR. pose proof (Z.mod_pos_bound (n - mv_alloc_base v) (2^32) ltac:(lia)) as GR.
  replace (mv_pc v + 3 + 1) with (mv_pc v + 4) in V |- * by lia.
  zstep.
  revert K2.
  destruct (Z.eqb_spec (u32_at payload (mv_pc v)) ((n - mv_alloc_base v) mod 2^32)) as [E|NE]; intros K2.
  -  
    br_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K2; [exact GE| unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI].
  -  
    br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K2; [exact GE| unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.
