(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Bytes Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Definition inc_stepsSAU (v : vmc) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v + 1) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

Lemma inc_stepsSAU_wf : forall v, vmc_wf v -> mv_steps v + 1 < 2^64 -> vmc_wf (inc_stepsSAU v).
Proof. intros v WF B. pose proof (wf_steps v WF) as R. unfold zu64 in R. destruct WF; split; cbn; try assumption. unfold zu64. lia. Qed.

 
Definition acct_vmcSAU (op rc : Z) (v : vmc) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v)
      (if rc =? 0 then mv_n_ok v + 1 else mv_n_ok v)
      (if rc =? 1 then mv_n_liberr v + 1 else mv_n_liberr v)
      (if (rc =? 0) || (rc =? 1) then mv_n_skip v else mv_n_skip v + 1)
      (if rc =? 1 then 1 else mv_saw_liberr v)
      rc (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (DslBytes.fnv_fold (mv_digest v) [op; rc]) (mv_rng v)
      (mv_arena v) (mv_live v) (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

 
Lemma op_mod59_SAU : forall raw, 0 <= raw < 256 ->
  Z.land ((bv_swrap 32 (raw - (Z.shiftr ((Z.land raw 255 * 139) mod 18446744073709551616) 13 * 59) mod 18446744073709551616))
          mod 18446744073709551616) 255 = raw mod 59.
Proof.
  intros raw H.
  pose proof (byte_cases (fun r => Z.land ((bv_swrap 32 (r - (Z.shiftr ((Z.land r 255 * 139) mod 18446744073709551616) 13 * 59)
                                                            mod 18446744073709551616)) mod 18446744073709551616) 255 =? r mod 59)
                         ltac:(vm_compute; reflexivity) raw H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

 
Lemma fnv2_SAU : forall h op rc,
  Z_to_bv 64 (Z.lxor ((Z.lxor h op * 1099511628211) mod 18446744073709551616) rc * 1099511628211)
  = Z_to_bv 64 (DslBytes.fnv_fold h [op; rc]).
Proof.
  intros h op rc. unfold DslBytes.fnv_fold, DslBytes.fnv_step, DslBytes.m64, DslBytes.ones64, DslBytes.fnv_prime. cbn [fold_left].
  change 18446744073709551615 with (Z.ones 64).
  rewrite !Z.land_ones by lia.
  rewrite Z_to_bv_mod64.
  change (2 ^ 64) with 18446744073709551616.
  rewrite (Z.mul_comm (Z.lxor h op)).
  f_equal. lia.
Qed.

Section TrFLAU.
Context {rc : runConstT}.



Lemma tr_DCSAU : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE V FB raw : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
  AddrAUS.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= raw < 256 ->
  VAT psegsAUS m V v -> vmc_wf v -> mv_steps v + 1 < 2^64 -> mem_inv psegsAUS m -> ExecF.rng RNG V VSIZE ->
  (forall (m' : word -> option byte) (y12 : word),
     VAT psegsAUS m' V (inc_stepsSAU v) -> munch [(V + 80, V + 88)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB (Z_to_bv 64 SAU_DRET) x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 (raw mod 59))
                                      y12 (Z_to_bv 64 59) x14 x15 x16 x17 (Z_to_bv 64 (raw mod 59)) x22 x24 x28 x29 x30 x31)
                                F (Z_to_bv 64 SAU_DENTRY) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 (Z_to_bv 64 raw) x11 x12 x13 x14 x15 x16 x17 x20 x22 x24
                                   x28 x29 x30 x31)
                             F (Z_to_bv 64 SAU_DISPATCH) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros VI VB RB V0 WF SB MI RV K. unfold lregs0SAU in *. unfold VSIZE in *.
  assert (IH0 : 0 <= AddrAUS.img_hi) by (intro HX; vm_compute in HX; discriminate HX).
  pose proof (munch_refl [(V + 80, V + 88)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (wf_steps v WF) as R1. unfold zu64 in R1.
  unfold SAU_DISPATCH, SAU_DRET, SAU_DENTRY in *. vat_open V0.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (op_mod59_SAU raw RB).
  eapply K; [unfold inc_stepsSAU; vat_close; eassumption| eassumption| eassumption| eassumption].
Qed.

 
Lemma tr_ACSAU : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE V FB rcv op : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x22 x24 x28 x29 x30 x31 : word),
  AddrAUS.img_hi <= V -> V + VSIZE <= 2^64 -> AddrAUS.img_hi <= SP -> SP + SAU_TR_FRAME <= 2^64 ->
  0 <= rcv <= 2 -> 0 <= op < 59 ->
  VAT psegsAUS m V v -> vmc_wf v -> mv_n_ok v + 1 < 2^64 -> mv_n_liberr v + 1 < 2^64 -> mv_n_skip v + 1 < 2^64 ->
  mem_inv psegsAUS m -> ExecF.rng RNG V VSIZE -> ExecF.rng RNG SP 280 ->    
  V + VSIZE <= SP \/ SP + SAU_TR_FRAME <= V ->    
  rw_cells psegsAUS m (SP + 184) [C8 (Z_to_bv 64 (V + 104)); C8 (Z_to_bv 64 (V + 88))] ->
  rw_cells psegsAUS m (SP + 272) [C8 (Z_to_bv 64 SAU_FNV_PRIME)] ->
  (forall (m' : word -> option byte) (y10 y11 y12 : word),
     VAT psegsAUS m' V (acct_vmcSAU op rcv v) -> munch [(V + 88, V + 120); (V + 160, V + 168)] m m' ->
     wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 y10 y11 y12 x13 x14 x15 x16 x17 (Z_to_bv 64 op) x22 x24
                                      x28 x29 x30 x31)
                                F (Z_to_bv 64 SAU_JOIN) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 (Z_to_bv 64 rcv) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 op)
                                   x22 x24 x28 x29 x30 x31)
                             F (Z_to_bv 64 SAU_DRET) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros VI VB SI SB RB OB V0 WF B1 B2 B3 MI RV RS DJ CP CF K. unfold lregs0SAU in *. unfold VSIZE, SAU_TR_FRAME in *.
  assert (IH0 : 0 <= AddrAUS.img_hi) by (intro HX; vm_compute in HX; discriminate HX).
  pose proof (munch_refl [(V + 88, V + 120); (V + 160, V + 168)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (wf_digest v WF) as R1. pose proof (wf_n_ok v WF) as R2. pose proof (wf_n_liberr v WF) as R3.
  pose proof (wf_n_skip v WF) as R4. unfold zu64 in R1, R2, R3, R4.
  change SAU_FNV_PRIME with 1099511628211 in CF.
  assert (RC : rcv = 0 \/ rcv = 1 \/ rcv = 2) by lia.
  unfold SAU_DRET, SAU_JOIN in *. vat_open V0.
  destruct RC as [ E | [ E | E ] ]; subst rcv.
  - 

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite fnv2_SAU in V0.
    zstep. brF_f Br. clear Br. zstep. brF_f Br. clear Br.
    zstep. zstep. zstep. zstep. zstep.
    eapply K; [unfold acct_vmcSAU; cbn [Z.eqb orb]; vat_close; eassumption| eassumption| eassumption| eassumption].
  -  
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite fnv2_SAU in V0.
    zstep. brF_t Br. clear Br.
    zstep. zstep. zstep. zstep. zstep.
    eapply K; [unfold acct_vmcSAU; cbn [Z.eqb orb]; vat_close; eassumption| eassumption| eassumption| eassumption].
  -  
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite fnv2_SAU in V0.
    zstep. brF_f Br. clear Br. zstep. brF_t Br. clear Br.
    zstep. zstep. zstep. zstep.
    eapply K; [unfold acct_vmcSAU; cbn [Z.eqb orb]; vat_close; eassumption| eassumption| eassumption| eassumption].
Qed.
End TrFLAU.
