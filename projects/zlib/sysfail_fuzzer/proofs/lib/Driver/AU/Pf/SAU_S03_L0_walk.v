(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_frame_hdr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_frame_hdr_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import A_frame_hdrF_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
#[local] Abbreviation hdr_rawP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_raw_r2.
#[local] Abbreviation hdr_post_vmcP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_post_vmc_r2.

 
Definition l0_vmcSAU (v : vmc) (payload : list byte) : vmc :=
  let v1 := hdr_post_vmcP v payload in
  VMC (mv_prog v1) (mv_prog_len v1) (mv_pc v1) (mv_op_off v1) (mv_frame_end v1) (mv_cfg v1) (mv_cfg_len v1) (mv_repeats v1) (mv_terse v1) (mv_step_max v1)
      (mv_budget v1 + 1) (mv_steps v1) (mv_n_ok v1) (mv_n_liberr v1) (mv_n_skip v1) (mv_saw_liberr v1) (mv_last_rc v1) (mv_n_chk v1) (mv_n_fail v1)
      (mv_failed v1) (mv_alloc_base v1) (mv_out_bytes v1) (mv_out_written v1) (mv_digest v1) (mv_rng v1) (mv_arena v1) (mv_live v1)
      (mv_h v1) (mv_bits v1) 0 (mv_scratch v1).

Section TrL0.
Context {rc : runConstT}.

Lemma SAU_tr_L0 : A_frame_hdrF_spec_r2_stmt -> forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB lo : Z) (v : vmc)
    (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
  VAT psegsAUS m V v -> u8ro psegsAUS m (mv_prog v) payload -> mem_inv psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.fetch_pre_r2 V v payload ->
  stk psegsAUS m lo S1 -> lo + 80 <= S1 -> ATOP <= lo ->
  (S1 <= V \/ V + VSIZE <= S1 - 80) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
  shbase_ok psegsAUS m -> shz0 psegsAUS m V VSIZE -> shz0 psegsAUS m (mv_prog v) (mv_prog_len v) ->
  amem_rng V VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrAUS.img_hi <= V ->
  rng RNG lo (S1 - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  rng RNG V VSIZE -> rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
  rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
  mv_budget v < mv_step_max v ->
  (forall (m' : word -> option byte) (y12 y13 y14 y15 y16 y17 : word),
     VAT psegsAUS m' V (l0_vmcSAU v payload) -> stk psegsAUS m' lo S1 ->
     munch [(V + 16, V + 40); (S1 - 80, S1); (V + 72, V + 80); (V + 580, V + 584)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ExecF.evtF psegsAUS RNG Q
       (MS (lregs0SAU S1 GP SPE V FB (Z_to_bv 64 (addr! (AddrAUS.f_target_run + 0x4a0))) x5 x6 x7 (Z_to_bv 64 (hdr_rawP (mv_prog_len v) payload (mv_pc v))) (Z_to_bv 64 255)
                    y12 y13 y14 y15 y16 y17 x20 x22 x24 x28 x29 x30 x31)
           F (Z_to_bv 64 (if hdr_rawP (mv_prog_len v) payload (mv_pc v) =? 255 then SAU_VOP_HEAD else SAU_DISPATCH)) fc None m'
           (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU S1 GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
                            F (Z_to_bv 64 SAU_LOOP_HEAD) fc None m (seg_rom psegsAUS)).
Proof.
  intros FH. intros until x31. intros V0 PB MI PRE ST LO LOA VPOS SEPP PLP SHB0 SZV SZP RV RP VIM FSTK FIMG FV FVS FP FPS BLT K.
  unfold lregs0SAU in *.
  pose proof PRE as (WF & AL8 & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in VB, FV.
  pose proof (wf_step_max v WF) as R1. pose proof (wf_budget v WF) as R2. pose proof (wf_pc v WF) as R3.
  pose proof (wf_prog_len v WF) as R4. unfold zu64 in R1, R2, R3, R4.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia))
    as (HB1 & HB2 & HB3).
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.hdr_raw with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_raw_r2 in HB1, HB2, HB3.
  pose proof (munch_refl [(V + 16, V + 40); (S1 - 80, S1); (V + 72, V + 80); (V + 580, V + 584)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  unfold SAU_LOOP_HEAD. vat_open V0.
   
  zstep. zstep. zstep.
  brF_f Br. clear Br.
   
  zstep. zstep.
  lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsAUS mx V v) by (vat_close; exact V0) end.
  clear V0.
  call (FH RNG S1 V v payload lo).
  all: try (first [eassumption | (unfold VSIZE in *; lia)]).
  match goal with H : VAT psegsAUS _ V (hdr_post_vmcP v payload) |- _ => rename H into V2 end.
  match goal with H : stk psegsAUS _ lo S1 |- _ => rename H into ST2 end.
  vat_open V2. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_post_vmc_r2 in V2. vmcbn_in V2.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec (hdr_rawP (mv_prog_len v) payload (mv_pc v)) 255) as [E255|N255].
  - brF_f Br. clear Br.
    replace (if hdr_rawP (mv_prog_len v) payload (mv_pc v) =? 255 then SAU_VOP_HEAD else SAU_DISPATCH) with SAU_VOP_HEAD in K
      by (rewrite E255; reflexivity).
    eapply K; [unfold l0_vmcSAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_post_vmc_r2; vat_close; exact V2
              | exact ST2| eassumption| eassumption| eassumption].
  - brF_t Br. clear Br.
    replace (if hdr_rawP (mv_prog_len v) payload (mv_pc v) =? 255 then SAU_VOP_HEAD else SAU_DISPATCH) with SAU_DISPATCH in K
      by (rewrite (proj2 (Z.eqb_neq _ _) N255); reflexivity).
    eapply K; [unfold l0_vmcSAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_post_vmc_r2; vat_close; exact V2
              | exact ST2| eassumption| eassumption| eassumption].
Qed.
End TrL0.
