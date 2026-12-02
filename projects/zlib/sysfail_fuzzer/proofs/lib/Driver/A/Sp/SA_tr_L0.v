(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_frame_hdr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_frame_hdrF SA_tr_J.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
#[local] Abbreviation hdr_rawP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.hdr_raw.
#[local] Abbreviation hdr_post_vmcP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.hdr_post_vmc.

 
Definition l0_vmcSA (v : vmc) (payload : list byte) : vmc :=
  let v1 := hdr_post_vmcP v payload in
  VMC (mv_prog v1) (mv_prog_len v1) (mv_pc v1) (mv_op_off v1) (mv_frame_end v1) (mv_cfg v1) (mv_cfg_len v1) (mv_repeats v1) (mv_terse v1) (mv_step_max v1)
      (mv_budget v1 + 1) (mv_steps v1) (mv_n_ok v1) (mv_n_liberr v1) (mv_n_skip v1) (mv_saw_liberr v1) (mv_last_rc v1) (mv_n_chk v1) (mv_n_fail v1)
      (mv_failed v1) (mv_alloc_base v1) (mv_out_bytes v1) (mv_out_written v1) (mv_digest v1) (mv_rng v1) (mv_arena v1) (mv_live v1)
      (mv_h v1) (mv_bits v1) 0 (mv_scratch v1).

Section TrL0.
Context {rc : runConstT}.

Lemma SA_tr_L0 : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB lo : Z) (v : vmc)
    (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
  VAT psegsAS m V v -> u8ro psegsAS m (mv_prog v) payload -> mem_inv psegsAS m -> fetch_pre V v payload ->
  stk psegsAS m lo S1 -> lo + 16 <= S1 -> ATOP <= lo ->
  (S1 <= V \/ V + VSIZE <= S1 - 16) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
  shbase_ok psegsAS m -> shz0 psegsAS m V VSIZE -> shz0 psegsAS m (mv_prog v) (mv_prog_len v) ->
  amem_rng V VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrAS.img_hi <= V ->
  rng RNG lo (S1 - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
  rng RNG V VSIZE -> rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
  rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
  mv_budget v < mv_step_max v ->
  (forall (m' : word -> option byte) (y5 y6 y12 y13 y14 y15 y16 y17 : word),
     VAT psegsAS m' V (l0_vmcSA v payload) -> stk psegsAS m' lo S1 ->
     munch [(V + 16, V + 40); (S1 - 16, S1); (V + 72, V + 80); (V + 580, V + 584)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q
       (MS (lregs0S GP SPE S1 V FB (Z_to_bv 64 (addr! (AddrAS.f_target_run + 0x6f0))) y5 y6 x7 (Z_to_bv 64 (hdr_rawP (mv_prog_len v) payload (mv_pc v))) (Z_to_bv 64 255)
                    y12 y13 y14 y15 y16 y17 x19 x20 x21 x28 x29 x30 x31)
           F (Z_to_bv 64 (if hdr_rawP (mv_prog_len v) payload (mv_pc v) =? 255 then SA_VOP_HEAD else SA_DISPATCH)) fc None m'
           (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                            F (Z_to_bv 64 SA_LOOP_HEAD) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros V0 PB MI PRE ST LO LOA VPOS SEPP PLP SHB0 SZV SZP RV RP VIM FSTK FIMG FV FVS FP FPS BLT K.
  unfold lregs0S in *.
  pose proof PRE as (WF & AL8 & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in VB, FV.
  pose proof (wf_step_max v WF) as R1. pose proof (wf_budget v WF) as R2. pose proof (wf_pc v WF) as R3.
  pose proof (wf_prog_len v WF) as R4. unfold zu64 in R1, R2, R3, R4.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia))
    as (HB1 & HB2 & HB3).
  pose proof (munch_refl [(V + 16, V + 40); (S1 - 16, S1); (V + 72, V + 80); (V + 580, V + 584)] m) as MU.
  pose proof (wmono_refl psegsAS m) as WM.
  unfold SA_LOOP_HEAD. vat_open V0.
   
  zstep. zstep. zstep.
  brF_f Br. clear Br.
   
  zstep. zstep.
  lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsAS mx V v) by (vat_close; exact V0) end.
  clear V0.
  call (A_frame_hdrF_spec RNG S1 V v payload lo).
  all: try (first [eassumption | (unfold VSIZE in *; lia)]).
  match goal with H : VAT psegsAS _ V (hdr_post_vmcP v payload) |- _ => rename H into V2 end.
  match goal with H : stk psegsAS _ lo S1 |- _ => rename H into ST2 end.
  vat_open V2. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.hdr_post_vmc in V2. vmcbn_in V2.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec (hdr_rawP (mv_prog_len v) payload (mv_pc v)) 255) as [E255|N255].
  - brF_f Br. clear Br.
    replace (if hdr_rawP (mv_prog_len v) payload (mv_pc v) =? 255 then SA_VOP_HEAD else SA_DISPATCH) with SA_VOP_HEAD in K
      by (rewrite E255; reflexivity).
    eapply K; [unfold l0_vmcSA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.hdr_post_vmc; vat_close; exact V2
              | exact ST2| eassumption| eassumption| eassumption].
  - brF_t Br. clear Br.
    replace (if hdr_rawP (mv_prog_len v) payload (mv_pc v) =? 255 then SA_VOP_HEAD else SA_DISPATCH) with SA_DISPATCH in K
      by (rewrite (proj2 (Z.eqb_neq _ _) N255); reflexivity).
    eapply K; [unfold l0_vmcSA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.hdr_post_vmc; vat_close; exact V2
              | exact ST2| eassumption| eassumption| eassumption].
Qed.
End TrL0.
