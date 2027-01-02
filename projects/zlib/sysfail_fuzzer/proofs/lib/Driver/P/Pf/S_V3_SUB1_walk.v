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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64.       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_V4_SUB14_walk.  
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Definition S_FMT_DIGEST_SHORT : Z := AddrPS.a_target_run_12.    
Definition S_FMT_DIGEST : Z := AddrPS.a_target_run_25.          

Local Ltac unf := unfold slregs, S_FNV_PRIME, S_FNV_BASIS, S_VH_OFF, S_VH_END, S_JOIN, S_DSL_VNOTE, S_DSL_U64, S_V_DIGEST,
                         S_T_FAIL, S_FMT_DIGEST_SHORT, S_FMT_DIGEST, S_STR_PASS, S_STR_FAIL in *.

 
Lemma tr_S1 : forall (Q : machine_state -> Prop) (SPF lo : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x12 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= lo -> lo + 32 <= SPF -> SPF + S_TR_FRAME <= 2^64 -> VAT psegsS m (SPF + 480) v -> vmc_wf v -> mem_inv psegsS m ->
  u8ro psegsS m (mv_prog v) payload -> opnd_pre (SPF + 480) v payload -> mv_prog v + mv_prog_len v <= lo -> stk psegsS m lo SPF ->
   
  (mv_frame_end v - mv_pc v < 8 ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x6a4))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480))
                          (Z_to_bv 64 S_FMT_DIGEST_SHORT) x12 (Z_to_bv 64 (mv_pc v)) x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte), 8 <= mv_frame_end v - mv_pc v ->
     let want := fst (u64_fun (mv_frame_end v) payload (mv_pc v)) in
     VAT psegsS m' (SPF + 480) (set_pc v (snd (u64_fun (mv_frame_end v) payload (mv_pc v)))) -> u8ro psegsS m' (mv_prog v) payload ->
     munch [(SPF + 480 + 16, SPF + 480 + 24); (SPF - 32, SPF)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo SPF ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xa94))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480))
                          (Z_to_bv 64 S_FMT_DIGEST) (Z_to_bv 64 want) (Z_to_bv 64 (mv_digest v)) (Z_to_bv 64 (pf_strS (want =? mv_digest v)))
                          x15 x16 x17 (Z_to_bv 64 (mv_digest v)) x25 (Z_to_bv 64 want) x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 (Z_to_bv 64 (mv_frame_end v)) x12 (Z_to_bv 64 (mv_pc v)) x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_V_DIGEST) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros LO0 LO SPB V WF MI PB PRE PLO ST K1 K2. cbv zeta in K2. unfold S_TR_FRAME in SPB.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_digest v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof PRE as (_ & _ & _ & PL & LE & FE & _).
  pose proof (u64_bounds (mv_frame_end v) payload (mv_pc v) ltac:(lia)) as [WR WP].
  set (want := fst (u64_fun (mv_frame_end v) payload (mv_pc v))) in *.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 8) as [LT|GE].
  { clear K2. unf.
     
    zstep. zstep. zstep. br_f Br. clear Br.
     
    zstep. zstep. zstep. zstep. zstep. apply (K1 LT). }
  clear K1.
  destruct (Z.eqb_spec want (mv_digest v)) as [E|NE].
  - assert (OK : (want =? mv_digest v) = true) by (apply Z.eqb_eq; exact E). rewrite ?OK in K2. cbn [pf_strS] in K2. unf.
    zstep. zstep. zstep. br_t Br. clear Br.
     
    vat_open V. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsS mx (SPF + 480) v) by (vat_close; exact V) end. clear V.
    eapply evt_cut; [eapply (P_dsl_u64_spec SPF (SPF + 480) v payload lo); [exact V1| exact PB| exact MI| exact PRE| exact ST| lia| lia| lia]|].
    cbv beta. intros ms1 (y1 & y11 & y12 & y13 & y14 & m' & -> & MU & WM & MI' & V' & PB' & ST').
    rewrite (ret_pc_even (addr! (AddrPS.f_target_run + 0x748))) by (cbn; lia). fold want.
     
    zstep. zstep. br_t Br. clear Br.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply (K2 m'); [exact GE| exact V'| exact PB'| exact MU| exact WM| exact MI'| exact ST'].
  - assert (OK : (want =? mv_digest v) = false) by (apply Z.eqb_neq; exact NE). rewrite ?OK in K2. cbn [pf_strS] in K2. unf.
    zstep. zstep. zstep. br_t Br. clear Br.
    vat_open V. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsS mx (SPF + 480) v) by (vat_close; exact V) end. clear V.
    eapply evt_cut; [eapply (P_dsl_u64_spec SPF (SPF + 480) v payload lo); [exact V1| exact PB| exact MI| exact PRE| exact ST| lia| lia| lia]|].
    cbv beta. intros ms1 (y1 & y11 & y12 & y13 & y14 & m' & -> & MU & WM & MI' & V' & PB' & ST').
    rewrite (ret_pc_even (addr! (AddrPS.f_target_run + 0x748))) by (cbn; lia). fold want.
     
    zstep. zstep. br_f Br. clear Br.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply (K2 m'); [exact GE| exact V'| exact PB'| exact MU| exact WM| exact MI'| exact ST'].
Qed.
