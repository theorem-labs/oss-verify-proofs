(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCloseS GzCallConcP GzRepsC GzWriteS GzZrC0 GzZrC0b.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.

Local Ltac to_evtP :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.

 
Lemma gzrep_fieldsW : forall gz_defrep gz_infrep m L p g, gzrep psegsS gz_defrep gz_infrep m L p g ->
  exists pa ma ia oa : Z,
    rw_cells psegsS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))]
    /\ rw_cells psegsS m (p + 28) [C4 (Z_to_bv 64 (gz_fd g))]
    /\ rw_cells psegsS m (p + 32) [C8 (Z_to_bv 64 pa)]
    /\ rw_cells psegsS m (p + 40) [C4 (Z_to_bv 64 (gz_size g))]
    /\ rw_cells psegsS m (p + 48) [C8 (Z_to_bv 64 ia)]
    /\ rw_cells psegsS m (p + 56) [C8 (Z_to_bv 64 oa)]
    /\ rw_cells psegsS m (p + 64) [C4 (Z_to_bv 64 (gz_direct g))]
    /\ rw_cells psegsS m (p + 112) [C8 (Z_to_bv 64 (gz_skip g))]
    /\ rw_cells psegsS m (p + 120) [C4 (Z_to_bv 64 (gz_err g))]
    /\ rw_cells psegsS m (p + 128) [C8 (Z_to_bv 64 ma)]
    /\ gzrest psegsS gz_defrep gz_infrep m L p g pa ma ia oa
    /\ blk_is L (gz_self g) p 248 /\ gz_ranges g /\ gz_apart L g p
    /\ (gz_bufs g = false -> gz_in g = None /\ gz_out g = None).
Proof.
  intros gz_defrep gz_infrep m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                  & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & AP).
  exists pa, ma, ia, oa.
  unfold gz_cells in CL.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m p [c4 (gz_have g); CB 4 pad1; c8 (if gz_next_live g then oa + gz_next g else nx);
                                                   c8 (gz_pos g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + Z.of_nat (4 + (4 + (8 + (8 + 0))))) with (p + 24) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 24) [c4 (gz_mode g); c4 (gz_fd g); c8 pa; c4 (gz_size g)] _)) in CL.
  destruct CL as [C24 CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 24 + Z.of_nat (4 + (4 + (8 + (4 + 0))))) with (p + 44) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 44) [c4 (gz_want g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 44 + Z.of_nat (4 + 0)) with (p + 48) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 48) [c8 ia; c8 oa] _)) in CL.
  destruct CL as [C48 CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 48 + Z.of_nat (8 + (8 + 0))) with (p + 64) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 64) [c4 (gz_direct g)] _)) in CL.
  destruct CL as [CDR CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 64 + Z.of_nat (4 + 0)) with (p + 68) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 68)
           [c4 (pick (gz_rd g) (gz_junk g) jk); c4 (pick (gz_rd g) (gz_how g) hw); c4 (gz_again g);
            c8 (pick (gz_rd g) (gz_start g) st); c4 (pick (gz_rd g) (gz_eof g) ef); c4 (gz_past g);
            c4 (gz_level g); c4 (gz_strategy g);
            c4 (pick (negb (gz_rd g)) (gz_reset g) rs); c4 (pick (negb (gz_rd g)) (gz_finish g) fn)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 68 + Z.of_nat (4 + (4 + (4 + (8 + (4 + (4 + (4 + (4 + (4 + (4 + 0))))))))))) with (p + 112) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 112) [c8 (gz_skip g)] _)) in CL.
  destruct CL as [CSK CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 112 + Z.of_nat (8 + 0)) with (p + 120) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 120) [c4 (gz_err g)] _)) in CL.
  destruct CL as [C120 CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 120 + Z.of_nat (4 + 0)) with (p + 124) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 124) [CB 4 pad2] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 124 + Z.of_nat (4 + 0)) with (p + 128) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 128) [c8 ma] _)) in CL.
  destruct CL as [C128 _].
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 24) [c4 (gz_mode g)] [c4 (gz_fd g); c8 pa; c4 (gz_size g)])) in C24.
  destruct C24 as [CMD C24]. cbn [cells_size csize c4 c8] in C24.
  replace (p + 24 + Z.of_nat (4 + 0)) with (p + 28) in C24 by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 28) [c4 (gz_fd g)] [c8 pa; c4 (gz_size g)])) in C24.
  destruct C24 as [CFD C24]. cbn [cells_size csize c4 c8] in C24.
  replace (p + 28 + Z.of_nat (4 + 0)) with (p + 32) in C24 by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 32) [c8 pa] [c4 (gz_size g)])) in C24.
  destruct C24 as [CPA C24]. cbn [cells_size csize c4 c8] in C24.
  replace (p + 32 + Z.of_nat (8 + 0)) with (p + 40) in C24 by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 48) [c8 ia] [c8 oa])) in C48.
  destruct C48 as [CIA C48]. cbn [cells_size csize c4 c8] in C48.
  replace (p + 48 + Z.of_nat (8 + 0)) with (p + 56) in C48 by lia.
  exact (conj CMD (conj CFD (conj CPA (conj C24 (conj CIA (conj C48 (conj CDR (conj CSK (conj C120 (conj C128
           (conj RS (conj BS (conj RG (conj AP BF)))))))))))))).
Qed.
