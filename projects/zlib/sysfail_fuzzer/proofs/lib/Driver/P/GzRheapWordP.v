(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg RMalloc_iface RMalloc_ifaceP GzRheapLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWordLawS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
Open Scope Z_scope.

Section GzRheapWordP.
  Context {rc : runConstT}.

  Lemma gz_rheap_wordP : GzWordLawS.GZ_RHEAP_WORD DPSImg.psegsS RMalloc_iface.RHEAP.
  Proof.
    intros st LB m k y x HR Hk Hy Hx.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof st LB m k HR Hk) as (A0 & A16 & N0 & AT & _).
     
    assert (Y0 : blk_addr k <= y - y mod 8 /\ 0 <= y mod 8 < 8) by (Z.div_mod_to_equations; lia).
    split.
    - destruct (GzRheapLawsP.rheap_tail_P st LB m k HR Hk) as (E & EE & E8 & _ & RD).
       
      assert (EW : y - y mod 8 + 8 <= E) by (Z.div_mod_to_equations; lia).
      apply RD. lia.
    - intros k' Hk' Hid Hin.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof st LB m k' HR Hk') as (B0 & B16 & M0 & BT & _).
      destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof st LB m k k' HR Hk Hk' (fun E => Hid (eq_sym E)))
        as [D | D].
      +  
        assert (W8 : y - y mod 8 + 8 <= blk_addr k') by (Z.div_mod_to_equations; lia).
        lia.
      +  
        lia.
  Qed.
End GzRheapWordP.
