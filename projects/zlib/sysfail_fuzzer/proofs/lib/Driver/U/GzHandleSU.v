(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.         
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.           

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg.             
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Definition gz_ptrU (p : Z) : Prop := 0 < p /\ p mod 8 = 0.
 
Definition gz_rbufU (g : gzst) : Prop := gz_size g = 0 -> gz_again g = 0.

Section HandleSU.
   
  Definition gz_rhinvU (m : mem) (L : N -> option block) (p : Z) (g : gzst) : Prop :=
    gz_ptrU p /\ GzReadM.gz_rhinv g /\ GzBoundS.gz_lowU g /\ gz_rbufU g.
  Definition gz_whinvU (m : mem) (L : N -> option block) (p : Z) (g : gzst) : Prop :=
    gz_ptrU p /\ GzCallP.gz_whinv DUSImg.psegsUS m L p g /\ GzBoundS.gz_lowU g.

   
  Definition gz_handle_invU
      (gz_defrep : mem -> (N -> option block) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                   -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop)
      (gz_infrep : mem -> (N -> option block) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                   -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop)
      (m : mem) (L : N -> option block) (p : Z) (g : gzst) : Prop :=
    GzStateP.gz_handle_inv DUSImg.psegsUS gz_defrep gz_infrep gz_rhinvU gz_whinvU m L p g.
End HandleSU.
