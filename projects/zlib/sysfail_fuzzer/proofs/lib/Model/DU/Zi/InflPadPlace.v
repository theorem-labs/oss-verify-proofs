(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflatePadOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadAt.
Import ListNotations.
Open Scope Z_scope.

Definition pad_place (segs : list Segment) (m : word -> option byte) (inp : Z) : Prop :=
  exists pd, InflatePadOk.pad_bytes pd /\ bytes_at segs m (inp - 4) (to_bytes pd).

 
Lemma pad_place_of_at : forall segs m inp inb out_cap,
  InflPadAt.pad_at segs m inp inb out_cap -> pad_place segs m inp.
Proof. intros segs m inp inb out_cap (pd & PB & BA & _). exists pd. split; [exact PB| exact BA]. Qed.

 
Lemma pad_place_zero : forall segs m inp,
  bytes_at segs m (inp - 4) (to_bytes [0; 0; 0; 0]) -> pad_place segs m inp.
Proof. intros segs m inp H. exists [0; 0; 0; 0]. split; [exact InflatePadOk.pad_bytes_zero| exact H]. Qed.
