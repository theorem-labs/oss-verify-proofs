(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA StackA RTlsA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import ShadowKitA EntryKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require Segs6a FrameA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation wz z := (Z_to_bv 64 z).

Definition A_UARGOT : Z := AddrA.a___asan_stack_malloc_0_2.
 
Definition AE_MAGIC : Z := 1102416563.                                





Definition A_ENTRY_SHPAT : list Z :=
  [-15; -15; -15; -15; -8; -14; -14; -14; -8; -14; -14; -14; -8; -14; -14; -14;
   -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14;
   -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -14; -14; -14; -14; -8; -8; -8; -8; -8; -8; -13; -13; -13; -13].
Definition entry_shcells : list cell := map (fun v => C1 (Z_to_bv 8 v)) A_ENTRY_SHPAT.

 
Definition entry_savesA (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list cell :=
  [C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

 
Ltac hide_cells_but H0 :=
  repeat match goal with
  | H : rw_cells _ _ _ _ |- _ => tryif constr_eq H H0 then fail else (let T := type of H in change (id T) in H)
  end.
 
Ltac unhide_cells MU :=
  repeat match goal with
  | H : id (rw_cells _ _ _ _) |- _ =>
      unfold id in H; eapply rw_cells_munch in H;
      [| exact MU
       | intros x Hx; cbn in Hx; try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in Hx; cbn in Hx);
         cbn [outside]; split; [lia| exact I]]
  end.
