(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainExport. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Cells Step Frame Arr InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ARep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pBase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pStk. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pShd. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pKb. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pSym.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

 
Definition jst (L : ABase.alayout) : astate := ainit (ABase.al_space_beg L) (ABase.al_ptr_array L).

Section JR1.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Variable U : list (list Z).
  Let usp := bv_unsigned (en_sp en).
  Let L := jL usp V U.

   
  Ltac jsymcs :=
    lazymatch goal with
    | |- rw_cells _ _ _ [_] => jsym1 en inp w V m mo J
    | |- rw_cells _ _ ?A (?c :: _) => apply rw_cells_cons2; [ jsym1 en inp w V m mo J | jsymcs ]
    end.
  Ltac jany :=
    lazymatch goal with
    | |- rw_cells _ _ ?A ?cs =>
        lazymatch constr:((A, cs)) with
        | context [V _] => jsymcs
        | _ => jauto en inp w V m mo J
        end
    | |- _ => jauto en inp w V m mo J
    end.
  Ltac jL_unfold :=
    unfold L, ABase.al_ctx, ABase.al_t, ABase.al_space_beg, ABase.al_ptr_array, ABase.al_fake, ABase.al_nodes,
      ABase.al_store, jL; cbn [ABase.al_V]; unfold jV; cbn [Nat.eqb].

  Lemma j_arep_rt : ARep.arep_rt L m.
  Proof.
    unfold ARep.arep_rt. jL_unfold.
    repeat (match goal with |- _ /\ _ => split end); jany.
  Qed.

  Lemma j_ainstance : ARep.ainstance L (jst L) m.
  Proof.
    unfold ARep.ainstance, jst. cbn [a_nres a_nsec ainit]. jL_unfold.
    repeat (match goal with |- _ /\ _ => split end); jany.
  Qed.
End JR1.
