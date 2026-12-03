(* r2 edition (the rename map only) of tree T's D17b/DUA/Sp/A_j2pRep1.v md5               *)
(*            (J2-P,           ): the heap representation at main's entry, part 1: ARep.arep_rt and ARep.ainstance at
   the layout jL and the allocator's initial state (AsanCtrl.ainit space_beg ptr_array: nothing allocated, the
   caches not set up). Literal cells by kbyte, the start-up's mmap-relative cells by find_mcell. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg ABase ARep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pStk A_j2pShd A_j2pImg A_j2pKb A_j2pSym.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

(** the initial allocator state at the layout *)
Definition jst (L : ABase.alayout) : astate := ainit (ABase.al_space_beg L) (ABase.al_ptr_array L).

Section JR1.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Variable U : list (list Z).
  Let usp := bv_unsigned (en_sp en).
  Let L := jL usp V U.

  (* never hand a symbolic address to the literal readers: vm_compute would unfold the whole fact list around V *)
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
