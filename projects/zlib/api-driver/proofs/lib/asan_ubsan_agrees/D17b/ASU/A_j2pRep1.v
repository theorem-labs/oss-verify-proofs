From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pShd. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pKb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pSym.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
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
      ABase.al_store, jL; cbn [ABase.al_V]; rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
      ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]).

  Lemma j_arep_rt : ARep.arep_rt L m.
  Proof using J U usp.
    unfold ARep.arep_rt. jL_unfold.
    repeat (match goal with |- _ /\ _ => split end); jany.
  Qed.

  Lemma j_ainstance : ARep.ainstance L (jst L) m.
  Proof using J U usp.
    unfold ARep.ainstance, jst. cbn [a_nres a_nsec ainit]. jL_unfold.
    repeat (match goal with |- _ /\ _ => split end); jany.
  Qed.
End JR1.
