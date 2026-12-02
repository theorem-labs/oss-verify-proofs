From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mainStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pKb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pExit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Section JRT.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.

  Ltac jconj := repeat (match goal with |- _ /\ _ => split end).
  Ltac ja := jauto en inp w V m mo J.

  Lemma j_cell : forall a n v, rbytes_ok a (Z_to_le_bytes n v) = true -> length (Z_to_le_bytes n v) = n ->
    0 <= a -> a + Z.of_nat n <= 2 ^ 64 -> MemRel.cell asegs m a n v.
  Proof using J.
    intros a n v HB HL H0 H1. unfold MemRel.cell.
    pose proof (j_rbytes en inp w V m mo J a (Z_to_le_bytes n v) HB H0 ltac:(rewrite HL; lia)) as B.
    pose proof (bytes_at_rdn asegs m a _ 0 n B ltac:(lia)) as R.
    change (Z.of_nat 0) with 0 in R. rewrite Z.add_0_r in R. cbn [skipn] in R.
    assert (E : firstn n (Z_to_le_bytes n v) = Z_to_le_bytes n v) by (rewrite <- HL at 1; apply firstn_all).
    rewrite E in R. exact R.
  Qed.
  Ltac jcl := apply j_cell; [vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; intro; discriminate
                            | vm_compute; intro; discriminate].

  Lemma j_rt_cells : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m.
  Proof using J.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA, shbase_ok, uar_on,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_asan_mem, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_layoutA.
    jconj; first [ja | jcl].
  Qed.

  (**    's zero extension from the image in one cover check and one image-bytes check (the fact scan per byte is skipped) *)
  Lemma j_aef_ext : rw_cells psegs m PAEF_EXT [CB 4096 (repeat (Z_to_bv 8 0) 4096)].
  Proof using J.
    apply (j_img_cells en inp w V m mo J).
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - split; [apply repeat_length | exact I].
    - vm_compute. reflexivity.
    - vm_compute. intro. discriminate.
    - vm_compute. intro. discriminate.
  Qed.

  Lemma j_amp_aefI : A_mainStmt.aef_cellsIA m.
  Proof using J. unfold A_mainStmt.aef_cellsIA. jconj; [ja | ja | exact j_aef_ext]. Qed.

  Lemma j_amp_egot : rw_cells psegs m AddrAU.a_main_1 [C8 (Z_to_bv 64 AddrAU.d_stderr)]
                     /\ rw_cells psegs m AddrAU.d_stderr [C8 (Z_to_bv 64 RSTDERR)].
  Proof using J. split; ja. Qed.

  Lemma j_amp_ssp : exists canary, rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp
                                     [C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard)]
                                   /\ rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard [C8 canary].
  Proof using J.
    exists (Z_to_bv 64 (V 45%nat)). split; [ja|]. exact (j_guard en inp w V m mo J).
  Qed.
End JRT.
