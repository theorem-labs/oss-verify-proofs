(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainExport. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Cells Step Frame Arr InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StderrW0A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pBase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pStk. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Definition le_val (bs : list byte) : Z := fold_right (fun b acc => bv_unsigned b + 256 * acc) 0 bs.

Lemma img_bytes_length : forall A n, length (img_bytes A n) = n.
Proof. intros A n. unfold img_bytes. rewrite length_map, length_seq. reflexivity. Qed.

Section JI2.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.

  Ltac jlen := cbn [cells_size csize cells_bytes cbytes]; rewrite ?app_nil_r, ?img_bytes_length.
  Ltac jimg := apply (j_img_cells en inp w V m mo J);
                 [ jlen; vm_compute; reflexivity | vm_compute; reflexivity
                 | cbn [cells_wf cell_wf]; repeat (match goal with |- _ /\ _ => split end);
                   first [exact I | apply img_bytes_length]
                 | jlen; vm_compute; reflexivity | vm_compute; intro; discriminate | jlen; vm_compute; intro; discriminate ].

  Lemma j_amp_errno : exists errv, rw_cells psegsAUS m RERRNO_A [C4 errv].
  Proof.
    let z := eval vm_compute in (le_val (img_bytes RERRNO_A 4)) in exists (Z_to_bv 64 z). jimg.
  Qed.

  Lemma j_amp_aef : (exists bs, length bs = 24%nat /\ rw_cells psegsAUS m PAEF_BLOCK [CB 24 bs])
                    /\ (exists ext, length ext = 4096%nat /\ rw_cells psegsAUS m PAEF_EXT [CB 4096 ext]).
  Proof.
    split.
    - exists (img_bytes PAEF_BLOCK 24). split; [apply img_bytes_length|]. jimg.
    - exists (img_bytes PAEF_EXT 4096). split; [apply img_bytes_length|]. jimg.
  Qed.

  Lemma j_amp_stdout : stdout_file m stdout_init.
  Proof.
    unfold stdout_file, stdout_init. cbn [so_active so_buf so_first so_lbf_nl].
    let f := eval vm_compute in (le_val (img_bytes RSTDOUT 4)) in
    let md := eval vm_compute in (le_val (img_bytes (RSTDOUT + 136) 4)) in
    exists (Z_to_bv 64 f), (Z_to_bv 64 md), (img_bytes (RSTDOUT + 152) 80), (img_bytes RSTDOUT_BUF 1024).
    split; [unfold file_cells; jimg|].
    split; [vm_compute; reflexivity|].
    split; [jimg|].
    split; [reflexivity|]. split; [unfold zlength; cbn; lia|]. intros _; reflexivity.
  Qed.

  Lemma j_amp_stderr : stderr_wfile0A m.
  Proof.
    unfold stderr_wfile0A.
    let f := eval vm_compute in (le_val (img_bytes RSTDERR 4)) in
    let md := eval vm_compute in (le_val (img_bytes (RSTDERR + 136) 4)) in
    let e := eval vm_compute in (le_val (img_bytes (RSTDERR + 40) 8)) in
    let we := eval vm_compute in (le_val (img_bytes (RSTDERR + 32) 8)) in
    exists (Z_to_bv 64 f), (Z_to_bv 64 md), e, we, (img_bytes (RSTDERR + 152) 80).
    split; [unfold file_cells; jimg|].
    split; [vm_compute; reflexivity|]. split; [left; reflexivity| lia].
  Qed.
End JI2.
