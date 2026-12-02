(*                                PROOF of the AU site                     (                              ), the 11-15 proof
   (Both/DUA/Sp/A_aefFW.v l.57-66) on the r2 AU image: auipc a0 ; lw a0,(PAEF_BLOCK + 8) ; ret. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import A_allocinj_count_spec_r2.   (* LAST *)
Open Scope Z_scope.

Theorem A_aef_count_spec_r2_proof : A_aef_count_spec_r2_stmt.
Proof.
  unfold A_aef_count_spec_r2_stmt. intros until n. intros NC Hn RIMG.
  unfold paef_count_entry, PAEF_BLOCK in *.
  match type of NC with rw_cells _ _ ?A _ =>
    let v := eval vm_compute in A in replace A with v in NC by reflexivity end.
  (* auipc a0 ; lw a0,(PAEF_BLOCK + 8) *)
  zstep. zstep.
  replace (sx32 (Z_to_bv 64 n)) with (Z_to_bv 64 n : word)
    by (unfold sx32; f_equal; rewrite unsigned_lit by lia; rewrite swrap32_id by lia; reflexivity).
  (* ret *)
  zstep. apply evtF_done. reflexivity.
Qed.
