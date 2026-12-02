(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]









 *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import F_syscalls F_stdio_write F_fwritex_gen F_fwritex_stdout F_fwritex_so F_fwrite StdioFiles Stdio_kit F_fwrite_so.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Theorem fwrite_stdout_proof {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St) :
  fwrite_stdout_stmt get_so set_so.
Proof.
  unfold fwrite_stdout_stmt. intros until s. intros GS SS TW SOF SRC BYT LS -> -> -> ST LO GLO SP47 S47 SEPS1 SEPS2 SEPS3 SSP MI.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
  assert (LSB : length (zb s) = length s) by apply zb_length.
  set (S := bv_unsigned a0) in *.
  assert (EA0 : a0 = Z_to_bv 64 S) by (subst S; symmetry; apply Z_to_bv_bv_unsigned).
  unfold FWRITE_SO_DEPTH, OUT_DEPTH, GLOBALS_TOP in *. unfold zlength in *.
  change psegs with psegs in *.
  pose proof SSP as SSP0. destruct SSP as [GOT GUARD]. change psegs with psegs in GOT, GUARD. unfold got_ssp, ssp_guard in GOT, GUARD.
  (* the lock word (offset 140) is all fwrite reads of the FILE before the call: name the cells without losing [stdout_file] *)
  pose proof SOF as SOF0.
  destruct SOF as (flags & mode & tail & bufbytes & FC & FL72 & BUF & BUFP & BUFL & INACT).
  pose proof (rw_cells_bound _ _ _ _ FC) as BF.
  pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold file_cells in FC.
  rewrite EA0.
  eapply (implM_evt psegs). 2:{ intros ms' H; exact H. } cbv beta.
  carve_frame 64%nat ST.
  do 3 step. do 3 step. do 2 step. do 3 step. step. step. step. if_lit.
  step. step. step.
  rewrite ?(unsigned_lit (Z.of_nat (length s))) by (clear - LS; lia). rewrite ?Z.mul_1_l, ?Z.mul_1_r.
  assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; clear - RSP LO GLO; lia).
  assert (SOF1 : stdout_file m0 (get_so st)).
  { exists flags, mode, tail, bufbytes. split; [unfold file_cells; exact FC|]. split; [exact FL72|]. split; [exact BUF|].
    split; [exact BUFP|]. split; [exact BUFL | exact INACT]. }
  apply evt_done.
  eapply implM_post_evt''.
  { eapply (fwritex_so_spec get_so set_so GS SS) with (lo := lo) (canary := canary);
      [ exact TW | exact SOF1 | rewrite (unsigned_lit S) by (clear - BS LS; lia); exact SRC | exact BYT | unfold zlength; clear - LS; lia
      | reflexivity | reflexivity
      | rewrite ESP; exact ST | rewrite ESP; unfold OUT_DEPTH; clear - LO; lia | unfold GLOBALS_TOP; exact GLO
      | rewrite ESP; clear - SP47; lia
      | split; [exact GOT | exact GUARD] | exact MI
      | try (rewrite ?(unsigned_lit S) by (clear - BS LS; lia); rewrite ?ESP; unfold zlength; clear - LS BS LO GLO SP47 S47 SEPS1 SEPS2 SEPS3 RSP; lia) .. ]. }
  cbv beta. intros [] st2 ms2 PO2.
  destruct PO2 as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2 & -> & MU2 & WM2 & MI2 & ST2 & SOF2 & SSP2).
  rewrite ESP in MU2, ST2.
  rewrite (ret_pc_even (addr! (AddrU.f_fwrite_unlocked + 0x88))) by (cbn; lia).
  assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -64) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk))))))); C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { eapply (rw_cells_transport psegs _ m0 m2); [exact FR | exact MU2 | exact WM2 | cbn; clear - LO GLO RSP; lia]. }
  clear FR.
  (* back in fwrite: k == l, return nmemb; epilogue *)
  step. step. unfold zlength. rewrite (bv_eqb_refl' (Z_to_bv 64 (Z.of_nat (length s)))). cbv iota.
  do 4 step.
  do 9 step.
  release_frame FR2 ST2 (bv_unsigned sp).
  (* the return value [k==l ? nmemb : k/size] = ((size < 1) - 1) & nmemb = nmemb *)
  match goal with |- context [Z_to_bv 64 (Z.land ?x ?y)] =>
    replace (Z.land x y) with (Z.of_nat (length s));
      [| change x with (Z.ones 64); rewrite (unsigned_lit (Z.of_nat (length s))) by (clear - LS; lia);
         rewrite Z.land_comm, Z.land_ones by (clear; lia); rewrite Z.mod_small by (clear - LS; lia); reflexivity ]
  end.
  apply evt_done. unfold fwrite_stdout_post.
  do 14 eexists. exists m2.
  split; [reflexivity|].
  split. { apply (munch_trans _ m m0 m2).
           - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; clear - LO GLO RSP; intros; lia.
           - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; clear - LO GLO RSP; intros; lia. }
  split. { eapply wmono_trans; [exact WM | exact WM2]. }
  split; [exact MI2|]. split; [exact ST2|]. split; [exact SOF2 | exact SSP2].
Qed.
