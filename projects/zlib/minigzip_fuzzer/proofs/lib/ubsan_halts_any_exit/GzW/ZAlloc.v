(** * GzW.ZAlloc: zlib's default allocators on gzio_fuzzer's image, as pc-deflate's call contracts
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* reloc_lits: moved to the unpatched link (inv3) *)

    deflateInit2_ allocates through strm->zalloc and deflateEnd frees through strm->zfree; with zalloc/zfree
    NULL (gz_init's) these are zlib's zcalloc (0x1b858: malloc(items * size), the product an unsigned int)
    and zcfree (0x1b868: free(ptr)).  Each is a tail call, so its contract is the callee's
    ([Gz.GzCallees.malloc_spec], [free_spec], [free_null_spec]) at the wrapper's pc with the wrapper's
    arguments. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzCallees.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section ZAlloc.
Context {St ptr DS IS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Hypothesis CPC_MALLOC : cpc_of CMalloc = (symaddr Symbols.Plain.s_default_malloc).
Hypothesis CPC_FREE : cpc_of CFree = (symaddr Symbols.Plain.s_free).

Local Notation call := (call_contract psegs env frame).

(** zcalloc(opaque, items, size) = malloc(items * size) *)
Lemma zcalloc_spec : malloc_spec psegs gops cpc_of cstack_of addr env frame ->
  forall (O : list (ptr * Z)) (items size : Z),
  0 <= items < 2 ^ 32 -> 0 <= size < 2 ^ 32 -> 0 < items * size < 2 ^ 32 ->
  call Z_ZCALLOC (cstack_of CMalloc) O (gmalloc gops (items * size)) [] (fp_of addr O)
    (fun r => match r with Some p => (p, items * size) :: O | None => O end)
    (fun _ _ _ _ _ a1 a2 _ _ _ _ _ => a1 = wz items /\ a2 = wz size)
    (fun r _ m' a0' =>
       match r with
       | None => a0' = wz 0
       | Some p =>
           a0' = wz (addr p) /\ 0 < addr p /\ addr p + items * size < 2 ^ 63 /\ wr_at psegs m' (addr p) (items * size)
           /\ (exists bs : list byte, Z.of_nat (length bs) = items * size /\ bytes_at psegs m' (addr p) bs)
           /\ Forall (fun iv => addr p + items * size <= fst iv \/ snd iv <= addr p) (fp_of addr O)
       end).
Proof.
  intros MALLOC O items size HI HS HN. unfold call_contract.
  intros until lo. intros ENV [-> ->] LO SP16 FRM.
  eapply implM_evt with (P := fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (items * size)) (wz items) (wz size)
                                                      a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                                 F (wz (symaddr Symbols.Plain.s_default_malloc)) fc None m (seg_rom psegs)).
  - unfold Z_ZCALLOC. zstep. zstep. zstep. zstep.
    replace ((size * items) mod 4294967296) with (items * size) by (rewrite Z.mod_small; nia).
    apply evt_done. reflexivity.
  - intros ms' ->. rewrite <- CPC_MALLOC. eapply (MALLOC O (items * size)); [lia| exact ENV| reflexivity| exact LO| exact SP16| exact FRM].
Qed.

(** zcfree(opaque, ptr) = free(ptr), of a block the gz layer owns *)
Lemma zcfree_spec : free_spec psegs gops cpc_of cstack_of addr env frame ->
  forall (O1 O2 : list (ptr * Z)) (p : ptr) (n : Z),
  call Z_ZCFREE (cstack_of CFree) (O1 ++ (p, n) :: O2) (gfree gops (Some p)) [] (fp_of addr (O1 ++ O2))
    (fun _ => O1 ++ O2)
    (fun _ _ _ _ _ a1 _ _ _ _ _ _ => a1 = wz (addr p))
    (fun _ _ _ _ => True).
Proof.
  intros FREE O1 O2 p n. unfold call_contract.
  intros until lo. intros ENV -> LO SP16 FRM.
  eapply implM_evt with (P := fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (addr p)) (wz (addr p)) a2
                                                      a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                                 F (wz (symaddr Symbols.Plain.s_free)) fc None m (seg_rom psegs)).
  - unfold Z_ZCFREE. zstep. zstep. apply evt_done. reflexivity.
  - intros ms' ->. rewrite <- CPC_FREE. eapply (FREE O1 O2 p n); [exact ENV| reflexivity| exact LO| exact SP16| exact FRM].
Qed.

(** zcfree(opaque, NULL) = free(NULL) *)
Lemma zcfree_null_spec : free_null_spec psegs gops cpc_of cstack_of addr env frame ->
  forall (O : list (ptr * Z)),
  call Z_ZCFREE (cstack_of CFree) O (gfree gops None) [] (fp_of addr O)
    (fun _ => O) (fun _ _ _ _ _ a1 _ _ _ _ _ _ => a1 = wz 0) (fun _ _ _ _ => True).
Proof.
  intros FREEN O. unfold call_contract.
  intros until lo. intros ENV -> LO SP16 FRM.
  eapply implM_evt with (P := fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) (wz 0) a2
                                                      a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                                 F (wz (symaddr Symbols.Plain.s_free)) fc None m (seg_rom psegs)).
  - unfold Z_ZCFREE. zstep. zstep. apply evt_done. reflexivity.
  - intros ms' ->. rewrite <- CPC_FREE. eapply (FREEN O); [exact ENV| reflexivity| exact LO| exact SP16| exact FRM].
Qed.

End ZAlloc.
