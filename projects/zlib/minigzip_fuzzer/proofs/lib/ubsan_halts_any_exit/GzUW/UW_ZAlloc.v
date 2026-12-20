
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_ZAlloc — zlib's default allocators on gzio_fuzzer's UBSan image, as the gz layer's call contracts
    (U-B2 row 12; t1-uncompress)

    The plain lineage's GzW/ZAlloc at [usegs].  deflateInit2_ allocates through strm->zalloc and deflateEnd frees
    through strm->zfree; with zalloc/zfree NULL (gz_init's) these are zlib's zcalloc (0x1c4d0: malloc(items * size),
    the product an unsigned int) and zcfree (0x1c4e0: free(ptr)).  Each is a tail call (malloc 0x274f0, free 0x273b0,
    GzU/GzPcU's), so its contract is the callee's ([Gz.GzCallees.malloc_spec], [free_spec], [free_null_spec]) at
    the wrapper's pc with the wrapper's arguments.  UBSan adds no check to either. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section ZAllocU.
Context {St ptr DS IS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Hypothesis CPC_MALLOC : cpc_of CMalloc = (symaddr Symbols.Ubsan.s_default_malloc).
Hypothesis CPC_FREE : cpc_of CFree = (symaddr Symbols.Ubsan.s_free).

Local Notation call := (call_contract usegs env frame).

(** zcalloc(opaque, items, size) = malloc(items * size) *)

(** zcfree(opaque, ptr) = free(ptr), of a block the gz layer owns *)
Lemma zcfree_specU : free_spec usegs gops cpc_of cstack_of addr env frame ->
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
                                                 F (wz (symaddr Symbols.Ubsan.s_free)) fc None m (seg_rom usegs)).
  - unfold Z_ZCFREE. zstep. zstep. apply evt_done. reflexivity.
  - intros ms' ->. rewrite <- CPC_FREE. eapply (FREE O1 O2 p n); [exact ENV| reflexivity| exact LO| exact SP16| exact FRM].
Qed.

(** zcfree(opaque, NULL) = free(NULL) *)

End ZAllocU.
