(* reloc-zl14g5 0f9d475e26492cb83a3d7655902db624 *)
                                                  
(** * GzW.Crc32Iface: crc32(crc, buf, len) on gzio_fuzzer's image, in submission 5's machine framework
(* reloc_lits: moved to the unpatched link (inv3) *)

    [crc32_stmt] has the shape of submission 5's [P.Zg_adler32_iface.adler32_stmt] (the contract read_buf's
    adler32 call uses), for crc32 at         with the model's [crc32_upd].  [crc32_call] proves it from
    submission 1's proof moved to gzio's link ([GzW.S1.S0Fuzz_crc.s0_crc32], at any FP state):
    - submission 1 runs the same machine ([RiscvSemantics.step]) from [mkst regs pc m rom], and its result keeps
      the callee-saved registers and changes memory only in the 80-byte frame below sp ([frame_mod]);
    - [GzW.RegsFull] gives the [mkR] shape of the final register file;
    - its model, the braided [crc32_z_model], is the bytewise CRC ([CkMathCrc.crc32_z_model_spec]), which is
      submission 5's [crc32_upd] ([crc32_spec_upd] below). *)

(* L1a (            ,           ,           s2): the two-world form. The original plain image is named only as Src_zlib_gzio_fuzzer_repro.M and by position (ImgOS.ReproOSegs), so this file builds at mat-gz1 and at the patched materials alike *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr Exec MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.GzW.Crc32Null plain_halts.GzW.RegsFull.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.GzW.S1.PropExec ubsan_agrees.GzW.S1.CatSim ubsan_agrees.GzW.S1.Hoare ubsan_agrees.GzW.S1.SeqExec ubsan_agrees.GzW.S1.RefMemcpyLib ubsan_agrees.GzW.S1.Frame ubsan_agrees.GzW.S1.StoreOk ubsan_agrees.GzW.S1.FuzzMem
  asan_agrees.GzW.S1.S0FuzzBase asan_agrees.GzW.S1.S0FuzzIface asan_agrees.GzW.S1.S0Fuzz_crc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.GzW.S1.cks.CkXt ubsan_agrees.GzW.S1.cks.CkModel ubsan_agrees.GzW.S1.cks.CkMathCrc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* kitfix4 alias stage: Module S1P := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.PropExec expanded *) Ltac Stdlib.micromega.Lia.lia ::= tryif OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.PropExec.noncert_goal_has_var then (Stdlib.micromega.Zify.zify; xlia Stdlib.micromega.Lia.zchecker) else first [ solve [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.PropExec.noncert_clear_all; Stdlib.micromega.Zify.zify; xlia Stdlib.micromega.Lia.zchecker] | Stdlib.micromega.Zify.zify; xlia Stdlib.micromega.Lia.zchecker ]. Ltac Stdlib.micromega.Lia.nia ::= tryif OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.PropExec.noncert_goal_has_var then (Stdlib.micromega.Zify.zify; xnia Stdlib.micromega.Lia.zchecker) else first [ solve [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.PropExec.noncert_clear_all; Stdlib.micromega.Zify.zify; xnia Stdlib.micromega.Lia.zchecker] | Stdlib.micromega.Zify.zify; xnia Stdlib.micromega.Lia.zchecker ].
(* kitfix4 alias stage: Module S1C := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.CatSim expanded *)
(* kitfix4 alias stage: Module S1H := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.Hoare expanded *)
(* kitfix4 alias stage: Module S1S := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.SeqExec expanded *)
(* kitfix4 alias stage: Module S1R := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.RefMemcpyLib expanded *)
(* kitfix4 alias stage: Module S1F := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.Frame expanded *)
(* kitfix4 alias stage: Module S1O := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.StoreOk expanded *)
(* kitfix4 alias stage: Module S1M := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.FuzzMem expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(* kitfix4 alias stage: Module S1B := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.S0FuzzBase expanded *)
(* kitfix4 alias stage: Module S1I := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.S0FuzzIface expanded *)
(* kitfix4 alias stage: Module S1Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.S0Fuzz_crc expanded *)
(* kitfix4 alias stage: Module CX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.cks.CkXt expanded *)
(* kitfix4 alias stage: Module CM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.cks.CkModel expanded *)
(* kitfix4 alias stage: Module CC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.cks.CkMathCrc expanded *)

Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The model: submission 1's bytewise CRC is submission 5's crc32_upd         *)
(* ------------------------------------------------------------------------- *)

Lemma xtn_same : forall n c, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkXt.xtn n c = ZChecksum.xtn n c.
Proof. induction n as [|n IH]; intros c; [reflexivity|]. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkXt.xtn ZChecksum.xtn]. rewrite IH. reflexivity. Qed.

Lemma crc_fold_same : forall bs c, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkXt.crc_fold c bs = ZChecksum.crc_fold c bs.
Proof.
  induction bs as [|b bs IH]; intros c; [reflexivity|].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkXt.crc_fold, ZChecksum.crc_fold in *. cbn [fold_left]. rewrite IH. f_equal.
Qed.

Lemma crc_pre_same : forall c, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkModel.crc_pre c = Z.lxor (wrap32 c) MASK32.
Proof.
  intros c. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkModel.crc_pre, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkModel.M32, wrap32, MASK32. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.lnot_spec, Z.lxor_spec, Z.land_spec by lia.
  destruct (Z.testbit 4294967295 n), (Z.testbit c n); reflexivity.
Qed.

Lemma crc32_spec_upd : forall c bs, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkMathCrc.crc32_spec c bs = crc32_upd c bs.
Proof.
  intros c bs. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkMathCrc.crc32_spec, crc32_upd, crc32_model.
  rewrite crc_pre_same, crc_fold_same. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The contract                                                              *)
(* ------------------------------------------------------------------------- *)


(** crc32(crc, buf, len): the buffer [d] below the stack's low bound, an 80-byte frame below sp, the return
    address even (a jal's) *)

(* ------------------------------------------------------------------------- *)
(* Submission 1's premises and conclusions, in submission 5's terms           *)
(* ------------------------------------------------------------------------- *)


(** gzio's first segment (       ..       , read only) holds crc_table and crc_braid_table *)




Lemma bytes_map : forall d : list byte, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkMathCrc.bytes (map (fun b : byte => bv_unsigned b) d).
Proof.
  intros d. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkMathCrc.bytes. apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (b & <- & _).
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.


(** what an 80-byte frame below sp, and nothing else, being written does to submission 5's memory facts *)


(** [crc32_call] with the model arguments first (the order submission 5's call sites give, as its
    [P.Zg_sto_rdo.adler32_call]) *)

(** the byte values of a list of [Z] bytes, through [Z_to_bv 8] (submission 5's [zb8]) *)
Lemma map_unsigned_bytes : forall l : list Z, Forall (fun b => 0 <= b < 256) l ->
  map (fun b : byte => bv_unsigned b) (map (Z_to_bv 8) l) = l.
Proof.
  induction l as [|x l IH]; intros H; [reflexivity|]. inversion H as [|? ? Hx Hl]; subst.
  cbn [map]. rewrite IH by exact Hl. f_equal. rewrite Z_to_bv_unsigned. apply bv_wrap_small.
  unfold bv_modulus. cbn. lia.
Qed.
