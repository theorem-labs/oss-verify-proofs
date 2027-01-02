(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require DUImg.
(* tablify: table AddrU.v md5 2c3571dad6e5a6a6ffb77c3388fb46c0 *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
(* r2c (pc-inflate 11-04): dead Require removed: From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_example_flush_fuzzer_ubsan. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import ZlibStmtBase ExSmallIface MallocDefs LibMaskBits.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill SymAux.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Import Segs6u Callee6u Memset6u_run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.FMQ6M Require Import CallocLib6u.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(* [comment removed for export] *)
Lemma find_segment_off6u : forall a k, 0 < k -> (a + k <= AddrU.img_lo \/ AddrU.img_hi <= a) -> find_segment s6u_segs a k = None.
Proof.
  intros a k Hk H. unfold s6u_segs. apply DUImg.ref_find_segment_none; lia.   (* B3: the dsl image's own lemma *)
Qed.

Lemma mapped_of_store_ok6u : forall mem p n, 0 <= p -> 0 <= n -> p + n <= 2 ^ 64 ->
  (p + n <= AddrU.img_lo \/ AddrU.img_hi <= p) ->
  store_ok s6u_segs mem (zw p) (Z.to_nat n) = true ->
  forall x : word, p <= bv_unsigned x < p + n -> mem x <> None.
Proof.
  intros mem p n Hp Hn Hpn Hoff Hsok x Hx.
  destruct (Z.eq_dec n 0) as [->|Hn0]; [lia|].
  pose proof (store_ok_all s6u_segs mem (Z.to_nat n) (zw p) ltac:(rewrite u_zw_small, Z2Nat.id by lia; lia) Hsok x
                ltac:(rewrite u_zw_small, Z2Nat.id by lia; lia)) as W.
  unfold wview in W. destruct (mem x) as [b|]; [discriminate|].
  rewrite find_segment_off6u in W by lia. exact W.
Qed.
End FXG.
