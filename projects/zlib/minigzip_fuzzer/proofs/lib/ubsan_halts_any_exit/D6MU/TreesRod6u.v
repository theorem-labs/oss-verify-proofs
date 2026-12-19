(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5 2c3571dad6e5a6a6ffb77c3388fb46c0 *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr MemRel RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Export TreesRod.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Import Segs6u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.
Definition R6u : trod :=
  TROD AddrU.d__length_code AddrU.d_extra_lbits AddrU.d_base_length AddrU.d__dist_code AddrU.d_extra_dbits AddrU.d_base_dist AddrU.d_static_ltree AddrU.d_static_dtree AddrU.d_bl_order AddrU.d_extra_blbits
       AddrU.d__dist_code (addr! (AddrU.d_base_dist + AddrU.dz_base_dist)) AddrU.d_static_l_desc.

Lemma trod_ok6u : trod_ok R6u s6u_segs.
Proof.
  unfold trod_ok.
  repeat match goal with |- _ /\ _ => split end;
    try (vm_compute; reflexivity); cbn; lia.
Qed.

(* [comment removed for export] *)
Definition trees_rod_clear6u (mem : word -> option byte) : Prop := trees_rod_clear R6u mem.
End FXG.
