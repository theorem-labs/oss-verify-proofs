(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5 2c3571dad6e5a6a6ffb77c3388fb46c0 *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout ZSLayout FillWinMem RomRead TreesRod.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import TreesRod.   (* r2c (pc-inflate 11-04): the dead D6S Require (Segs6 DS6 Callee6) removed *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6SM Require Export DeflBlkApi6_free.   (* r2c (pc-inflate 11-04): D6SM's, without the example_flush image *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Import Segs6u DS6u Callee6u TreesRod6u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition zsl_outA6u (mem : word -> option byte) (zp : zs_ptrs) (st : cstrm) : Prop :=
  cells s6u_segs mem (zp_out zp) 1 1 (Z.of_nat (length (cs_out_rev st)))
        (fun i => nth (Z.to_nat i) (cs_output st) 0).

(* [comment removed for export] *)
Definition ZR6u (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : Prop :=
  ds6u_scalars mem S p ds /\ ds6u_arrays mem S ds /\ tree_lens ds
  /\ ds6u_windowA mem p ds /\ ds6u_prevA mem p ds /\ ds6u_headA mem p ds /\ ds6u_pendA mem p ds
  /\ zsl_scalars s6u_segs mem (p_strm p) zp S (ds_strm ds)
  /\ zsl_input s6u_segs mem zp (ds_strm ds)
  /\ zsl_outA6u mem zp (ds_strm ds).

(* [comment removed for export] *)


(* zlib 1.4 (       2026-11-12): the two GOT slots of _length_code / _dist_code do not exist in the 1.4 link (the
   deflate arms reach both tables directly), so the image check that stood here is gone. It had no user:
   Lemma got6u_ok : chk_rom s6u_segs AddrU.a_deflate_fast_1 (tab64_byte (fun i => if i =? 0 then AddrU.d__length_code else AddrU.d__dist_code)) 16 = true.
   [got6u_clear] is kept as it was (a clear range of the overlay), so [rod6u] keeps its shape for every user. *)

(* [comment removed for export] *)


(* [comment removed for export] *)


(* the input pointer is nonnegative in both cases of zrh_I: zr_regions' last region is the input buffer *)


(* [comment removed for export] *)
(* [comment removed for export] *)Definition DSLOW_FRAME6u : Z := 464.
(* [comment removed for export] *)
Definition DSLOW_FR6u : Z := 128.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)



Definition A6U_DEFLATE_SLOW : Z := AddrU.f_deflate_slow.



(* [comment removed for export] *)
Lemma cell_write_same_at : forall M a b (w : nat) v,
  b = a -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell s6u_segs (wbytes M (zw b) (Z_to_le_bytes w v)) a w v.
Proof. intros M a b w v -> Ha Hw. apply cell_write_same; assumption. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
End FXG.
