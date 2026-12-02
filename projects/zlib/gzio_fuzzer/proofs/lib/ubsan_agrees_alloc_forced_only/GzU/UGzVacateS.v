(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac SysStep Mem Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC3 Require Import GzVFrame PGzPrintf.
Import ListNotations.
Open Scope Z_scope.

Definition GZ_VACATE_PC_U : Z := 0x1ec50.

Section VAU.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable wr_ok : St -> Z -> Prop.
Variable vac_stk : Z.

Local Notation gzf' := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gz_vacate's contract, base: input pending at entry (gzvprintf's second vacate, after [avail_in += len]); no write
    fails, so the flag comes back false. *)
Definition gz_vacate_stmt_u : Prop :=
  forall (g : G) (file : Z),
  g_mode g = GZ_WRITE -> g_size g <> 0 -> s_ain (g_strm g) <> 0 -> s_ain (g_strm g) < 2 ^ 31 ->
  fresh_ok g -> msg_ok g -> out_ok g -> src_ok g ->
  call_contract usegs env frame GZ_VACATE_PC_U vac_stk (owned dblocks iblocks (Some g)) (gz_vacate gops gfuel g) [] []
    (fun r => owned dblocks iblocks (Some (fst r)))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => gzf' s m file (Some g) /\ a0 = Z_to_bv 64 file /\ wr_ok s (g_fd g))
    (fun r s' m' a0' => a0' = Z_to_bv 64 0 /\ snd r = false /\ gzf' s' m' file (Some (fst r))
                        /\ fresh_ok (fst r) /\ msg_ok (fst r) /\ out_ok (fst r) /\ w_back g (fst r)
                        /\ gz_used (fst r) = gz_used g /\ g_size (fst r) = g_size g
                        /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ g_direct (fst r) = g_direct g
                        /\ ((fst r = g /\ in_off g + s_ain (g_strm g) <= g_size g)
                            \/ (s_ain (g_strm (fst r)) = 0 /\ s_src (g_strm (fst r)) = SrcIn 0))).
End VAU.
