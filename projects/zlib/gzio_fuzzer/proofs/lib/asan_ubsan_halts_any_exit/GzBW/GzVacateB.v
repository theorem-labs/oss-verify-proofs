(* SPDX-License-Identifier: MIT *)
(* No A twin exists: the ASan library has no gz_vacate walk. *)
(** * GzBW.GzVacateB: zlib 1.4's gz_vacate on gzio's both image, the contract

    gzwrite.c 1.4's gz_vacate(state) ([Gz.GzWrite.gz_vacate]): if the pending input reaches past the first half of
    [in] (next_in + avail_in > in + size), compress it (gz_comp(state, Z_NO_FLUSH)), and then either point next_in
    back at [in] (nothing left), or move what a stall left to the start of [in] and answer whether it still overflows
    the first half.  On gzio both it is a function of its own at 0x9a49c (80-byte frame), called by gzvprintf.
    - The statement is [GzWriteContractsB.gz_comp_stmt2A]'s form (it calls gz_comp once the buffers exist): the same
      credit and refund ([cr_compN] / [cr_backN]), no live chunk; its pc is the B image's 0x9a49c, and since gz_fn has
      no entry for it, its stack is gz_vacate's frame on top of gz_comp's need and its fake frames are gz_comp's.
    - The input lies in [in] ([SrcIn]: gzvprintf formats into [in]), so there is no caller buffer.
    - The post: the C value (the flag, 0 or 1), the handle at the same file, and what gzvprintf reads after it: the
      input fits in the first half of [in], still in [in], with gz_comp's kept fields.  On this harness gz_comp leaves
      no input (gz_comp_stmt2A's post: avail_in = 0), so the flag is 0 and the memmove arm is never reached.
    - either the handle comes back unchanged and its input fits, or nothing is pending and the
      input sits at the start of [in]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzClose GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteContractsB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** gz_vacate's entry and frame on gzio both (g6 listing) *)
Definition ZB_GZ_VACATE : Z := 0x9a45c.
Definition ZB_GZ_VACATE_FRAME : Z := 80.

Section VacateContractA.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable wr_ok : St -> Z -> Prop.
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable fk_of : gz_fn -> nat.
Variables (C K : Z) (phi : DS -> Z).

Local Notation car := (call_contract_Ar addr env frame cl_live cl_frames RT nstep).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation compN := (cr_compN C K phi).
Local Notation backN := (cr_backN C K phi).
Local Notation at_file := (GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_w := (GzContracts.res_w bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gz_vacate: [gz_comp_stmt2A]'s form at the B pc, the input in [in], the flag as the C value. *)
Definition gz_vacate_stmtA : Prop :=
  forall (g : G) (file : Z),
  g_mode g = GZ_WRITE -> fresh_ok g -> msg_ok g -> out_ok g -> s_ain (g_strm g) < 2 ^ 31 -> g_size g <> 0 ->
  (exists off, s_src (g_strm g) = SrcIn off) ->
  car ZB_GZ_VACATE (ZB_GZ_VACATE_FRAME + stack_of FGz_comp) (fk_of FGz_comp) (compN g) (fun r => backN (fst r)) 0
    (owned (Some g)) (gz_vacate gops gfuel g) ERRNO_IV [] (fun r => owned (Some (fst r)))
    (fun c s m sp a0 _ _ _ _ _ _ _ => at_file (Some g) file s m a0 /\ wr_ok s (g_fd g) /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => res_w file (fst r, if snd r then 1 else 0) s' m' a0' /\ snd r = false
                        /\ w_back g (fst r) /\ gz_used (fst r) = gz_used g /\ g_size (fst r) = g_size g
                        /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ g_direct (fst r) = g_direct g
                        /\ (exists off, s_src (g_strm (fst r)) = SrcIn off)
                        /\ in_off (fst r) + s_ain (g_strm (fst r)) <= g_size (fst r)
                        /\ ((fst r = g /\ in_off g + s_ain (g_strm g) <= g_size g)
                            \/ (s_ain (g_strm (fst r)) = 0 /\ s_src (g_strm (fst r)) = SrcIn 0))
                        /\ errno_cellA m').

End VacateContractA.
