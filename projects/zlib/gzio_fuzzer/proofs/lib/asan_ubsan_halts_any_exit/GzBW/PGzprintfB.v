(* SPDX-License-Identifier: MIT *)
(* The statement home of
   gzvprintf on gzio's both image at zlib 1.4; its walk is GzBW/PGzvprintfWB, the wrapper's GzBW/PGzprintfOkB. *)
(** * GzBW.PGzprintfB — gzvprintf's contract on gzio's both image (zlib 1.4)

    [gzvprintf_stmtAr]: [GzPrintf.gzvprintf_stmt]'s text in the refund form, as GzBW/GzWriteContractsB's
    [gzprintf_stmtAr] without gzprintf's own fake frame (its [+ 1]): the format by IcptSnB's [fmt_inA], the va_list at
    [VA] in memory, and where they lie as vsnprintf's contract needs ([vsn_placeA]).  At 1.4 gzvprintf calls gz_error
    twice at most (the entry's gz_error(state, Z_OK, NULL) and one stalled-write gz_error(state, Z_BUF_ERROR, msg)), so
    the credit carries [2 * cr_of FGz_error] and errno's cell rides in X ([ERRNO_IV]) with [errno_cellA] in the pre and
    the post, as [gzprintf_stmtAr]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require IcptSnB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3 Require GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA GzSzA.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section Gzprintf.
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
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
Variables (C K : Z) (phi : DS -> Z) (PHI0 : Z).

Local Notation car := (call_contract_Ar addr env frame cl_live cl_frames RT nstep).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation flusho := (cr_flusho C K phi PHI0 (cr_of FGz_init)).
Local Notation backo := (cr_backo C K phi).
Local Notation at_file := (GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_api := (GzContracts.res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gzvprintf(file, format, va) on gzio's both image at 1.4. *)
Definition gzvprintf_stmtAr : Prop :=
  forall (f : option G) (file Fm VA : Z) (fmt : list Z) (args : list gz_arg) (slots : list word) (out : list Z),
  gvsnprintf gops fmt args = Some out -> IcptSnB.vsn_shapeA fmt args -> zlen out <= GzPrintf.SN_TEXT_MAX ->
  gz_room f GzPrintf.SN_TEXT_MAX -> api_ok f ->
  car (pc_of FGzvprintf) (stack_of FGzvprintf) (fk_of FGzvprintf) (flusho f + (C + K) * zlen out + 2 * cr_of FGz_error)
    (fun r => backo (fst r)) (lv_of FGzvprintf) (owned f) (gzvprintf gops gfuel f fmt args) ERRNO_IV []
    (fun r => owned (fst r))
    (fun _ s m sp a0 a1 a2 _ _ _ _ _ =>
       at_file f file s m a0 /\ IcptSnB.fmt_inA bsegs m Fm VA fmt /\ a1 = wz Fm /\ a2 = wz VA
       /\ GzPrintf.vargs bsegs m (bv_unsigned sp) VA slots args /\ IcptSnB.vsn_placeA Fm VA fmt slots args
       /\ (IcptSnB.fmt_atA bsegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k)
       /\ wr_okf wr_ok s f /\ errno_cellA m)
    (fun _ _ _ _ => (Fm, zlen fmt + 1) :: IcptSnB.str_bufs slots args)
    (fun r s' m' a0' => res_api f GzPrintf.SN_TEXT_MAX file r s' m' a0' /\ sz_keep f (fst r) /\ errno_cellA m').

End Gzprintf.
