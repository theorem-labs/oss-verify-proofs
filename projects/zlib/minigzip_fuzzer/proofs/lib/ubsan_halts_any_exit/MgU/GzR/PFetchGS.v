(** MgU copy at zlib 1.4 (      , 2026-11-12): the plain 1.4 text of union u6 (below) over [usegs], minigzip's
    UBSan image MU, with the MgU copies of its GzR imports and MU's pcs. *)

(** * GzR.PFetchGS — gz_fetch's machine contract on a GZP of any content at zlib 1.4, as a STATEMENT
      (s2, 2026-11-12; lead's 12:47Z ask: a Prop definition of its own, so that gz_read's proof can take it as a
      premise while GzR/PFetchG.v's walk is re-fitted to 1.4 to prove exactly this Prop)

    [gz_fetch_stmtG14] is [GzReadContractsG.gz_fetch_stmtG] with ONE change: the result predicate keeps only the
    0 half of [look_resG].  The half "-1 -> err is neither Z_OK nor Z_BUF_ERROR" is dropped, because it is false at
    1.4: gz_fetch's GZIP arm returns gz_decomp's -1, and 1.4's gz_decomp returns -1 with err Z_OK or Z_BUF_ERROR
    when inflate's last answer is Z_BUF_ERROR (the lead's 11:48Z ruling on S6's ASK G1: gz_decomp_stmtG14 drops the
    same half).  Everything else is word for word: the premise [x.have = 0], the precondition [rd_liveG], the
    result [rd_resG] (a0 = the result, 0 or -1, mode GZ_READ, the handle at [file] with its invariant [er_rd] and
    its fd on a held file) and [same_posG] (pos, seek, skip, fd kept; x.have may change).

    This file holds the definition only: no proof, no Admitted, no Axiom. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzClose GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContractsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section FetchStmt14.
Variable segs : list Segment.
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
(** The file behind [fd] is one the state holds (any content). *)
Variable rd_file : St -> Z -> Prop.

Local Notation gzc := (gz_contract segs pc_of stack_of dblocks iblocks env frame).
Local Notation rd_liveG :=
  (GzReadContractsG.rd_liveG segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).
Local Notation rd_resG :=
  (GzReadContractsG.rd_resG segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).

(** gz_fetch(state), called with [x.have = 0], at zlib 1.4. *)
Definition gz_fetch_stmtG14 : Prop :=
  forall (g : G) (file : Z),
  x_have (g_x g) = 0 ->
  gzc FGz_fetch (Some g) (gz_fetch gops gfuel g) [] (fun r => Some (fst r))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rd_liveG g file s m a0)
    (fun r s' m' a0' => rd_resG file r s' m' a0' /\ same_posG g (fst r) /\ (snd r = 0 -> g_size (fst r) <> 0)).

End FetchStmt14.
