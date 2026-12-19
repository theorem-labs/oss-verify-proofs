(** * GzR.PReadGS — gz_read's machine contract on a GZP of any content at zlib 1.4, as a STATEMENT
      (             S6, 2026-11-12; lead's 13:48Z ask: a Prop definition of its own, frozen before the walk, so that
      gzread's proof (GzR/PApiG.v) can take it as a premise while GzR/PReadG.v is re-fitted to 1.4 to prove exactly
      this Prop)

    [gz_read_stmtG14] is [GzReadContractsGNr.gz_read_stmtGN] WORD FOR WORD ([gz_read_stmtG14_iff] below is proved by
    [exact]): gz_read(state, buf, len), [len] below 2^31, the position with room for [len] more bytes, the caller's
    buffer outside the plain image.  The result: the number of bytes read in a0, those bytes at [buf], the handle at
    [file] with its invariant [er_rd] and its fd on a held file, mode GZ_READ, the position grown by at most [len]
    and never less than it was, the buffer still an array, the fd kept.

    Why no clause changes at 1.4 (read against Gz/GzRead.v's 1.4 gz_read / gz_read_loop / gz_skip):
    - a0 = the count: 1.4 returns the bytes read also when an error ended the call (the error is deferred to the
      next call); the model's [snd r] is those bytes on every path;
    - a failed gz_fetch that left nothing ends the loop with gz_fetch's handle ([PFetchGS.gz_fetch_stmtG14]); one
      that left output (gz_decomp's bytes before its error) goes round to the copy from [out];
    - the direct COPY arm (gz_load into [buf]) counts the bytes read before a failed read into the result and the
      position; x.have is not touched there, so gz_error's handle is the model's;
    - the direct GZIP arm (gz_decomp into [buf]) stores x.have = 0 after BOTH results and counts gz_decomp's bytes
      ([PDecompGS.gz_decomp_spec14]'s clauses for user = true);
    - at the end of the input inside a gzip member with no error yet, 1.4 sets Z_BUF_ERROR ("unexpected end of
      file"): [er_rd]'s clause for Z_BUF_ERROR (eof = 1, avail_in = 0, how = GZIP) is that arm's state;
    - gz_skip's arms keep or lower [gz_used] (a skip to the end of the file drops the rest of the skip).

    This file holds the definition and its identity with the 1.3.1-era name only: no walk, no Admitted, no Axiom. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzClose GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContracts GzReadContractsG GzReadContractsGNr.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section ReadStmt14.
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
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
(** The file behind [fd] is one the state holds (any content). *)
Variable rd_file : St -> Z -> Prop.

Local Notation gzc := (gz_contract segs pc_of stack_of dblocks iblocks env frame).
Local Notation rd_liveG :=
  (GzReadContractsG.rd_liveG segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).
Local Notation rd_afterG :=
  (GzReadContractsG.rd_afterG segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).
Local Notation rd_bufG := (GzReadContractsG.rd_bufG segs client).
Local Notation rd_arrG := (GzReadContractsG.rd_arrG segs).

(** gz_read(state, buf, len) at zlib 1.4, [len] below 2^31, the caller's buffer outside the plain image: the bytes
    at [buf], their number in a0. *)
Definition gz_read_stmtG14 : Prop :=
  forall (g : G) (file Bf len : Z),
  0 <= len < 2 ^ 31 -> gz_room (Some g) len -> rd_offimgN Bf len ->
  gzc FGz_read (Some g) (gz_read gops gfuel g len) [(Bf, Bf + len)] (fun r => Some (fst r))
    (fun c s m sp a0 a1 a2 _ _ _ _ _ => rd_liveG g file s m a0 /\ a1 = wz Bf /\ a2 = wz len /\ rd_bufG c s m sp Bf len)
    (fun r s' m' a0' => a0' = wz (zlen (snd r)) /\ rd_afterG file (Some (fst r)) s' m'
                        /\ bytes_at segs m' Bf (gz_bytes (snd r))
                        /\ g_mode (fst r) = GZ_READ /\ gz_used (fst r) <= gz_used g + len /\ zlen (snd r) <= len
                        /\ rd_arrG m' Bf len /\ g_fd (fst r) = g_fd g /\ x_pos (g_x g) <= x_pos (g_x (fst r))).

(** It is [GzReadContractsGNr.gz_read_stmtGN], the statement gzread's proof and the instance already name. *)
Lemma gz_read_stmtG14_iff :
  gz_read_stmtG14 <->
  GzReadContractsGNr.gz_read_stmtGN segs gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
    iblocks env frame client rd_file.
Proof. split; intros H; exact H. Qed.

End ReadStmt14.
