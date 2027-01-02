(** * MgU.GzR.PLeafGE2S — the STATEMENT of GzR/PLeafGE2's [gzerror_stmtH2] at the UBSan image MU (       , H-ubsan U4,
      2026-11-04)

    PLeafGE2 states gzerror's contract inside a Section that fixes the plain image ([psegs]) and the plain pc table
    ([gzio_pc]).  This file is its statement only, word for word, at [usegs] and [gzio_pc_u]; the proof at MU is
    U2's (gzerror is instrumented).  The message's address ([PLeafGE2.errmsg_at]: rodata 0x10766 / 0x103c6 or the
    handle's own block) is the same in both images (MU's rodata is MP's).  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import PLeafGE2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section Leaf2U.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable hok : option G -> Prop.

Local Notation gzc := (gz_contract usegs gzio_pc_u stack_of dblocks iblocks env frame).
Local Notation atf := (at_file usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** PLeafGE2's [gzerror_stmtH2] at MU. *)
Definition gzerror_stmtH2_u : Prop :=
  forall (f : option G) (file E : Z),
  hok f ->
  gzc FGzerror f (gret gops (gzerror f)) (if E =? 0 then [] else [(E, E + 4)]) (fun _ => f)
    (fun c s m sp a0 a1 _ _ _ _ _ _ => atf f file s m a0 /\ a1 = wz E
                               /\ (E <> 0 -> client c s sp E 4 /\ exists v, rw_cells usegs m E [C4 v]))
    (fun r s' m' a0' =>
       gzh s' m' file f
       /\ match snd r with
          | Some e => E <> 0 -> rw_cells usegs m' E [C4 (gzw e)]
          | None => E <> 0 -> exists v, rw_cells usegs m' E [C4 v]
          end
       /\ match fst r with
          | None => a0' = wz 0
          | Some bs => a0' = wz (errmsg_at addr f) /\ bytes_at usegs m' (errmsg_at addr f) (gz_bytes (bs ++ [0]))
          end).

End Leaf2U.
