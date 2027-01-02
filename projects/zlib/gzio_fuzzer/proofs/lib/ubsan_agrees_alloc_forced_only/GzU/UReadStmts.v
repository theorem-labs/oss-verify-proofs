(* SPDX-License-Identifier: MIT *)
(** * GzU.UReadStmts — U4: the statements of gz_load and gz_skip, functions of their own on gzio's UBSan image

    The plain and ASan builds inline gz_load (into gz_avail, gz_fetch and gz_read) and gz_skip (into gz_read, gzgets
    and gzungetc), so [GzR.GzReadContracts] has no statement for them.  On the UBSan image they are calls
    ([GzPcU.GZ_LOAD_PC_U], [GzPcU.GZ_SKIP_PC_U]).  The statements below take the plain read statements' text at
    [usegs], on the same empty-file paths ([rd_eof]: every read of the handle's fd returns 0):
    - [gz_skip_stmt_u]: [GzReadContracts.gz_fetch_stmt]'s shape, [call_contract] at gz_skip's entry with its own stack
      budget [skip_stack].  [len] is the pending skip (gz_skip_pending passes [g_skip]: [gz_ok] gives
      [0 <= len < 2^63], [gz_room] the room [x.pos + len <= POS_MAX]).  The post is [rd_res] and the facts gz_read,
      gzgets and gzungetc carry past the skip: x.pos moved forward by at most [len]; the pending seek, the skip and
      the fd kept; allocated buffers stay allocated on a 0 result (gzungetc writes [out] after the skip).
    - 1.4: gz_skip(state) skips the pending [g_skip g] (no len argument); its post keeps
      x.pos moved forward by at most the skip, the fd, the size on success, and skip = 0 on success (1.4's
      gz_skip_have rewrites skip and the ghost seek).  gz_load clears [again] first: its handle is
      [set_eof 1 (set_again 0 g)].
    - [gz_load_stmt_u]: on an empty file gz_load sets [*have] to 0; its one read returns 0; it sets [eof] and returns 0.
      [have] is a cell of the caller's frame (gz_avail's [got]), above gz_load's sp.  [call_contract]'s [frame] at
      gz_load's sp cannot let it write that cell: a write above sp must be a client write, and gz_avail's own frame
      is not its client's memory.  So the statement is [call_contract]'s text with [env] and [frame] at the caller's
      entry sp [spo] (the caller holds [env] there; gz_load writes only below [spo] and in what the gz layer owns),
      and its post says that between gz_load's sp and [spo] only [have] changed.  Under the empty-read invariant
      [how = LOOK], so gz_fetch's and gz_read's calls of gz_load (COPY) never run: gz_avail is its only caller. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section ReadStmtsU.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Variables (load_stack skip_stack : Z).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable rd_eof : St -> Z -> Prop.

Local Notation own := (owned dblocks iblocks).
Local Notation rlive := (rd_live usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation rres := (rd_res usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation rafter := (rd_after usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

(** gz_skip(state, len): skip [len] bytes of output, or to the end of the file. *)
Definition gz_skip_stmt_u : Prop :=
  forall (g : G) (file : Z),
  0 <= g_skip g < 2 ^ 63 -> x_pos (g_x g) + g_skip g <= POS_MAX ->
  call_contract usegs env frame GZ_SKIP_PC_U skip_stack (own (Some g)) (gz_skip gops gfuel g) [] []
    (fun r => own (Some (fst r)))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rlive g file s m a0)
    (fun r s' m' a0' => rres file r s' m' a0' /\ x_pos (g_x g) <= x_pos (g_x (fst r)) <= x_pos (g_x g) + g_skip g
                        /\ g_fd (fst r) = g_fd g /\ (snd r = 0 -> g_skip (fst r) = 0)
                        /\ (snd r = 0 -> g_size g <> 0 -> g_size (fst r) <> 0)
                        (* the pending skip plus the position never grows, on success or failure *)
                        /\ x_pos (g_x (fst r)) + g_skip (fst r) <= x_pos (g_x g) + g_skip g).

(** gz_load(state, buf, len, &have) on an empty file, [have] the 4-byte cell at [H] in the caller's frame below its
    entry sp [spo].  [buf] is [len] writable bytes (the read node asks it of the kernel's destination). *)
Definition gz_load_stmt_u : Prop :=
  forall (g : G) (file Bf len H : Z) (j : list byte),
  0 <= len < 2 ^ 31 ->
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (spo : word),
  env c s m (own (Some g)) spo tp lo ->
  rlive g file s m a0 -> a1 = wz Bf -> a2 = wz len -> a3 = wz H ->
  wr_at usegs m Bf len -> Bf < 2 ^ 63 -> rw_cells usegs m H [CB 4 j] -> H mod 4 = 0 ->
  bv_unsigned sp <= H -> H + 4 <= bv_unsigned spo ->
  lo <= bv_unsigned sp - load_stack -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  implM usegs (gz_load gops gfuel g len) s
    (fun r s' ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
       ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F' (ret_pc ra) fc' None m' (seg_rom usegs)
       /\ frm0 fc'
       /\ env c s' m' (own (Some (fst (fst r)))) spo tp lo
       /\ frame c s s' m m' spo []
       /\ (forall x : word, bv_unsigned sp <= bv_unsigned x < bv_unsigned spo -> outside [(H, H + 4)] (bv_unsigned x) ->
           m' x = m x)
       /\ r = (set_eof 1 (set_again 0 g), [], 0) /\ a0 = wz 0
       /\ rafter file (Some (set_eof 1 (set_again 0 g))) s' m' /\ rw_cells usegs m' H [C4 (wz 0)])
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_LOAD_PC_U) fc None m (seg_rom usegs)).

End ReadStmtsU.
