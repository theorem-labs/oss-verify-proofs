(* SPDX-License-Identifier: MIT *)
(** * GzBS.BLoadStmtB — gz_load's statement on gzio's both image, a function of its own there

    The plain and ASan builds inline gz_load (into gz_avail, gz_fetch and gz_read), so GzB/GzReadContractsB has no
    statement for it; the both link keeps it a function (0x8d1bc), as the UBSan link does.  [gz_load_stmtB] is
    [gz_load_stmt_u] of projects/zlib/gzio_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/GzU/UReadStmts.v in GzReadContractsB's runtime form ([call_contract_A]'s text: [env_A], the
    runtime state's credits, fake frames and live chunks, [ASTA]), on the same empty-file paths ([rd_live]: every
    read of the handle's fd returns 0): gz_load clears [again] and errno (1.4), sets [*have] to 0, its one read
    returns 0, it sets [eof] and returns 0.  [have] is the 4-byte cell [H] in the caller's frame (gz_avail's [got]
    at its sp + 12), above gz_load's sp: [call_contract_A]'s [frame] at gz_load's sp cannot let it write that cell,
    so (as U's statement) [env_A] and [frame] are at the caller's entry sp [spo], and the post says that between
    gz_load's sp and [spo] only [H] changed.  [H] is stack below the runtime's ceiling, so its shadow says
    addressable ([af_acc_stack]).  [buf] is the caller's [len] bytes in a block the gz layer owns (gz_avail passes
    [in]), as GzB/GzReadCallsB's read wants it.  Under the empty-read invariant [how = LOOK], so gz_fetch's and
    gz_read's calls of gz_load (COPY) never run: gz_avail is its only caller.  gz_load's entry pc, stack budget and
    runtime budget are this file's parameters. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section LoadStmtB.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable rd_eof : St -> Z -> Prop.
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
(** gz_load's entry pc, stack budget and runtime budget *)
Variables (load_pc load_stack : Z) (load_fk : nat) (load_cr : Z) (load_lv : nat).

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation env_A := (env_A addr env cl_live cl_frames RT).
Local Notation rd_live := (GzReadContracts.rd_live bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation rd_after := (GzReadContracts.rd_after bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

(** gz_load(state, buf, len, &have) on an empty file.  The "D" form (as GzB/PGzavailB's [gz_avail_stmtAD], its
    caller): the caller's next_out / avail_out words [no] / [ao] (the z_stream's at + 24) are kept. *)
Definition gz_load_stmtB : Prop :=
  forall (g : G) (file Bf len H : Z) (j : list byte) (no ao : Z),
  0 <= len < 2 ^ 31 ->
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (spo : word)
         (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  env_A Σ c s m (owned (Some g)) spo tp lo ->
  rd_live g file s m a0 -> a1 = wz Bf -> a2 = wz len -> a3 = wz H ->
  wr_at bsegs m Bf len -> (exists p k, In (p, k) (owned (Some g)) /\ addr p <= Bf /\ Bf + len <= addr p + k) ->
  (0 < len -> acc bsegs m Bf len /\ rng_class RT Σ Bf len) ->
  rw_cells bsegs m (addr (g_self g) + GZ_OFF_STRM + 24) [C8 (wz no); C4 (wz ao)] ->
  rw_cells bsegs m H [CB 4 j] -> H mod 4 = 0 -> rt_sp0 RT Σ - STACK_WIN <= H -> H + 4 <= rt_ceil RT Σ ->
  bv_unsigned sp <= H -> H + 4 <= bv_unsigned spo ->
  lo <= bv_unsigned sp - load_stack -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + load_fk <= FRAMES_MAX)%nat -> load_cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat load_lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc load_pc m)) cf ->
  implMA bsegs node nstep obsF (gz_load gops gfuel g len) s
    (fun r s' cf' => exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
            ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     F' (ret_pc ra) fc' None m' (seg_rom bsegs)
            /\ frm0 fc'
            /\ env_A Σ' c s' m' (owned (Some (fst (fst r)))) spo tp lo
            /\ frame c s s' m m' spo ERRNO_IV
            /\ (forall x : word, bv_unsigned sp <= bv_unsigned x < bv_unsigned spo ->
                  outside [(H, H + 4)] (bv_unsigned x) -> m' x = m x)
            /\ r = (set_eof 1 (set_again 0 g), [], 0) /\ a0 = wz 0
            /\ rd_after file (Some (set_eof 1 (set_again 0 g))) s' m' /\ rw_cells bsegs m' H [C4 (wz 0)]
            /\ rw_cells bsegs m' (addr (g_self g) + GZ_OFF_STRM + 24) [C8 (wz no); C4 (wz ao)]
            /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m') cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - load_cr <= rt_credit RT Σ'
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + load_lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g)) (owned (Some (fst (fst r)))))
    cf.

End LoadStmtB.
