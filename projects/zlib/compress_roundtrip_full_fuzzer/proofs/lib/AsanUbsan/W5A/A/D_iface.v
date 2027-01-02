(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/D_iface.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta 4081b17eb71b5a527b2a98140c16c059 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec Asan.Lib.ImageA ubsan_halts.Lib.Nodes Asan.Lib.RzCPS Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition e_open : Z := (symaddr Symbols.Asan.s_open).
Definition e_close : Z := (symaddr Symbols.Asan.s_close).
Definition e_exit : Z := (symaddr Symbols.Asan.s_exit).

Definition SSP_GUARD : Z := (symaddr Symbols.Asan.s___stack_chk_guard).
Definition GOT_SSP : Z := (symaddr (Symbols.Asan.Sec.s_got + 0xcf0)%Z).

(*         (as         , P6): a read-only open of /dev/null or /dev/urandom also unpins the descriptor's stat
   pin ([with_fd_unpinned], NodesA's [open_mdl]); the runtime's model part must not read the pins. *)
Definition art_unpin (RT : rt_sig) : Prop :=
  forall Σ mo n, ARTM RT Σ mo -> ARTM RT Σ (with_fd_unpinned n mo).

Section DIface.
Variable RT : rt_sig.

Variable XENV : mem -> Prop.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.

Definition ssp_cells (m : mem) : Prop :=
  exists g : word, ro_cells asegs m GOT_SSP [C8 (Z_to_bv 64 SSP_GUARD)] /\ ro_cells asegs m SSP_GUARD [C8 g].

Definition musl_after (Σ : rts RT) (sp lo : Z) (W : list (Z * Z)) (m m' : mem) : Prop :=
  ART RT Σ m' /\ mem_inv asegs m' /\ wmono asegs m m' /\ stk asegs m' lo sp /\ munch ((sp - 128, sp) :: W) m m'.

(*         (               item (a), as mgz-afw1 /         ): the          open resolves the name from the
   process's cwd, so the open contracts hold the model's descriptors and tree (PMfd, unchanged) AND its cwd. *)
Definition PMfdc (F0 : list (word * FdEntry)) (fs0 : Fs) (cwd0 : Fs.path) : Model -> Prop :=
  fun mo => PMfd F0 fs0 mo /\ m_cwd mo = cwd0.

Lemma PMfdc_mat_stable : forall F0 fs0 cwd0, mat_stable (PMfdc F0 fs0 cwd0).
Proof.
  intros F0 fs0 cwd0 mo mo' Hs [HP Hc]. split.
  - exact (mat_stable_obs (fun fds fs' _ _ _ => fds = F0 /\ fs' = fs0) mo mo' Hs HP).
  - rewrite <- Hc. revert Hs. intros ->. destruct mo as [fd [maps lazy mat] io fsy proc lim tm]. reflexivity.
Qed.

Definition open_contract : Prop :=
  forall (Σ : rts RT) F0 fs0 cwd0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (path : Z) (s : list byte) (lo : Z) ent,
  a0 = Z_to_bv 64 path -> a1 = Z_to_bv 64 0 ->
  bytes_at asegs m path (s ++ [Z_to_bv 8 0]) -> ~ In (Z_to_bv 8 0) s ->
  path_has_slash s = false -> path_eqb s dotdot_path = false ->
  open_ent s cwd0 fs0 = Some ent -> fd_lookup F0 (alloc_fd F0) = None ->
  stk asegs m lo (bv_unsigned sp) -> lo + 128 <= bv_unsigned sp -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  rw_cells asegs m (errno_cell tp) [C4 (Z_to_bv 64 0)] \/ (exists v, rw_cells asegs m (errno_cell tp) [C4 v]) ->
  ssp_cells m -> ART RT Σ m -> mem_inv asegs m ->
  tp = Z_to_bv 64 0x5f9a50 -> (path + Z.of_nat (length s) + 1 <= lo \/ bv_unsigned sp <= path) ->
  cps2 asegs (ASTA RT Σ (PMfdc F0 fs0 cwd0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                     s10 s11 t3 t4 t5 t6 F fc e_open m)))
    (fun c => exists (e : Z) m', 1 <= e <= 4095 /\
        ASTA RT Σ (PMfdc F0 fs0 cwd0) (fun ms => ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (-1)) m' ms
           /\ musl_after Σ (bv_unsigned sp) lo [(errno_cell tp, errno_cell tp + 4)] m m'
           /\ rw_cells asegs m' (errno_cell tp) [C4 (Z_to_bv 64 e)]) c)
    (fun c => exists m',
        ASTA RT Σ (PMfdc (fd_insert F0 (alloc_fd F0) ent) fs0 cwd0)
           (fun ms => ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (alloc_fd F0) m' ms
              /\ musl_after Σ (bv_unsigned sp) lo [] m m') c).
Definition open_refused_contract : Prop :=
  forall (Σ : rts RT) F0 fs0 cwd0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (path : Z) (s : list byte) (lo : Z),
  a0 = Z_to_bv 64 path -> a1 = Z_to_bv 64 0 ->
  bytes_at asegs m path (s ++ [Z_to_bv 8 0]) -> ~ In (Z_to_bv 8 0) s ->
  path_has_slash s = false -> path_eqb s dotdot_path = false -> open_ent s cwd0 fs0 = None ->
  open_modeled s cwd0 fs0 -> fd_lookup F0 (alloc_fd F0) = None ->
  stk asegs m lo (bv_unsigned sp) -> lo + 128 <= bv_unsigned sp -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  (exists v, rw_cells asegs m (errno_cell tp) [C4 v]) ->
  ssp_cells m -> ART RT Σ m -> mem_inv asegs m ->
  tp = Z_to_bv 64 0x5f9a50 -> (path + Z.of_nat (length s) + 1 <= lo \/ bv_unsigned sp <= path) ->
  cps asegs (ASTA RT Σ (PMfdc F0 fs0 cwd0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                    s10 s11 t3 t4 t5 t6 F fc e_open m)))
    (fun c => exists (e : Z) m', 1 <= e <= 4095 /\
        ASTA RT Σ (PMfdc F0 fs0 cwd0) (fun ms => ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (-1)) m' ms
           /\ musl_after Σ (bv_unsigned sp) lo [(errno_cell tp, errno_cell tp + 4)] m m'
           /\ rw_cells asegs m' (errno_cell tp) [C4 (Z_to_bv 64 e)]) c).

Definition close_contract : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (fd lo : Z),
  a0 = Z_to_bv 64 fd -> 3 <= fd < 2^31 -> fd_lookup F0 (Z_to_bv 64 fd) <> None ->
  stk asegs m lo (bv_unsigned sp) -> lo + 128 <= bv_unsigned sp -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  ART RT Σ m -> mem_inv asegs m ->
  cps asegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                    s10 s11 t3 t4 t5 t6 F fc e_close m)))
    (fun c => exists m', ASTA RT Σ (PMfd (fd_remove F0 (Z_to_bv 64 fd)) fs0)
        (fun ms => ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 0) m' ms
           /\ musl_after Σ (bv_unsigned sp) lo [] m m') c).

Definition EXITc (fs0 : Fs) (code : Z) (c : config) : Prop :=
  exists A Pm PM, AST SEGTOP_A A Pm PM c
    /\ (forall ms, Pm ms -> (ms_svc_pending ms = Some (Z_to_bv 64 93) \/ ms_svc_pending ms = Some (Z_to_bv 64 94))
                            /\ areg ms 10 = Z_to_bv 64 code)
    /\ (forall mo, PM mo -> m_fs mo = fs0).

Definition exit_contract : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (so : stdout_st) (code lo : Z),
  a0 = Z_to_bv 64 code -> 0 <= code < 256 -> tp = Z_to_bv 64 0x5f9a50 ->
  (so = stdout_init \/ exists k, (k < 500)%nat /\ so = so_lines k) ->
  fd_lookup F0 (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1)) ->
  OUT_rep so m -> ERR_rep m -> XENV m ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> io_ssp m ->
  cpsE asegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                     s10 s11 t3 t4 t5 t6 F fc e_exit m)))
    (evw 1 (so_buf so)) (EXITc fs0 code).

End DIface.
