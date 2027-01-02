(** * MgU.GzI.GiEndWMU — inflateEnd on gzio_fuzzer's plain image at the cell level, window or not (H1d D3p, plain;
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
    [MgU/GzI/GiEndWMU, zlib 1.4:        2026-11-12.  GzI/GiEndW (union u5's 1.4 text) ported to minigzip's UBSan
     image MU by                       , the rules of        's                      (psegs -> usegs, MU's
     pcs and addresses, the image bound 0x42000, the MU stream relation GzI/IInstRU / IInstRUi for
     IInstRS / IInstRSi); hand edits for UBSan's checks are marked (* MU: *).]
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
             , 2026-11-02; gzio row 1 at alloc_forced_cfg)

    [GzI.GiEnd] walks inflateEnd for the light representation (inflate never ran, so no window).  Here the same
    walk is stated over only the cells inflateEnd reads and writes, so that any representation of the full state
    reads them out of its relation (H1d's D4 decides which one):
    - the z_stream's [state] / [zalloc] / [zfree] / [opaque] words at [S + 56 .. S + 88] ([gie_zcells]);
    - the state's [strm] and [mode] at [As] and its [window] at [As + 88] (zlib 1.4's layout; 72 at 1.3.1);
    and, inflateStateCheck passing (zalloc, zfree, state non-NULL, state->strm = strm, mode in HEAD .. SYNC):
    - [gie_to_freeW]: a window ([W <> 0]): to zfree(opaque, window), returning to 0x23ef4 (submission 5's
      [P.Z_iend.iend_to_free], its window arm);
    - [gie_to_free0]: no window: to zfree(opaque, state), returning to 0x23f0c (its NULL arm, [GiEndMU.gi_end_to_free]);
    - [gie_to_free2]: from 0x23ef4 to zfree(opaque, state), returning to 0x23f0c ([P.Z_iend.iend_to_free2]);
    - [gie_tailW]: from 0x23f0c, strm->state := NULL and return Z_OK, the store exact ([GiEndMU.gi_end_tail] forgets
      the private bytes; this keeps the other cells).

    [MgU/GzI/GiEndWMU:        , H-ubsan U5 (a) (ii), 2026-11-04.  GzI/GiEndW ported to minigzip's UBSan image MU
     by                      (psegs -> usegs, MU's pcs and addresses, the image bound 0x42000, pc-inflate's
     MU stream relation GzI/IInstRU / IInstRUi for IInstRS / IInstRSi); hand edits for UBSan's checks are
     marked (* MU: *).  NEW.] *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require Import GiKitMU GiReset2MU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** inflateEnd's return from its first zfree (the window), in gzio's link (= compress_fuzzer's, submission 5's
    [P.Z_iend.PC_IE_RET1]). *)
Definition PC_GIE_RET1 : Z := (symaddr (Symbols.Ubsan.s_inflateEnd + 0x78)%Z).

(** The z_stream's words inflateEnd reads: state, zalloc (zcalloc), zfree (zcfree), opaque. *)
Definition gie_zcells (As : Z) (opq : word) : list cell := [C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 opq].

(** A window: inflateStateCheck passes, then zfree(opaque, window). *)
Lemma gie_to_freeW : forall (S As W mode : Z) (opq : word) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
  rw_cells usegs m (S + 56) (gie_zcells As opq) ->
  rw_cells usegs m As [C8 (wz S); C4 (wz mode)] -> rw_cells usegs m (As + 88) [C8 (wz W)] ->
  0 < S -> S + 112 <= lo -> lo < 2^63 -> 0 < As -> As + 96 <= lo -> 16180 <= mode <= 16211 -> 0 < W < 2^63 ->
  S mod 8 = 0 -> As mod 8 = 0 -> (* MU *)
  mem_inv usegs m ->
  evt usegs (gie_at_free S lo PC_GIE_RET1 W ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GI_INFLATEEND) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZQ GA GW SP0 S1 LO63 As0 As1 RM W0 S8 A8 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gie_zcells, Z_ZCALLOC, Z_ZCFREE in ZQ.
  unfold GI_INFLATEEND. carve_frame 16%nat STK.
  (* MU: two alignment traps, after strm != NULL and after state != NULL *)
  do 3 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false.
  do 2 zs. br_true.
  do 4 zs. rewrite (swrap32_sub _ 16180) by (try reflexivity; lia). do 2 zs. br_false.
  do 4 zs.
  zs. br_false. do 3 zs. (* MU: the window is already in a1, zfree in a3 *)
  apply evt_done. unfold gie_at_free. do 15 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** No window: inflateStateCheck passes, then zfree(opaque, state). *)
Lemma gie_to_free0 : forall (S As mode : Z) (opq : word) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
  rw_cells usegs m (S + 56) (gie_zcells As opq) ->
  rw_cells usegs m As [C8 (wz S); C4 (wz mode)] -> rw_cells usegs m (As + 88) [C8 (wz 0)] ->
  0 < S -> S + 112 <= lo -> lo < 2^63 -> 0 < As -> As + 96 <= lo -> 16180 <= mode <= 16211 ->
  S mod 8 = 0 -> As mod 8 = 0 -> (* MU *)
  mem_inv usegs m ->
  evt usegs (gie_at_free S lo PC_GIE_RET2 As ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GI_INFLATEEND) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZQ GA GW SP0 S1 LO63 As0 As1 RM S8 A8 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gie_zcells, Z_ZCALLOC, Z_ZCFREE in ZQ.
  unfold GI_INFLATEEND. carve_frame 16%nat STK.
  (* MU: two alignment traps, after strm != NULL and after state != NULL *)
  do 3 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false.
  do 2 zs. br_true.
  do 4 zs. rewrite (swrap32_sub _ 16180) by (try reflexivity; lia). do 2 zs. br_false.
  do 4 zs.
  zs. br_true. do 5 zs. (* MU: the NULL arm reloads state and zfree *)
  apply evt_done. unfold gie_at_free. do 15 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** Back from the window's zfree: zfree(opaque, state). *)
Lemma gie_to_free2 : forall (S As : Z) (opq : word) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -16) [C8 s0; C8 ra] -> stk usegs m lo (bv_unsigned sp + -16) -> lo <= bv_unsigned sp - 32 -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
  rw_cells usegs m (S + 56) (gie_zcells As opq) ->
  0 < S -> S + 112 <= lo -> lo < 2^63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR (wz PC_GIE_RET2) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 (wz S) s1 a0 (wz As) a2 a3 a4 a5 a6 a7
                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz Z_ZCFREE) fc None m (seg_rom usegs))
    (MS (mkR (wz PC_GIE_RET1) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 (wz S) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GIE_RET1) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 LO2 ZQ SP0 S1 LO63 MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gie_zcells, Z_ZCALLOC, Z_ZCFREE in ZQ.
  unfold PC_GIE_RET1. do 6 zs.
  apply evt_done. do 14 eexists. reflexivity.
Qed.

(** Back from the state's zfree: strm->state := NULL, return Z_OK; only the stack and the state word change. *)
Lemma gie_tailW : forall (S As : Z) (opq : word) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -16) [C8 s0; C8 ra] -> stk usegs m lo (bv_unsigned sp + -16) -> lo <= bv_unsigned sp - 32 -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
  rw_cells usegs m (S + 56) (gie_zcells As opq) ->
  0 < S -> S + 112 <= lo -> lo < 2^63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp); (S + 56, S + 64)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
               /\ stk usegs m' lo (bv_unsigned sp)
               /\ rw_cells usegs m' (S + 56) (gie_zcells 0 opq))
    (MS (mkR (wz PC_GIE_RET2) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 (wz S) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GIE_RET2) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 LO2 ZQ SP0 S63 LO63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S + 56, S + 64)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gie_zcells, Z_ZCALLOC, Z_ZCFREE in ZQ.
  unfold PC_GIE_RET2. do 5 zs.
  release_frame FR STK (bv_unsigned sp).
  zs.
  apply evt_done. do 15 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
  split; [exact STK|].
  unfold gie_zcells, Z_ZCALLOC, Z_ZCFREE. exact ZQ.
Qed.
