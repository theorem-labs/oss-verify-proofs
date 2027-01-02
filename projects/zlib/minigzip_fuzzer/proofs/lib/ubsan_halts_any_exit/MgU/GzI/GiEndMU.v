(** * MgU.GzI.GiEndMU — inflateEnd, for a stream inflateInit2(strm, 31) set up and inflate never ran on on minigzip's UBSan image MU (       , H-ubsan U5 (a) (ii), 2026-11-04)
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)

    rme's u2t GzU/UGiEnd (the same function on gzio's patched UBSan image GU) relocated to MU.  MU's code is GU's
    instruction for instruction (       's                     ), so only addresses move (rme's
    u2/reloc/map-gu-mu.r3; MgU/GzI/GiKitMU holds MU's pcs).  The original header, with GU's addresses:

    GzU.UGiEnd — U5: inflateEnd on gzio's patched UBSan image, for a stream inflateInit2(strm, 31) set up and
        inflate never ran on (GzI/GiEnd at [usegs])

        inflateEnd (0x1c3c4, 43 instructions, byte-identical to compress_fuzzer's on its UBSan link) on the light inflate
        representation of GzI/GiEnd ([gi_repG usegs] with the UBSan link's zcalloc / zcfree): [gi_end_to_free] (the
        checks, up to zfree of the state: the window is NULL) and [gi_end_tail] (strm->state = NULL, Z_OK).  The UBSan
        build checks the stream's and the state's alignment, so [S mod 8 = 0] and [As mod 8 = 0] are premises.
    NEW. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require Import GiKitMU GiReset2MU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require GiEnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** The z_stream's private 64 bytes after inflateInit2(strm, 31), with the UBSan link's zcalloc / zcfree
    (GzI/GiEnd's [gi_privG]). *)
Definition gi_priv (As : Z) (jdt jrs : list byte) : list cell := GiEnd.gi_privG Z_ZCALLOC Z_ZCFREE As jdt jrs.

(** (* MU: *) GzI/GiEnd's image-free definitions, and its two image instances at MU ([usegs], MU's zcalloc /
    zcfree), so that the MU ports of GiEnd's consumers read them here. *)
Notation gi_privG := GiEnd.gi_privG.
Notation gi_stateG := GiEnd.gi_stateG.
Notation gi_repG := GiEnd.gi_repG.
Notation ireset_post31s := GiEnd.ireset_post31s.
Definition gi_state (m : mem) (S As : Z) : Prop := gi_stateG usegs m S As.
Definition gi_rep (m : mem) (S As : Z) : Prop := gi_repG usegs Z_ZCALLOC Z_ZCFREE m S As.

Lemma ireset_post31_split : forall m S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140,
  rw_cells usegs m As (ireset_post31 S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140) ->
  rw_cells usegs m As (GiEnd.ireset_post31s S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140).
Proof.
  intros m S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 H. eapply gi_cells_recast; [exact H| |].
  - unfold GiEnd.ireset_post31s. cbn [cells_wf cell_wf]. repeat split.
  - unfold GiEnd.ireset_post31s, GiReset2.ireset_post31. cbn [cells_bytes cbytes]. rewrite gi_le8_mode_last.
    rewrite <- !app_assoc. reflexivity.
Qed.

Lemma gi_end_to_free : forall (S As : Z) (jdt jrs : list byte) (v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 : word) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
  rw_cells usegs m (S + 48) (gi_priv As jdt jrs) ->
  rw_cells usegs m As (ireset_post31 S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140) ->
  0 < S -> S + 112 <= lo -> lo < 2^63 -> 0 < As -> As + 7176 <= lo -> (S + 112 <= As \/ As + 7176 <= S) ->
  S mod 8 = 0 -> As mod 8 = 0 ->
  mem_inv usegs m ->
  evt usegs (gie_at_free S lo PC_GIE_RET2 As ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GI_INFLATEEND) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZQ GA SPS S63 LO63 As0 As1 SA S8 A8 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gi_priv, GiEnd.gi_privG, Z_ZCALLOC, Z_ZCFREE in ZQ. apply ireset_post31_split in GA. unfold GiEnd.ireset_post31s in GA.
  unfold GI_INFLATEEND. carve_frame 16%nat STK.
  (* strm != NULL, strm aligned, zalloc, zfree, state != NULL, state aligned, state->strm == strm *)
  do 3 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false.
  do 2 zs. br_true.
  (* mode in range *)
  do 4 zs. try (rewrite (swrap32_sub _ 16180) by (try reflexivity; lia)). do 2 zs. br_false.
  (* the frame, the window is NULL, zfree(opaque, state) *)
  do 4 zs.
  zs. br_true. do 5 zs.
  apply evt_done. unfold gie_at_free. do 15 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gi_end_tail : forall (S As : Z) (jdt jrs : list byte) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -16) [C8 s0; C8 ra] -> stk usegs m lo (bv_unsigned sp + -16) -> lo <= bv_unsigned sp - 32 -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
  rw_cells usegs m (S + 48) (gi_priv As jdt jrs) ->
  0 < S -> S + 112 <= lo -> lo < 2^63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp); (S + 48, S + 112)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp)
               /\ exists j, rw_cells usegs m' (S + 48) [CB 64 j])
    (MS (mkR (wz PC_GIE_RET2) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 (wz S) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GIE_RET2) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 LO2 ZQ SPS S63 LO63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S + 48, S + 112)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gi_priv, GiEnd.gi_privG, Z_ZCALLOC, Z_ZCFREE in ZQ.
  unfold PC_GIE_RET2. do 5 zs.
  release_frame FR STK (bv_unsigned sp).
  zs.
  apply evt_done. do 15 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  destruct (rw_cells_forget usegs _ _ _ ZQ) as (j & Hj). exists j. exact Hj.
Qed.
