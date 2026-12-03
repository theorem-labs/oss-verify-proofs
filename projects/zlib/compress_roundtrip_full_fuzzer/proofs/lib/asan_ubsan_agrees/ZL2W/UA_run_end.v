(** * ZL2W.UA_run_end — G-W unit (ASan 1.3.1 image): run_end(r, finished) at        , 42 instructions
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      (          ,           ).  The plain image's run_end (U_run_end) plus ASan: the shadow offset is loaded into s2
      (kept across the calls), and the loads of r->cbuf / r->obuf are checked against their shadow granules; a
      poisoned granule calls the report function (       ).  Callees: deflateEnd        , inflateEnd        ,
      free        ; the failing checks              then abort.  Segments as in U_run_end. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageA RtKitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageA.rta_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzR psegs ].

(** the shadow offset as this image reads it *)
Definition rta_shadow_cells (m : mem) : Prop :=
  ro_cells psegs m rta_got_shadow [C8 (wz rta_shadow_dyn)] /\ ro_cells psegs m rta_shadow_dyn [C8 (wz SHB)].

Definition rta_run_end_ret1 : Z := (symaddr (Symbols.AsanUbsan.s_run_end + 0x44)%Z).
Definition rta_run_end_ret2 : Z := (symaddr (Symbols.AsanUbsan.s_run_end + 0x5c)%Z).
Definition rta_run_end_ret3 : Z := (symaddr (Symbols.AsanUbsan.s_run_end + 0x7c)%Z).
Definition rta_deflateEnd : Z := (symaddr (Symbols.AsanUbsan.s_deflateInit2_ + 0x848)%Z).
Definition rta_inflateEnd : Z := (symaddr (Symbols.AsanUbsan.s_inflate + 0x4490)%Z).

Definition rta_run_end_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> rta_shadow_dyn + 8 <= lo ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    rta_shadow_cells m ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz rta_run_end_ret1) (wz (bv_unsigned sp - 32)) gp tp t0 t1 t2 (wz R) a1 (wz (R + 8))
                               (wz rta_shadow_dyn) a2 a3 a4 a5 a6 a7 (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rta_deflateEnd) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra]
                 /\ stk psegs m' lo (bv_unsigned sp - 32)
                 /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rta_run_end_entry) fc None m (seg_rom psegs)).

Definition rta_run_end_s2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 fin a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R dret : Z),
    0 <= R -> R + 320 <= 2 ^ 64 ->
    - 2 ^ 31 <= dret < 2 ^ 31 ->
    (dret = 0 \/ (bv_unsigned fin = 0 /\ dret = -3)) ->
    evt psegs (fun ms' => exists a1' : word,
                 ms' = MS (mkR (wz rta_run_end_ret2) sp gp tp t0 t1 t2 (wz R) fin (wz (R + 120))
                               a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rta_inflateEnd) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) fin (wz dret) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rta_run_end_ret1) fc None m (seg_rom psegs)).

Definition rta_run_end_s3_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 fin a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 cbuf : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R : Z),
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 ->
    zshR psegs m (R + 232) 1 -> ro_cells psegs m (R + 232) [C8 cbuf] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists a1' : word,
                 ms' = MS (mkR (wz rta_run_end_ret3) sp gp tp t0 t1 t2 (wz R) fin cbuf
                               a1' a2 a3 a4 a5 a6 a7 (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rta_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) fin (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz rta_run_end_ret2) fc None m (seg_rom psegs)).

Definition rta_run_end_s4_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 fin a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x obuf : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) [C8 s2x; C8 s1x; C8 s0x; C8 rax] ->
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 ->
    zshR psegs m (R + 240) 1 -> ro_cells psegs m (R + 240) [C8 obuf] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists a1' : word,
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 32)) gp tp t0 t1 t2 s0x s1x obuf
                               a1' a2 a3 a4 a5 a6 a7 s2x s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rta_free) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 32))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) fin a0 a1 a2 a3 a4 a5 a6 a7 (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rta_run_end_ret3) fc None m (seg_rom psegs)).

Theorem rta_run_end_s1_proof : rta_run_end_s1_stmt.
Proof.
  unfold rta_run_end_s1_stmt, rta_run_end_entry, rta_run_end_ret1, rta_deflateEnd. intros until R.
  intros ST LO LOG HR0 HR1 [G1 G2] MI.
  unfold rta_got_shadow, rta_shadow_dyn in G1, G2, LOG. unfold rta_shadow_dyn.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 32%nat ST.
  do 12 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact ST|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

Theorem rta_run_end_s2_proof : rta_run_end_s2_stmt.
Proof.
  unfold rta_run_end_s2_stmt, rta_run_end_ret1, rta_run_end_ret2, rta_inflateEnd. intros until dret.
  intros HR0 HR1 HD K.
  destruct K as [K | [KF0 K]]; subst dret.
  - zstep. if_cases KF; zify_cond KF.
    + zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
      zstep. zstep. apply evt_done. eexists. reflexivity.
    + zstep. zstep. if_cases KB; zify_cond KB.
      * exfalso. lia.
      * zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
        zstep. zstep. apply evt_done. eexists. reflexivity.
  - zstep. if_cases KF; zify_cond KF; [exfalso; lia|].
    zstep. zstep. if_cases KB; zify_cond KB.
    + zstep. zstep. apply evt_done. eexists. reflexivity.
    + exfalso. lia.
Qed.

Theorem rta_run_end_s3_proof : rta_run_end_s3_stmt.
Proof.
  unfold rta_run_end_s3_stmt, rta_run_end_ret2, rta_run_end_ret3, rta_free. intros until R.
  intros HR0 HR1 HRA ZS CB MI.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. zstep. zstep. zstep. if_cases KS; zify_cond KS; [exfalso; lia|].
  zstep. zstep.
  apply evt_done. eexists. reflexivity.
Qed.

Theorem rta_run_end_s4_proof : rta_run_end_s4_stmt.
Proof.
  unfold rta_run_end_s4_stmt, rta_run_end_ret3, rta_free. intros until R.
  intros ST LO FR HR0 HR1 HRA ZS CO MI.
  zstep. zstep. zstep. zstep. zstep. if_cases KS; zify_cond KS; [exfalso; lia|].
  do 7 zstep.
  release_frame FR ST (bv_unsigned sp + 32).
  apply evt_done. eexists. split; [reflexivity | exact ST].
Qed.
