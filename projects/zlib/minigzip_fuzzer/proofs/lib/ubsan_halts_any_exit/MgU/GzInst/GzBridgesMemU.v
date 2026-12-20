(** * GzInst.GzBridgesMem — memset's and memcpy's callee contracts on the instance (port-small, 2026-10-20).
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
(*         (TL 06:37Z item 3, 2026-11-04): ported to minigzip's UBSan image MU by                    usegs,
   gzio_callee_pc_u,        's MgU twins of the image-bound modules, GzU's UCallees / UGzLibP cspecs.  NEW. *)

    [br_memset]: GzP/GzZero's [memset_cspec] (pc-deflate's), from submission 5's [P.F_memset.memset_callZ] (musl's
    memset at gzio 0x2ab2c).  [br_memcpy]: GzP/GzWriteP's [memcpy_cspec], from [P.F_memcpy.memcpy_spec] (musl's
    memcpy at gzio 0x2a728).  Each writes a run inside an owned block, so [genv] and [gframe] carry over by GzEnv's
    [law_own_write], and the rest of the block and the other owned blocks are kept (mallocng's blocks are apart:
    GzMem's [heap_apart]). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling SysStep Nodes ITree Exec Decode Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_memset F_memcpy.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzZero GzWriteP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require UCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv GzMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cstk : gz_callee -> Z.

Lemma br_memset : UCallees.memset_cspec cstk gaddr genv gframe.
Proof.
  intros O1 O2 q n k cc bs Hk Hc Lbs ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 F fc m c s lo Henv (-> & -> & -> & Hq0 & Hqn & U) Hlo Hsp Hfc.
  pose proof Henv as (HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
  change (gzio_callee_pc_u CMemset) with (symaddr Symbols.Ubsan.s_memset).
  apply implM_ret.
  pose proof (rw_cells_of_u8arr usegs m (gaddr q) bs U) as DST.
  replace (length bs) with (Z.to_nat k) in DST by lia.
  eapply evt_mono; [exact (F_memset.memset_callZ ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                             s10 s11 t3 t4 t5 t6 F fc m (gaddr q) cc k bs DST MI ltac:(lia) ltac:(lia) ltac:(lia)
                             ltac:(lia))|].
  intros ms1 (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & RW).
  (* q's block, and the other blocks apart from it *)
  assert (Hin : In (gaddr q, gaddr q + n) (fp_of gaddr (O1 ++ (q, n) :: O2))).
  { unfold fp_of. rewrite map_app. apply in_or_app. right. left. reflexivity. }
  set (LB' := (fst q, gaddr q, n) :: (oblocks (O1 ++ O2) ++ cl_LB c)).
  assert (HP1 : RMalloc_iface.RHEAP (gs_p s) LB' m) by (eapply RHEAP_perm; [exact HP | apply oblocks_middle]).
  assert (APART : Forall (fun iv => snd iv <= gaddr q \/ gaddr q + k <= fst iv) (fp_of gaddr (O1 ++ O2))).
  { apply Forall_forall. intros iv Hiv. destruct (fp_of_oblocks _ iv Hiv) as (b & Hb & ->). cbn [fst snd].
    pose proof (heap_apart _ _ _ _ HP1 b ltac:(apply in_or_app; left; exact Hb)) as AP.
    cbn [blk_addr blk_size fst snd] in AP. lia. }
  (* the block's first k bytes are inside what the gz layer owns *)
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of gaddr (O1 ++ (q, n) :: O2)) m m').
  { eapply munch_weaken; [| exact MU]. intros x [_ Ho].
    pose proof (outside_mem _ _ _ x Hin Ho) as NI. split; [lia | exact I]. }
  destruct (g_own_write c s m m' (O1 ++ (q, n) :: O2) sp tp lo Henv MU' WM MI') as [Henv' Hfr].
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split.
  - apply (munch_keeps usegs [(gaddr q, gaddr q + k)] _ m m' MU WM).
    apply outside_one_of. constructor; [cbn [fst snd]; lia | exact APART].
  - split; [reflexivity|].
    apply (u8arr_of_rw_cells usegs m' (gaddr q) (Z.to_nat k)).
    unfold zrep, gz_bytes. rewrite map_repeat. rewrite Z.mod_small in RW by lia. exact RW.
Qed.

Lemma br_memcpy : UCallees.memcpy_cspec cstk gaddr genv gframe.
Proof.
  intros O1 O2 q n off S bs old Hoff Hn Lold ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
    s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Henv (-> & -> & -> & Hq0 & Hqn & U & SRC & SEP) Hlo Hsp Hfc.
  pose proof Henv as (HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
  change (gzio_callee_pc_u CMemcpy) with (symaddr Symbols.Ubsan.s_memcpy).
  apply implM_ret.
  assert (Lb : length (gz_bytes bs) = Z.to_nat (zlen bs)) by (unfold gz_bytes, zlen; rewrite length_map; lia).
  pose proof (rw_cells_of_u8arr usegs m (gaddr q + off) old U) as DST.
  replace (length old) with (Z.to_nat (zlen bs)) in DST by lia.
  pose proof (bytes_at_bound _ _ _ _ SRC) as SB. rewrite Lb in SB.
  assert (ZB : 0 <= zlen bs) by (unfold zlen; lia).
  (* the source as memcpy reads it: an empty source may sit at 2^64 *)
  assert (SRC' : bytes_at usegs m (bv_unsigned (wz S)) (gz_bytes bs)).
  { destruct (Z.eq_dec (zlen bs) 0) as [Z0|NZ].
    - destruct bs as [|b0 bs']; [| unfold zlen in Z0; cbn [length] in Z0; lia].
      apply bytes_at_nil. pose proof (bv_unsigned_in_range 64 (wz S)) as R. unfold bv_modulus in R.
      change (Z.of_N 64) with 64 in R. lia.
    - rewrite unsigned_lit by lia. exact SRC. }
  assert (SEP' : bv_unsigned (wz S) + bv_unsigned (wz (zlen bs)) <= bv_unsigned (wz (gaddr q + off))
                 \/ bv_unsigned (wz (gaddr q + off)) + bv_unsigned (wz (zlen bs)) <= bv_unsigned (wz S)).
  { rewrite (unsigned_lit (zlen bs)), (unsigned_lit (gaddr q + off)) by lia.
    destruct (Z.eq_dec (zlen bs) 0) as [Z0|NZ].
    - pose proof (bv_unsigned_in_range 64 (wz S)) as R. unfold bv_modulus in R.
      change (Z.of_N 64) with 64 in R. lia.
    - rewrite unsigned_lit by lia. exact SEP. }
  eapply evt_mono.
  { apply (F_memcpy.memcpy_spec ra sp gp tp t0 t1 t2 s0 s1 (wz (gaddr q + off)) (wz S) (wz (zlen bs)) a3 a4 a5 a6
             a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m (gz_bytes bs) old);
      [ exact SRC' | rewrite unsigned_lit by lia; exact Lb | rewrite !unsigned_lit by lia; exact DST
      | exact SEP' | exact MI ]. }
  intros ms1 (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & RW & _).
  rewrite !unsigned_lit in MU, RW by lia.
  (* q's block, and the other blocks apart from it *)
  assert (Hin : In (gaddr q, gaddr q + n) (fp_of gaddr (O1 ++ (q, n) :: O2))).
  { unfold fp_of. rewrite map_app. apply in_or_app. right. left. reflexivity. }
  set (LB' := (fst q, gaddr q, n) :: (oblocks (O1 ++ O2) ++ cl_LB c)).
  assert (HP1 : RMalloc_iface.RHEAP (gs_p s) LB' m) by (eapply RHEAP_perm; [exact HP | apply oblocks_middle]).
  assert (APART : Forall (fun iv => snd iv <= (gaddr q + off) \/ (gaddr q + off) + zlen bs <= fst iv) (fp_of gaddr (O1 ++ O2))).
  { apply Forall_forall. intros iv Hiv. destruct (fp_of_oblocks _ iv Hiv) as (b & Hb & ->). cbn [fst snd].
    pose proof (heap_apart _ _ _ _ HP1 b ltac:(apply in_or_app; left; exact Hb)) as AP.
    cbn [blk_addr blk_size fst snd] in AP. lia. }
  (* the copied bytes are inside what the gz layer owns *)
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of gaddr (O1 ++ (q, n) :: O2)) m m').
  { eapply munch_weaken; [| exact MU]. intros x [_ Ho].
    pose proof (outside_mem _ _ _ x Hin Ho) as NI. split; [lia | exact I]. }
  destruct (g_own_write c s m m' (O1 ++ (q, n) :: O2) sp tp lo Henv MU' WM MI') as [Henv' Hfr].
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split.
  - apply (munch_keeps usegs [((gaddr q + off), (gaddr q + off) + zlen bs)] _ m m' MU WM).
    apply outside_one_of. constructor; [cbn [fst snd]; lia|].
    constructor; [cbn [fst snd]; lia | exact APART].
  - split; [reflexivity|]. apply (u8arr_of_rw_cells usegs m' (gaddr q + off) (Z.to_nat (zlen bs))). exact RW.
Qed.

End WithCeiling.
