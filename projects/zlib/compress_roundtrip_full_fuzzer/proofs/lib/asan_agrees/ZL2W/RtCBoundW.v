(*                              (a16 red l.58): the walk over 1.4's compressBound (       , 11 steps: the saturating
   sltu / neg / or after the sum); statement unchanged. *)
(** * ZL2W.RtCBoundW — compressBound (       ) at the round-trip ASan image, WIDE (            ,           ;          
      FUZZJ (A1), the bound wrapper's source).  NEW.
    W5A/A/Z_cboundA.compressBound_proofA gives the result only for 1 <= n <= ZH_MAX (2^20); the K spec
    (RtM2DefsJK.rta_bound_specJK) asks 0 <= n <= 2^28.  The code is the same 8 instructions: this is that walk with the
    result stated as the formula, for 0 <= n <= 2^28, and the memory unchanged.  (ZRepro.zr_compress_bound_agrees then
    equates the formula with the model's bound.) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface Deflate ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).

(** zlib's compressBound formula *)
Definition cbound_f (n : Z) : Z := n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13.

Definition compressBound_stmtW : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (n : Z),
  0 <= n <= 2 ^ 28 -> a0 = wz n -> mem_inv RtImageA.rta_psegs m ->
  evt RtImageA.rta_psegs
    (fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
       ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (ret_pc ra) fc None m (seg_rom RtImageA.rta_psegs)
       /\ a0' = wz (cbound_f n))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz e_compressBound) fc None m (seg_rom RtImageA.rta_psegs)).

Theorem compressBound_proofW : compressBound_stmtW.
Proof.
  unfold compressBound_stmtW. intros until n. intros Hn -> MI. unfold e_compressBound.
  do 11 zstep.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  (* zlib 1.4: sltu / neg / or answer -1 on a wrapped sum; for n <= 2^28 the sum does not wrap *)
  unfold cbound_f.
  assert (S12 : 0 <= n ≫ 12) by (apply Z.shiftr_nonneg; lia).
  assert (S14 : 0 <= n ≫ 14) by (apply Z.shiftr_nonneg; lia).
  assert (S25 : 0 <= n ≫ 25) by (apply Z.shiftr_nonneg; lia).
  assert (SB : n <= n + n ≫ 12 + (n ≫ 14 + n ≫ 25) + 13 < 18446744073709551616).
  { rewrite !Z.shiftr_div_pow2 by lia. cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. lia. }
  rewrite (Z.mod_small (n + n ≫ 12 + (n ≫ 14 + n ≫ 25) + 13)) by lia.
  replace (n + n ≫ 12 + (n ≫ 14 + n ≫ 25) + 13 <? n) with false by (symmetry; apply Z.ltb_ge; lia).
  change (0 + - Z.b2z false) with 0. rewrite Z.mod_0_l by lia. rewrite Z.lor_0_l.
  f_equal. ring.
Qed.
