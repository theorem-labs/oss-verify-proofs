(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Frame RunConst AddrEval InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA StackA LayoutA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a RtCellsA AsanCalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA A_flag ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A34_forget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CloseScanA.
Section Clear.
  Context {rc : runConstT}.
  Variables (RNG : footprint) (Q : machine_state -> Prop) (m : mem) (FR : bvmap 5 word) (fc : bv 32).
  Variables (V i p n : Z).
  Variables (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s5 s7 s8 s9 s10 t3 t4 t5 t6 other : word).
  Let B := V+24*i+192.
  Let dst := V+24*i+200.
  Let base := V+24*i.
  Let sh := shadow_of V + (24+3*i).
  Let call_at (pc:Z) a3 a4 a5 a6 a7 (mk : mem) := MS
    (mkR (wz pc) sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz 0) (wz 16) a3 a4 a5 a6 a7
         s2 s3 (wz V) s5 (wz p) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
    FR (wz AddrAS.f___asan_memset) fc None mk (seg_rom psegsAS).

  Let call_state := call_at CloseScanA.done (wz (16-i)) (wz 5) (wz sh) (wz 0) other.
  Lemma store :
    0 <= i < 16 -> V mod 8 = 0 -> amem_rng V VSIZE ->
    rw_cells psegsAS m B (hcell (5,p,n)) -> mem_inv psegsAS m -> shz0 psegsAS m V VSIZE ->
    rng RNG V VSIZE -> rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
    (forall mk, munch [(B,B+4)] m mk -> wmono psegsAS m mk -> mem_inv psegsAS mk ->
      rw_cells psegsAS mk B (hcell (0,p,n)) -> evtF psegsAS RNG Q (call_state mk)) ->
    evtF psegsAS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz B) (wz p) (wz (16-i)) (wz 5) (wz sh) (wz 0) other
           s2 s3 (wz V) s5 (wz p) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
           FR (wz CloseScanA.hit) fc None m (seg_rom psegsAS)).
  Proof.
    intros IR AL VR VE MI SZ FV FS K. unfold B, dst, base, sh, call_state, call_at in *.
    unfold CloseScanA.hit. unfold hcell in VE. unfold VSIZE in FV.
    assert (VL : 0 <= V /\ V+648 <= 2^47) by (unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in VR; lia).
    assert (SR : 0 <= shadow_of V /\ shadow_of V+81 <= 2^64)
      by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
    unfold shz0 in SZ. rewrite (forget34_shadow_len V AL) in FS, SZ. change (Z.of_nat 81) with 81 in FS.
    shz_rd SZ (24+3*i). zstep. zstep. if_true. clear SZ.
    pose proof (munch_refl [(V+24*i+192,V+24*i+192+4)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    replace (V+24*i+200+-8) with (V+24*i+192) by ring. do 4 zstep. eapply K; eassumption.
  Qed.

End Clear.
