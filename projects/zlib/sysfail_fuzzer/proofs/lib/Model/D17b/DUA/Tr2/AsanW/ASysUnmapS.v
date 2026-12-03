(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode SysStep RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require Import AImg AProto ABase ARep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require F_ammap AFpKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
Import ListNotations.
Import Exc.
Open Scope Z_scope.

Section ASysUnmapS. Context {rc : runConstT}.

 
 
 

Definition A_UNMAPORDIE : Z := AddrA.f__ZN11__sanitizer10UnmapOrDieEPvmb.
 
Definition UNM_STK : Z := 48.



Definition unm_stmtA : Prop :=
  forall RNG {R} (K : Z -> itree node (exc R)) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (addr size lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - UNM_STK ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 0 ->
  addr mod 4096 = 0 -> size mod 4096 = 0 -> 0 < size -> AIMG_HI <= addr -> addr + size <= ATOP ->
  F_ammap.rmap_cells m ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG addr size ->
  (forall RNG' (m' : amem) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      fp_le RNG RNG' ->
      munch [(bv_unsigned sp - UNM_STK, bv_unsigned sp); (addr, addr + size)] m m' ->
      ((forall x, addr <= x < addr + size -> m' (wa x) = None) \/
       (forall x, addr <= x < addr + size -> m' (wa x) = m (wa x))) ->
      mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) -> F_ammap.rmap_cells m' ->
      implS asegs RNG' (K 0) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom asegs))) ->
  implS asegs RNG (ebind (enode (NMunmap addr size) (adec_munmap addr size)) K) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 A_UNMAPORDIE) fc None m (seg_rom asegs)).

 
 
 

Definition A_RELEASEPAGES : Z := AddrA.f__ZN11__sanitizer22ReleaseMemoryPagesToOSEmm.
 
Definition REL_STK : Z := 32.



Definition rel_stmtA : Prop :=
  forall RNG {R} (K : itree node (exc R)) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (beg en lo : Z),
  let b := rup beg PG in let e := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.rdn en PG in
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - REL_STK ->
  mem_inv asegs m -> arelro m ->
  a0 = Z_to_bv 64 beg -> a1 = Z_to_bv 64 en -> 0 <= beg <= en -> en + PG < 2^63 ->
  F_ammap.rmap_cells m ->
  (b < e -> azero m b (e - b) /\ rng RNG b (e - b)) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  (forall RNG' (m' : amem) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      AFpKeep.fp_keep [(b, e)] RNG RNG' ->
      munch [(bv_unsigned sp - REL_STK, bv_unsigned sp)] m m' -> wmono asegs m m' ->
      mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
      implS asegs RNG' K (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom asegs))) ->
  implS asegs RNG (if b <? e then ebind (enode (NMadvise b (e - b) MADV_DONTNEED) (adec_madvise b (e - b))) (fun _ => K)
                        else K)
        (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 A_RELEASEPAGES) fc None m (seg_rom asegs)).

End ASysUnmapS.
