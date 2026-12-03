(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ASysUnmapS.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                                 (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                      (claim               ,                            row W1-leaf;           ; api r2         , ASan pin         , lps         ): the r2
   port of         D17b/AsanW/ASysUnmapS.v (md5                                 , replay-free by grep -c) at D17b/DUA/Tr2 (       path rule):            tools/
                 (no literal to map) +              (the imports at their r2 paths); no other change. *)
(* mmap-port (           W8's two syscall contracts, statements first): the ASan runtime's munmap and madvise
   wrappers as W8 (LargeMmapAllocator::Deallocate, through AsanMapUnmapCallback::OnUnmap) calls them.
   - UnmapOrDie(addr, size): internal_munmap, internal_iserror, DecreaseTotalMmap (mmap_limit_mb = 0, so no counter
     update). The model event is AMunmap addr size (large_dealloc), embedded as NMunmap with adec_munmap, which
     decodes both RgDone answers to 0 (r1: so the range is either unmapped or unchanged).
   - ReleaseMemoryPagesToOS(beg, end): the cached page size, then madvise(rup beg PG, rdn end PG - rup beg PG,
     MADV_DONTNEED) when that range holds a whole page (internal_madvise issues it for this advice whatever its GOT
     word says). The model is release_shadow's body, given the two shadow ends; the answer is ignored. r2: the node's
     decoder is AsanEmbed's adec_madvise (          aemb2: lps's two answers, ret-only or the zero-fill). The range is
     zero before the call (PoisonShadow just cleared it), so memory is unchanged whatever DONTNEED does to it.
     r3 (                 ,           fit): internal_madvise loads its GOT word (in RELRO), so rel_stmtA takes
     `arelro m`.
     r4 (                    , the release path after NodesA's DONTNEED step,           item 1): the advised pages
     leave the footprint, so rel_stmtA's continuation gets AFpKeep.fp_keep [(b, e)] RNG RNG' in place of fp_le.
   Statements only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode SysStep RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase ARep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_ammap AFpKeep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
Import ListNotations.
Import Exc.
Open Scope Z_scope.

Section ASysUnmapS. Context {rc : runConstT}.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** UnmapOrDie(addr, size)                                                                                          *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Definition A_UNMAPORDIE : Z := AddrAU.f__ZN11__sanitizer10UnmapOrDieEPvmb.
(** its frame (48); internal_munmap, internal_iserror and DecreaseTotalMmap are leaves *)
Definition UNM_STK : Z := 48.

(** a page-aligned range of the heap side, in the footprint, given to munmap: adec_munmap decodes both RgDone answers
    to 0, so the range either reads None after it (the range was one mapping) or is unchanged (it was not; lps answers
    RgDone false, with no effect); the frame and the range are all that changed, and the footprint did not shrink
    (fstepS's munmap clause). r1 (          /                  ): the disjunction in place of r0's None clause *)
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

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** ReleaseMemoryPagesToOS(beg, end)                                                                                *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Definition A_RELEASEPAGES : Z := AddrAU.f__ZN11__sanitizer22ReleaseMemoryPagesToOSEmm.
(** its frame (32); internal_madvise is a tail-called leaf *)
Definition REL_STK : Z := 32.

(** the page-aligned inside of [beg, end), when it holds a whole page, given back with MADV_DONTNEED; that range
    is zero and in the footprint; only the frame changes *)
Definition rel_stmtA : Prop :=
  forall RNG {R} (K : itree node (exc R)) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (beg en lo : Z),
  let b := rup beg PG in let e := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.rdn en PG in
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
