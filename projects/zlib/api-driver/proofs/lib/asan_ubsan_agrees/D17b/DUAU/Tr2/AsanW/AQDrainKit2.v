(*                      (                  helper, owner          ;                   , the AInstanceF chain): D17b/DUAU/Tr2/AsanW/AQDrainKit2.v =
   relabel_au r14 (                 , TOOLS         ) of the PLACED DUA r2 text                                  md5
                                     paths D17b.DUA.Tr2 -> D17b.DUAU.Tr2, AddrA -> AddrAU by name. REVIEW decisions: REVIEW-DEC: values, kept: 1048576 (the node region's length), 65536 (a 64 KiB length; its image-low uses are AddrAU.img_lo, fix 3), 262144 / 262143 (the 2^18 mapping granularity and its mask).
   Hand fixes: none.
   The walks are kernel-checked against the AU image by the cold build. The DUA text's own header follows. *)
(*                         (                              ; W4-freechain, handed over by                    ): D17b/DUA/Tr2/AsanW/AQDrainKit2.v, the r2 port of         D17b/AsanW/AQDrainKit2.v (md5                                 , 0 replay lines) by           's relabel_a1 + repath_a1 + declines_a1. By hand: the internal allocator placeholder's SIZE, relabelled as a code address (UnwindSlow + 0x188), written (addr! (AddrAU.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16)) = AQConst.AIA_SIZE, 2 times (                                     ); 1048576 is al_nodes' span, a size, kept. Statements otherwise as          *)
(* reloc14 5c57bcf0e23cb9de69595f448689eb2e *)
(* mmap-port (Q, store_rec): the pieces the generalised store theorems (store_*_gen) share. After __asan_free's walk,
   whether Drain returned (free_fast_post) or took the recycle mutex and jumps to Recycle (free_torec_post), the memory
   effect is the same except the recycle mutex byte [mb]: free_mem_post. The heap representation the store theorems
   rebuild from it is AHEAP_mb: AREP with its quarantine hole off, and the quarantine beside it at (mb, bound B). At
   (0, qnum) it gives the instance's AHEAP_P back. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr ITree Nodes Decode InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*               addr! for the hand-named leftovers *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase ABytes AQConst ADepot_iface ARep ARepQ ALayout AHeapP AKit ARecycleS AQDrainKit F_afree_tail F_afree_icpt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

(** F_afree_tail.dk_post with the recycle mutex byte [mb] (dk_post is it at 0) *)
Definition dk_post_mb (mb : Z) (g : gqd) (nb' fst' lst' qb' : Z) (m' : amem) : Prop :=
     rw_cells asegs m' (AddrAU.d__ZN6__asanL8instanceE + 0x370) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 mb); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
  /\ if g_drain g then
          rw_cells asegs m' (AddrAU.d__ZN6__asanL8instanceE + 0x378) [C8 (Z_to_bv 64 (g_nb g + nb')); C8 (Z_to_bv 64 (if g_full g then g_fst g else fst'));
                                C8 (Z_to_bv 64 lst'); C8 (Z_to_bv 64 (g_qb g + qb'))]
       /\ (if g_full g then rw_cells asegs m' (g_lst g) [C8 (Z_to_bv 64 fst')] else True)
     else rw_cells asegs m' (AddrAU.d__ZN6__asanL8instanceE + 0x378) [C8 (Z_to_bv 64 (g_nb g)); C8 (Z_to_bv 64 (g_fst g)); C8 (Z_to_bv 64 (g_lst g)); C8 (Z_to_bv 64 (g_qb g))].

Lemma dk_post_mb0 : forall g nb' fst' lst' qb' m', dk_post g nb' fst' lst' qb' m' -> dk_post_mb 0 g nb' fst' lst' qb' m'.
Proof. intros g nb' fst' lst' qb' m' H. exact H. Qed.

(** the memory effect of __asan_free's walk on the fast path (F_afree_icpt.free_fast_post without its machine state
    and stack), at recycle mutex byte [mb] *)
Definition free_mem_post (mb : Z) (DI : ADepotIface) (L : alayout) (ek : enq_kind) (g : gqd) (sp : word)
    (t hm n nb fst0 lst qb b1 actx : Z) (m m' : amem) : Prop :=
  exists (id : Z) (sj' : list word),
       munch ([(bv_unsigned sp - 4096, bv_unsigned sp); (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE, AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + (addr! (AddrAU.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16))); (AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE, AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE + 4);
               (t + 3168, t + 3169); (hm, hm + 4); (hm + 16, hm + 24); (t + 2800, t + 2800 + 368);
               (ADEPOT_LO, ADEPOT_HI); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608);
               (shad (hm + 16), shad (hm + 16) + shlen (rup n 8)); (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792);
               (lst, lst + qsz lst); (ek_b ek lst, ek_b ek lst + 8192);
               ((AddrAU.d__ZN6__asanL8instanceE + 0x370), (AddrAU.d__ZN6__asanL8instanceE + 0x370) + 4); ((AddrAU.d__ZN6__asanL8instanceE + 0x378), (AddrAU.d__ZN6__asanL8instanceE + 0x378) + 32); (dk_glst g lst, dk_glst g lst + 8)]%Z) m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ 0 < id < 2^31
    /\ rw_cells asegs m' hm [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 actx)]
    /\ rw_cells asegs m' (hm + 16) [C8 (Z_to_bv 64 id)]
    /\ rw_cells asegs m' (shad (hm + 16)) [CB (Z.to_nat (shlen (rup n 8))) (repeat (Z_to_bv 8 253) (Z.to_nat (shlen (rup n 8))))]
    /\ rw_cells asegs m' (t + 80) (tcache_post g (ek_nb ek nb) (ek_fst ek fst0) (ek_lst ek lst) (qb + ek_delta ek n))
    /\ ek_post ek t lst hm n m'
    /\ dk_post_mb mb g (ek_nb ek nb) (ek_fst ek fst0) (ek_lst ek lst) (qb + ek_delta ek n) m'
    /\ u64arr asegs m' (t + 2800) sj' /\ length sj' = 46%nat
    /\ rw_cells asegs m' (t + 3168) [C1 (Z_to_bv 8 0)]
    /\ rw_cells asegs m' AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
    /\ stk asegs m' AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + (addr! (AddrAU.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16)))
    /\ (forall j, 0 <= j < 32768 -> bytes_at asegs m' ((AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x8) + 8 * j) (le8 (Z_to_bv 64 0)))
    /\ ADEPOT DI L m'.

Lemma free_fast_mem : forall (DI : ADepotIface) (L : alayout) (ek : enq_kind) (g : gqd)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t hm n nb fst0 lst qb b1 actx lo : Z) (m : amem) (ms' : machine_state),
  free_fast_post DI L ek g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t hm n nb fst0 lst qb b1 actx lo m ms' ->
  exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : amem),
       ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ free_mem_post 0 DI L ek g sp t hm n nb fst0 lst qb b1 actx m m'.
Proof.
  intros until ms'. intros PM.
  destruct PM as (id & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & sj' & E & MU & WM & MI' & ST'
                  & R).
  exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m'.
  split; [exact E|]. split; [exact ST'|]. exists id, sj'. split; [exact MU|]. split; [exact WM|]. split; [exact MI'| exact R].
Qed.

(** the heap representation with the quarantine beside AREP, at recycle mutex byte [mb] and bound [B] *)
Definition AHEAP_mb (mb : Z) (B : astate -> Prop) (H : aholes) (L : alayout) (RNG : footprint) (st : astate) (LB : list ablock)
    (m : amem) : Prop :=
  alayout_ok L /\ arng L RNG st
  /\ (exists X Q, AREP (hq_off H) L st X m /\ AQUAR_mb mb B L st X Q m /\ ablocks L st X LB)
  /\ ah_fake H L LB m.

(** at (0, qnum) the quarantine goes back into AREP's hole *)
Lemma AHEAP_mb_P : forall (H : aholes) L RNG st LB m,
  (forall L0 st0 X0 m0, AQUAR L0 st0 X0 m0 -> ah_quar H L0 st0 X0 m0) ->
  AHEAP_mb 0 qnum H L RNG st LB m -> AHEAP_P H L RNG st LB m.
Proof.
  intros H L RNG st LB m HQ (ALO & ARNG & (X & Q & AR & AQ & BL) & HFK).
  destruct AR as (WF & RT & INST & THR & CLS & _ & HS & HD & HRO & HRT2 & AVL & RT3).
  split; [exact ALO|]. split; [exact ARNG|]. split; [| exact HFK].
  exists X. split; [| exact BL].
  split; [exact WF|]. split; [exact RT|]. split; [exact INST|]. split; [exact THR|]. split; [exact CLS|].
  split; [apply HQ; exists Q; rewrite <- AQUAR_mb_at; exact AQ|]. split; [exact HS|]. split; [exact HD|].
  split; [exact HRO|]. split; [exact HRT2|]. split; [exact AVL| exact RT3].
Qed.

End CANSEC1.
