(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr RunConst ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require Import AImg AProto ABase ARep ARepQ AHeapP ASec ARecycleS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrlSt.
Import ListNotations.
Open Scope Z_scope.

Section ADorecS. Context {rc : runConstT}.

 
Definition DREC (H : aholes) (RNG : footprint) (L : alayout) (st : astate) (X : aconc) (ex : list achunk) (m : amem)
    : Prop :=
     AREP (hqs_off H) L st X m
  /\ ASECc (sec_chunks_of st ++ List.filter is_sec ex) L st X m
  /\ arng L RNG st /\ RSEC (List.filter is_sec ex) RNG
  /\ a_cinit st = true.

 
Definition pstep_W (L : alayout) (c kk : Z) (sp : word) : list (Z * Z) :=
  (aslot_addr L c kk, aslot_addr L c kk + size_of_class c)
  :: (shad (aslot_addr L c kk), shad (aslot_addr L c kk) + shlen (size_of_class c)) :: lcd_W L c sp QCR_STK.



Definition sstep_W (L : alayout) (st : astate) (ex : list achunk) (mb ms n : Z) (sp : word) : list (Z * Z) :=
  lda_W L st (sec_chunks_of st ++ List.filter is_sec (CSec mb ms n :: ex)) mb ms (AINSTANCE + 688) sp (48 + LDA_STK).

 
Definition prim_stepA : Prop :=
  forall RNG {R} (k : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (H : aholes) (L : alayout) (st : astate) (X : aconc)
    (ex : list achunk) (c n kk CBO lo : Z),
    bv_unsigned sp <= CBO -> rng RNG CBO 8 ->
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - QCR_STK ->
    mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 CBO -> a1 = Z_to_bv 64 (qhdr L (CPrim c n) kk) ->
    rw_cells asegs m CBO [C8 (Z_to_bv 64 (acache_addr L 0))] ->
    DREC H RNG L st X ex m -> ahole_laws H -> qentry_ok X (CPrim c n, kk) ->
    rng RNG lo (bv_unsigned sp - lo) ->
    (forall st' X' RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        ITreeAU2.fp_le RNG RNG' -> st' = AsanCtrlSt.cache_dealloc_st st c -> xrec X [(c, kk)] X' ->
        DREC H RNG' L st' X' ex m' ->
        munch (pstep_W L c kk sp) m m' -> wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (recycle_chunk st (CPrim c n) k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_QCRECYCLE) fc None m (seg_rom asegs)).

 
Definition batch_stepA : Prop :=
  forall RNG {R} (k : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (H : aholes) (L : alayout) (st : astate) (X : aconc)
    (ex : list achunk) (q lo : Z),
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - LCD_STK ->
    mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 (acache_addr L 0) -> a1 = Z_to_bv 64 AINSTANCE -> a2 = Z_to_bv 64 K_BATCH_CLASS ->
    a3 = Z_to_bv 64 (abatch_addr L q) ->
    DREC H RNG L st X ex m -> ahole_laws H ->
    (exists b, In b (x_busy X) /\ xb_st b = BBatch /\ xb_class b = K_BATCH_CLASS /\ xb_slot b = q) ->
    rng RNG lo (bv_unsigned sp - lo) ->
    (forall st' X' RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        ITreeAU2.fp_le RNG RNG' -> st' = AsanCtrlSt.cache_dealloc_st st K_BATCH_CLASS ->
        xrec X [(K_BATCH_CLASS, q)] X' -> DREC H RNG' L st' X' ex m' ->
        munch (lcd_W L K_BATCH_CLASS sp LCD_STK) m m' -> wmono asegs m m' -> mem_inv asegs m' ->
        stk asegs m' lo (bv_unsigned sp) ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (cache_dealloc st K_BATCH_CLASS k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_LCDEALLOC) fc None m (seg_rom asegs)).



Definition sec_stepA : Prop :=
  forall RNG {R} (k : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (H : aholes) (L : alayout) (st : astate) (X : aconc)
    (ex : list achunk) (mb ms n kk CBO lo : Z),
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - (48 + LDA_STK) ->
    mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 CBO -> a1 = Z_to_bv 64 (qhdr L (CSec mb ms n) kk) ->
    (exists cw, rw_cells asegs m CBO [C8 cw]) ->
    DREC H RNG L st X (CSec mb ms n :: ex) m -> ahole_laws H -> adepot_mframe H ->
    rng RNG lo (bv_unsigned sp - lo) ->
    (forall st' RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        AFpKeep.fp_keep [(shad mb, shad mb + shlen ms)] RNG RNG' -> st' = set_nsec (a_nsec st - 1) st ->
        DREC H RNG' L st' X ex m' ->
        munch (sstep_W L st ex mb ms n sp) m m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (recycle_chunk st (CSec mb ms n) k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_QCRECYCLE) fc None m (seg_rom asegs)).



Definition arep_secstepA : Prop :=
  forall (H : aholes) (L : alayout) (st : astate) (X : aconc) (m m' : amem) (cs : list achunk) (mb ms n : Z)
    (sp : word) (STK : Z),
    AREP (hqs_off H) L st X m -> ahole_laws H -> adepot_mframe H ->
    asec_wf L st cs -> In (CSec mb ms n) cs -> ATOP <= bv_unsigned sp - STK ->
    munch (lda_W L st cs mb ms (AINSTANCE + 688) sp STK) m m' ->
    ainstance L (set_nsec (a_nsec st - 1) st) m' ->
    (exists sj, u64arr asegs m' (al_t L + 2800) sj /\ length sj = 46%nat) ->
    AREP (hqs_off H) L (set_nsec (a_nsec st - 1) st) X m'.



Definition drec_hiframeA : Prop :=
  forall (H : aholes) (RNG : footprint) (L : alayout) (st : astate) (X : aconc) (ex : list achunk) (m m' : amem)
    (W : list (Z * Z)),
    DREC H RNG L st X ex m -> ahole_laws H -> munch W m m' -> wmono asegs m m' ->
    Forall (fun iv => ATOP <= fst iv) W -> DREC H RNG L st X ex m'.

End ADorecS.
