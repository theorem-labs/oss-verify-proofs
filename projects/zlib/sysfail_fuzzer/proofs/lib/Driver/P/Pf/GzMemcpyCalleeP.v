(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg RMallocRep RMallocTree GzCallP GzCallConcP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadCalleeMNB.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzMemcpyCalleeP.
  Context {rc : runConstT}.

  Lemma memcpy_gz_coreP : forall (D : Z)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (bs junk : list byte) (lo B : Z),
    bytes_at GzCallConcP.gzc_psegs m (bv_unsigned a1) bs -> length bs = Z.to_nat (bv_unsigned a2) ->
    rw_cells GzCallConcP.gzc_psegs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
    (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned a0 \/ bv_unsigned a0 + bv_unsigned a2 <= bv_unsigned a1) ->
     
    (forall x, bv_unsigned a0 <= x < bv_unsigned a0 + bv_unsigned a2 -> GzCallP.gz_in_blks (LB ++ LBL) x) ->
    @GzCallP.gz_call_pre rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_lbl_rel
      GzCallConcP.gzc_sched_rep GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
      D 0 m st d LB LBL ra sp tp fc lo B ->
    evt GzCallConcP.gzc_psegs
      (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
         ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0 a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom GzCallConcP.gzc_psegs)
         /\ @GzCallP.gz_call_post GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
              GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
              GzCallConcP.gzc_rauxv_ok
              sp tp LB LBL (fun a => bv_unsigned a0 <= a < bv_unsigned a0 + bv_unsigned a2) lo m st d m' LBL fc B
         /\ rw_cells GzCallConcP.gzc_psegs m' (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) bs]
         /\ Frame.wmono GzCallConcP.gzc_psegs m m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_memcpy) fc None m (seg_rom GzCallConcP.gzc_psegs)).
  Proof.
    intros D ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d
           LB LBL bs junk lo B SRC LEN DST SEP WIN PRE.
    destruct PRE as [Hdpre Hxpre].
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS).
    subst tp.
     
    assert (WB : forall x, bv_unsigned a0 <= x < bv_unsigned a0 + bv_unsigned a2 -> x < ATOP).
    { intros x Hx. destruct (WIN x Hx) as (k & Hk & Hr).
      destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k HR0 Hk) as (K1 & K2 & K3). clear - Hr K3. lia. }
    assert (AB : ATOP <= B).
    { destruct HAUX as (av & vs & r & rnd & _ & _ & _ & HAB & _). exact HAB. }
     
    pose proof (F_memcpy.memcpy_spec ra sp gp (Z_to_bv 64 RMallocRep.RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m bs junk SRC LEN DST SEP HMI) as HM.
    apply (evt_cut GzCallConcP.gzc_psegs _ _ _ HM).
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                & EMS & MU & WM & MI' & DST' & _).
    apply evt_done.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
    split; [exact EMS|]. split; [| exact (conj DST' WM)].
     
    assert (OUTM : forall x : word, ~ (bv_unsigned a0 <= bv_unsigned x < bv_unsigned a0 + bv_unsigned a2) ->
                   m' x = m x).
    { intros x Hx. apply MU. cbn. exact (conj Hx I). }
    pose proof (DrvAgree.magree_of_munch GzCallConcP.gzc_psegs _ m m' MU WM) as MG.
    unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
    refine (conj (conj MI' (conj _ (conj _ (conj _ (conj HL0 (conj _ (conj _ (conj _ (conj _ _)))))))))
                 (conj (conj HFRM HBRK) (conj HND HIDS))).
    -  
      apply (Frame.stk_transport GzCallConcP.gzc_psegs _ m m' lo (bv_unsigned sp) HSTK MU WM).
      intros x Hx. left. cbn. refine (conj _ I). intros Hw. pose proof (WB x Hw) as Wx. clear - Hx Wx HATL. lia.
    -  
      apply (GzCallConcP.gzc_rauxv_hstore st (LB ++ LBL) m m' B HAUX HR0 WM).
      intros x Hx. apply OUTM. intros Hw. pose proof (WB _ Hw) as Wx.
      destruct Hx as [[_ Hnb]|Hge].
      + exact (Hnb (WIN _ Hw)).
      + clear - Wx Hge AB. lia.
    -  
      apply (GzCallConcP.gzc_rheap_hstore st (LB ++ LBL) m m' HR0 WM).
      intros x _ Hnb. apply OUTM. intros Hw. exact (Hnb (WIN _ Hw)).
    -  
      apply (GzCallConcP.gzc_rpres_x (LB ++ LBL) lo (bv_unsigned sp) _ m m' HATL).
      + intros k Hk. destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k HR0 Hk) as (_ & _ & K). exact K.
      + exact WM.
      + intros x _ HnX. apply OUTM. intros Hw. apply HnX. left. exact Hw.
    -  
      refine (SysCellsP.sys_cells_magree _ _ _ m m' _ MG _ HSYS).
      intros a Ha. cbn. refine (conj _ I). intros Hw.
      apply (GzCallConcP.gzc_heap_apart_xsys st (LB ++ LBL) m a HR0 (WIN a Hw)). left. exact Ha.
    -  
      refine (DrvAgree.rw_cells_magree GzCallConcP.gzc_psegs _ m m' _ _ MG HERR _).
      intros a Ha. cbn. refine (conj _ I). intros Hw.
      apply (GzCallConcP.gzc_heap_apart_xsys st (LB ++ LBL) m a HR0 (WIN a Hw)). right. left.
      cbn [cells_size csize] in Ha. clear - Ha. lia.
    -  
      apply (GzCallConcP.gzc_sched_frame m m' d HSCH WM).
      intros x Hx. apply OUTM. intros Hw.
      apply (GzCallConcP.gzc_heap_apart_xsys st (LB ++ LBL) m (bv_unsigned x) HR0 (WIN _ Hw)). right. right. exact Hx.
    -  
      intros k Hk. left. exact Hk.
  Qed.

  

  Theorem memcpy_gz_spec_SP_NB : forall D : Z,
    @GzReadCalleeMNB.memcpy_gz_spec_S_stmtNB rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient AddrPS.f_memcpy D.
  Proof.
    intros D. unfold GzReadCalleeMNB.memcpy_gz_spec_S_stmtNB.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d
           LB LBL bs junk lo B SRC LEN DST SEP _ WIN PRE.
    exact (memcpy_gz_coreP D ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
             t5 t6 F fc m st d LB LBL bs junk lo B SRC LEN DST SEP WIN PRE).
  Qed.
End GzMemcpyCalleeP.
