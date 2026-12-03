(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCloseS GzCallConcP GzRepsC GzWriteS GzZrC0 GzZrC0b GzZrC5d
  GzZrC9h.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunFacts GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzcwSeqP_d1 GzcwSeq2P_d1 GzcwSeq3P_d2 GzcwInvP_d2
  GzcwTailStmtP_d4 GzcwFieldsP_d1 GzCompAt5P GzcwCompCallP_d2.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.

Local Ltac to_evtP :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.

 
Lemma sx32_s32 : forall e, - 2 ^ 31 <= e < 2 ^ 31 -> sx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof.
  intros e He. unfold sx32. apply Z_to_bv_eqm. rewrite unsigned_lit_wrap.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^64)%Z with 18446744073709551616%Z. change (2^31) with 2147483648 in *.
  Z.div_mod_to_equations. nia.
Qed.

Section CwAfter.
  Context {rc : runConstT}.
  Variable Tg : Z.
  Hypothesis GZW_TAIL : GzcwTailStmtP_d4.gzw_tail_stmt Tg.
  Variables (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32) (lo B p : Z)
            (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (m1 : mem).
  Hypothesis Hp : 0 < p.
  Hypothesis HTg : 0 <= Tg.
  Hypothesis PRE0 : GzZrC0.ZCPRE GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Hypothesis MU1 : Frame.munch [(bv_unsigned sp - 32, bv_unsigned sp)] m0 m1.
  Hypothesis WM1 : Frame.wmono PS m0 m1.
  #[local] Notation spk := (Z_to_bv 64 (bv_unsigned sp + -32)).
  #[local] Notation INV := (GzcwInvP_d2.INVW GzCloseS.GZCLOSE_STACK_S d0 LB LBL0 ra sp tp lo B p g0 s0 s1 j m1).
  #[local] Notation Q := (GzCloseS.gzclose_post_s PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
           GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL0 lo m0
           (GzCloseS.gzc_L GzCallConcP.gzc_bmap d0 LBL0) p g0 B).

   
  Local Ltac tail_facts INV2 :=
    pose proof (GzcwInvP_d2.invw_d1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV2) as I1;
    destruct (GzcwInvP_d2.invw_entry GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S m0 st0 d0 LB LBL0 ra sp tp fc0
                lo B p g0 s0 s1 j m1 PRE0 _ _ _ _ _ _ INV2) as (E1 & E2 & E3).

   
  Lemma cw_after54 : forall (ret0 r : Z) (g2 : gzst) (dR : DS) (stR : PState) (mR : mem) (LBLR : list block)
      (fcR : bv 32) (u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 : word) (FR' : bvmap 5 word),
    INV mR stR dR LBLR fcR g2 -> GzZrC0.ZWH mR dR LBLR p g2 -> (r = 0 \/ r = -1) ->
    - 2 ^ 31 <= ret0 < 2 ^ 31 ->
    DState.d_alloc_n dR + Tg <= DState.d_alloc_n d0 + GzCloseM.GZCLOSE_TICKS_S ->
    gz_self g2 = gz_self g0 ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => GzcwSeqP_d1.cw_k2 (if r =? -1 then gz_err g2 else ret0) g2 hk) dR) stR Q
      (MS (mkR (Z_to_bv 64 (AddrPS.f_gzclose_w + 84)) spk gp tp u0 u1 u2 (Z_to_bv 64 p) (Z_to_bv 64 ret0) (Z_to_bv 64 r)
               ua1 ua2 ua3 ua4 ua5 ua6 ua7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
          FR' (ret_pc (Z_to_bv 64 (AddrPS.f_gzclose_w + 84))) fcR None mR (seg_rom PS)).
  Proof.
    intros ret0 r g2 dR stR mR LBLR fcR u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 FR' INV2 HW2 RES HR0 HTK ES BR.
    tail_facts INV2.
    replace (ret_pc (Z_to_bv 64 (AddrPS.f_gzclose_w + 84))) with (Z_to_bv 64 (AddrPS.f_gzclose_w + 84))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    pose proof HW2 as (Hmd & Hrep & Hhv & Hwh & HIH).
    destruct (GzcwFieldsP_d1.gzrep_fieldsW _ _ _ _ _ _ Hrep)
      as (pa & ma & ia & oa & CMD & CFD & CPA & CSZ & CIA & COA & CDR & CSK & C120 & C128 & REST & BSELF & RG & AP & BF).
    pose proof RG as RG'. unfold gz_ranges, gz_u32, gz_s32, gz_s64 in RG'.
    destruct RG' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ER0 & ER1) & _).
    to_evtP.
    zstep. zstep.
    destruct RES as [-> | ->].
    -  
      match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true by (vm_compute; reflexivity) end.
      apply evt_done.
      change (if 0 =? -1 then gz_err g2 else ret0) with ret0.
      eapply GZW_TAIL; [exact Hp| exact HTg| exact PRE0| exact MU1| exact WM1| exact I1| exact HW2| exact HTK
                       | exact HR0| exact ES| exact BR| exact E1| exact E2| exact E3].
    -  
      match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false by (vm_compute; reflexivity) end.
      zstep. rewrite (sx32_s32 (gz_err g2) ltac:(lia)).
      apply evt_done.
      change (if -1 =? -1 then gz_err g2 else ret0) with (gz_err g2).
      eapply GZW_TAIL; [exact Hp| exact HTg| exact PRE0| exact MU1| exact WM1| exact I1| exact HW2| exact HTK
                       | lia| exact ES| exact BR| exact E1| exact E2| exact E3].
  Qed.

   
  Lemma cw_afterE4 : forall (ret0 r : Z) (g2 : gzst) (dR : DS) (stR : PState) (mR : mem) (LBLR : list block)
      (fcR : bv 32) (u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 : word) (FR' : bvmap 5 word),
    INV mR stR dR LBLR fcR g2 -> GzZrC0.ZWH mR dR LBLR p g2 -> (r = 0 \/ r = -1) ->
    - 2 ^ 31 <= ret0 < 2 ^ 31 ->
    DState.d_alloc_n dR + Tg <= DState.d_alloc_n d0 + GzCloseM.GZCLOSE_TICKS_S ->
    gz_self g2 = gz_self g0 ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => GzcwSeqP_d1.cw_k2 (if r =? -1 then gz_err g2 else ret0) g2 hk) dR) stR Q
      (MS (mkR (Z_to_bv 64 (AddrPS.f_gzclose_w + 228)) spk gp tp u0 u1 u2 (Z_to_bv 64 p) (Z_to_bv 64 ret0) (Z_to_bv 64 r)
               ua1 ua2 ua3 ua4 ua5 ua6 ua7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
          FR' (ret_pc (Z_to_bv 64 (AddrPS.f_gzclose_w + 228))) fcR None mR (seg_rom PS)).
  Proof.
    intros ret0 r g2 dR stR mR LBLR fcR u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 FR' INV2 HW2 RES HR0 HTK ES BR.
    tail_facts INV2.
    replace (ret_pc (Z_to_bv 64 (AddrPS.f_gzclose_w + 228))) with (Z_to_bv 64 (AddrPS.f_gzclose_w + 228))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    pose proof HW2 as (Hmd & Hrep & Hhv & Hwh & HIH).
    destruct (GzcwFieldsP_d1.gzrep_fieldsW _ _ _ _ _ _ Hrep)
      as (pa & ma & ia & oa & CMD & CFD & CPA & CSZ & CIA & COA & CDR & CSK & C120 & C128 & REST & BSELF & RG & AP & BF).
    pose proof RG as RG'. unfold gz_ranges, gz_u32, gz_s32, gz_s64 in RG'.
    destruct RG' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ER0 & ER1) & _).
    to_evtP.
    zstep. zstep.
    destruct RES as [-> | ->].
    - match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true by (vm_compute; reflexivity) end.
      apply evt_done.
      change (if 0 =? -1 then gz_err g2 else ret0) with ret0.
      eapply GZW_TAIL; [exact Hp| exact HTg| exact PRE0| exact MU1| exact WM1| exact I1| exact HW2| exact HTK
                       | exact HR0| exact ES| exact BR| exact E1| exact E2| exact E3].
    - match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false by (vm_compute; reflexivity) end.
      zstep. zstep. rewrite (sx32_s32 (gz_err g2) ltac:(lia)).
      apply evt_done.
      change (if -1 =? -1 then gz_err g2 else ret0) with (gz_err g2).
      eapply GZW_TAIL; [exact Hp| exact HTg| exact PRE0| exact MU1| exact WM1| exact I1| exact HW2| exact HTK
                       | lia| exact ES| exact BR| exact E1| exact E2| exact E3].
  Qed.

   
  Variables (Dc Tc Dcb Tcb : Z).
  Hypothesis HCOMP : GzZrC0b.zcomp_at5 Dc Tc.
  Hypothesis HCOMPB : GzCompAt5P.zcomp_at5_bufs Dcb Tcb.
  Hypothesis CRES : GzcwSeq2P_d1.comp_res_stmt.
  Hypothesis HBc : 0 <= Dc /\ Dc + 32 <= GzCloseS.GZCLOSE_STACK_S /\ 0 <= Dcb /\ Dcb + 32 <= GzCloseS.GZCLOSE_STACK_S
                   /\ 0 <= Tc /\ 0 <= Tcb /\ 7 + Tc <= GzCloseM.GZCLOSE_TICKS_S /\ 8 + Tcb <= GzCloseM.GZCLOSE_TICKS_S.
  Hypothesis HBg : 7 + 8 + Tg <= GzCloseM.GZCLOSE_TICKS_S.
  Hypothesis HPR : 0 <= p < 2 ^ 64.

   
  Local Ltac after_facts :=
    match goal with
    | AB : DState.d_alloc_n ?dR <= DState.d_alloc_n ?dC + (if gz_size ?g1 =? 0 then 8 else 1),
      HTK : DState.d_alloc_n ?dC <= DState.d_alloc_n d0 + (if gz_size ?g1 =? 0 then 7 else 8) |-
        DState.d_alloc_n ?dR + Tg <= DState.d_alloc_n d0 + GzCloseM.GZCLOSE_TICKS_S =>
        destruct (gz_size g1 =? 0); lia
    end.

  Lemma cw_at44 : forall (g1 : gzst) (mC : mem) (stC : PState) (dC : DS) (LBLC : list block) (fcC : bv 32)
      (raX t0 t1 t2 s1x a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FC : bvmap 5 word),
    INV mC stC dC LBLC fcC g1 -> GzZrC0.ZWH mC dC LBLC p g1 ->
    DState.d_alloc_n dC <= DState.d_alloc_n d0 + (if gz_size g1 =? 0 then 7 else 8) ->
    gz_self g1 = gz_self g0 ->
    (forall b, In b (gz_blks g1) -> In b (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b) ->
    evt PS (fun ms => implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzcwSeqP_d1.cw_k1 0 g1 hk) dC)
                        stC Q ms)
      (MS (mkR raX spk gp tp t0 t1 t2 (Z_to_bv 64 p) s1x a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FC (Z_to_bv 64 (AddrPS.f_gzclose_w + 68)) fcC None mC (seg_rom PS)).
  Proof.
    intros g1 mC stC dC LBLC fcC raX t0 t1 t2 s1x a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FC INV1 HW1 HTK ES1 BR1.
    pose proof INV1 as (_ & _ & _ & _ & _ & _ & _ & AN1 & _).
    zstep. zstep. zstep. zstep.
    apply evt_done.
    eapply (GzcwCompCallP_d2.cw_comp_call Dc Tc Dcb Tcb HCOMP HCOMPB CRES HBc m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0
              s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 PRE0 HPR Q (Z_to_bv 64 (AddrPS.f_gzclose_w + 84)) 0 g1
              mC stC dC LBLC fcC); [exact INV1| exact HW1| vm_compute; reflexivity| exact HTK|].
    intros r g2 dR stR mR LBLR fcR u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 FR' INV2 HW2 RES ES21 BR21 S32 AM AB.
    apply (cw_after54 0 r g2 dR stR mR LBLR fcR u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 FR');
      [exact INV2| exact HW2| exact RES| lia| after_facts| rewrite ES21; exact ES1|].
    intros b Hb. destruct (BR21 b Hb) as [H|H]; [exact (BR1 b H)| right; lia].
  Qed.

  Lemma cw_atD4 : forall (g1 : gzst) (mC : mem) (stC : PState) (dC : DS) (LBLC : list block) (fcC : bv 32)
      (raX t0 t1 t2 s1x a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FC : bvmap 5 word),
    INV mC stC dC LBLC fcC g1 -> GzZrC0.ZWH mC dC LBLC p g1 ->
    DState.d_alloc_n dC <= DState.d_alloc_n d0 + (if gz_size g1 =? 0 then 7 else 8) ->
    gz_self g1 = gz_self g0 ->
    (forall b, In b (gz_blks g1) -> In b (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b) ->
    evt PS (fun ms => implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                                  (fun hk => GzcwSeqP_d1.cw_k1 (gz_err g1) g1 hk) dC) stC Q ms)
      (MS (mkR raX spk gp tp t0 t1 t2 (Z_to_bv 64 p) s1x a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FC (Z_to_bv 64 (AddrPS.f_gzclose_w + 212)) fcC None mC (seg_rom PS)).
  Proof.
    intros g1 mC stC dC LBLC fcC raX t0 t1 t2 s1x a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FC INV1 HW1 HTK ES1 BR1.
    pose proof INV1 as (_ & _ & _ & _ & _ & _ & _ & AN1 & _).
    pose proof HW1 as (Hmd & Hrep & Hhv & Hwh & HIH).
    destruct (GzcwFieldsP_d1.gzrep_fieldsW _ _ _ _ _ _ Hrep)
      as (pa & ma & ia & oa & CMD & CFD & CPA & CSZ & CIA & COA & CDR & CSK & C120 & C128 & REST & BSELF & RG & AP & BF).
    pose proof RG as RG'. unfold gz_ranges, gz_u32, gz_s32, gz_s64 in RG'.
    destruct RG' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ER0 & ER1) & _).
    zstep. rewrite (sx32_s32 (gz_err g1) ltac:(lia)). zstep. zstep. zstep.
    apply evt_done.
    eapply (GzcwCompCallP_d2.cw_comp_call Dc Tc Dcb Tcb HCOMP HCOMPB CRES HBc m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0
              s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 PRE0 HPR Q (Z_to_bv 64 (AddrPS.f_gzclose_w + 228)) (gz_err g1) g1
              mC stC dC LBLC fcC); [exact INV1| exact HW1| vm_compute; reflexivity| exact HTK|].
    intros r g2 dR stR mR LBLR fcR u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 FR' INV2 HW2 RES ES21 BR21 S32 AM AB.
    apply (cw_afterE4 (gz_err g1) r g2 dR stR mR LBLR fcR u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 FR');
      [exact INV2| exact HW2| exact RES| lia| after_facts| rewrite ES21; exact ES1|].
    intros b Hb. destruct (BR21 b Hb) as [H|H]; [exact (BR1 b H)| right; lia].
  Qed.

   
  Variables (Dz Tz : Z).
  Hypothesis HZERO : GzZrC0b.zzero_at5 Dz Tz.
  Hypothesis ZRES : GzcwSeq2P_d1.zero_res_stmt.
  Hypothesis HBz : 0 <= Dz /\ Dz + 32 <= GzCloseS.GZCLOSE_STACK_S /\ 0 <= Tz /\ Tz <= GzCloseM.GZCLOSE_TICKS_S.

  Lemma cw_zero_call : forall (t0 t1 t2 s1x a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FC : bvmap 5 word),
    INV m1 st0 d0 LBL0 fc0 g0 -> GzZrC0.ZWH m1 d0 LBL0 p g0 -> 0 < gz_skip g0 ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzCloseM.gzclose_w_m hk g0) d0) st0 Q
      (MS (mkR (Z_to_bv 64 (AddrPS.f_gzclose_w + 60)) spk gp tp t0 t1 t2 (Z_to_bv 64 p) s1x (Z_to_bv 64 p) a1 a2 a3 a4 a5
               a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FC (Z_to_bv 64 AddrPS.f_gz_zero) fc0 None m1 (seg_rom PS)).
  Proof.
    intros t0 t1 t2 s1x a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FC INV0 HW0 SKP.
    destruct HBz as (HDz0 & HDz & HTz0 & HTz).
    assert (T15 : GzCloseM.GZCLOSE_TICKS_S = 15) by reflexivity.
    assert (S20 : GzCloseS.GZCLOSE_STACK_S = 20480) by reflexivity.
    pose proof PRE0 as [_ (_ & _ & _ & _ & _ & _ & _ & _ & AN0 & ATK & _)].
    pose proof HW0 as (Hmd & Hrep & Hhv & Hwh & HIH).
    assert (WW0 : GzWriteRun.gz_wokw g0) by exact (proj1 Hwh).
    destruct (GzcwInvP_d2.invw_ids _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV0) as (ND0 & LT0).
    destruct (GzZrC9h.zwh_blks m1 d0 LBL0 p g0 HW0) as (NDG & INCG).
    apply (GzcwSeq3P_d2.cw_zero_seq_r2 ZRES g0 d0 st0 Q _
             (GzZrC0b.ZWPOST5 GzZrC0.ZWH (Z_to_bv 64 (AddrPS.f_gzclose_w + 60)) spk gp tp (Z_to_bv 64 p) s1x
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL0 lo B p m1 g0 d0)
             WW0 SKP NDG INCG ND0 LT0 ltac:(lia) ltac:(lia)).
    - exact (HZERO (Z_to_bv 64 (AddrPS.f_gzclose_w + 60)) spk gp tp t0 t1 t2 (Z_to_bv 64 p) s1x (Z_to_bv 64 p) a1 a2 a3 a4
               a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FC fc0 m1 st0 d0 LB LBL0 p g0 lo B
               ltac:(apply unsigned_lit; lia) HW0 SKP
               (GzcwInvP_d2.invw_pre GzCloseS.GZCLOSE_STACK_S d0 LB LBL0 ra sp tp lo B p g0 s0 s1 j m1
                  Dz Tz m1 st0 d0 LBL0 fc0 g0 (Z_to_bv 64 (AddrPS.f_gzclose_w + 60)) HDz0 ltac:(lia) HTz0 INV0
                  ltac:(lia) ltac:(vm_compute; reflexivity))).
    - intros r g1 es d1 st1 ms1 Hw RES EV OK REM SELF Ent Ean Esc1 Ecf1 HQ1.
      unfold GzZrC0b.ZWPOST5 in HQ1. cbv beta iota in HQ1.
      destruct HQ1 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F' & fc' & m2 & LBL2
                       & Ems & CP & BK & LK & HW1).
      subst ms1.
      pose proof Hw as (WW1 & PERM & Eself & S32). cbn [snd] in WW1, PERM, Eself, S32.
      assert (BREL : forall b, In b (gz_blks g1) -> In b (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b).
      { intros b0 Hb0. apply (Permutation_in _ PERM) in Hb0.
        exact (GzZrC5d.kept_fresh es (DState.d_alloc_n d0) (gz_blks g0) b0 ltac:(lia)
                 ltac:(destruct (gz_size g1 =? 0); lia) EV Hb0). }
      assert (AB : DState.d_alloc_n d1 <= DState.d_alloc_n d0 + (if gz_size g1 =? 0 then 7 else 8)).
      { rewrite Ean. unfold GzRunFacts.gz_tick_end.
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq (GzRunS.gz_ntick es) (DState.d_alloc_n d0)
                   ltac:(lia) ltac:(destruct (gz_size g1 =? 0); lia)). destruct (gz_size g1 =? 0); lia. }
      assert (AM : DState.d_alloc_n d0 <= DState.d_alloc_n d1).
      { rewrite Ean. unfold GzRunFacts.gz_tick_end.
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq (GzRunS.gz_ntick es) (DState.d_alloc_n d0)
                   ltac:(lia) ltac:(destruct (gz_size g1 =? 0); lia)). lia. }
      pose proof (GzcwInvP_d2.invw_post GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S m0 st0 d0 LB LBL0 ra sp tp fc0
                    lo B p g0 s0 s1 j m1 PRE0 ltac:(lia)
                    m1 st0 d0 LBL0 fc0 m2 st1 d1 LBL2 fc' g0 g1 INV0 CP BK LK OK REM SELF HW1 Eself BREL Esc1 Ecf1 AM)
        as INV1.
      replace (ret_pc (Z_to_bv 64 (AddrPS.f_gzclose_w + 60))) with (Z_to_bv 64 (AddrPS.f_gzclose_w + 60))
        by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      to_evtP.
      zstep. zstep.
      destruct RES as [-> | ->].
      + match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false by (vm_compute; reflexivity) end.
        change (GzcwSeqP_d1.cw_ret0 (0, g1)) with 0.
        exact (cw_at44 g1 m2 st1 d1 LBL2 fc' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV1 HW1 AB Eself BREL).
      + match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true by (vm_compute; reflexivity) end.
        change (GzcwSeqP_d1.cw_ret0 (-1, g1)) with (gz_err g1).
        exact (cw_atD4 g1 m2 st1 d1 LBL2 fc' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV1 HW1 AB Eself BREL).
  Qed.
End CwAfter.
