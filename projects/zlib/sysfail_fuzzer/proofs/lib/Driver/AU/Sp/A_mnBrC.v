(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeIF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitE0. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_aefXF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RDriver_ifaceSAU SAUSpInv SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import SysfailMainStmtAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnCtxA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnWRA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnBrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnBrB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation fp_le := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le.
Local Notation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
Local Notation astate := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
Local Notation rd_keep := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS).

Lemma artcells_imem : forall m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m.
Proof.
  intros m H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells in H.
  destruct H as (_ & _ & H3 & H4 & _ & _ & H7 & _). split; [exact H3|]. split; [exact H7| exact H4].
Qed.

Section MnBrC.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variables (L : alayout) (usp lo : Z) (m1 : mem) (RNG0 : footprint) (st1 : astate) (LB1 : list ablock).
  Hypothesis HUSP : HIGHMEM_LO <= lo /\ ATOP + 4096 <= lo /\ lo <= usp - 48 - MN_STACK_A /\ usp mod 16 = 0
                    /\ usp + 192 <= 2 ^ 47.
  Hypothesis HRSTK : rng RNG0 lo (usp + -48 - lo).
  Hypothesis HRIMG : rng RNG0 AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_STAGE : exists iv, In iv CI /\ fst iv <= A_STG_WLO /\ A_STG_WHI <= snd iv.
  Hypothesis H1_heap : AHEAPa L RNG0 st1 LB1 m1.
  Hypothesis H1_rt : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m1.
  Local Notation MRC := (mrc AI L usp lo m1 RNG0).
  Local Notation SP := (wz (usp + -128)).

   
  Lemma mn_memcpy_br : forall RNG st LB (m : mem) (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr)
      (A cap dst src : Z) (n : nat) (bs junk : list byte) (Q : machine_state -> Prop)
      (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    MRC RNG st LB m -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.HB p A cap) LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock_range A cap ->
    A <= dst -> dst + Z.of_nat n <= A + cap -> 1 <= Z.of_nat n ->
    bytes_at psegsAUS m src bs -> length bs = n -> 0 <= src -> src + Z.of_nat n <= AddrAUS.img_hi \/
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk src (src + Z.of_nat n)) ->
    (dst + Z.of_nat n <= src \/ src + Z.of_nat n <= dst) ->
    rw_cells psegsAUS m dst [CB n junk] ->
    shz psegsAUS m src (Z.of_nat n) -> shz psegsAUS m dst (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m src (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m dst (Z.of_nat n) ->
    rng RNG src (Z.of_nat n) -> rng RNG dst (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG src (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG dst (Z.of_nat n) ->
    (forall (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       MRC RNG st LB m' -> rw_cells psegsAUS m' dst [CB n bs] ->
       munch [(dst, dst + Z.of_nat n); (usp + -128 - 4096, usp + -128);
              (shadow_of (usp + -128 - 4096), shadow_of (usp + -128 - 4096) + Z.of_nat (nshz (usp + -128 - 4096) 4096))] m m' ->
       wmono psegsAUS m m' ->
       evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0' t1' t2' s0 s1 (wz dst) a1' a2' a3' a4' a5' a6' a7'
                                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                            F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 (wz dst) (wz src) (wz (Z.of_nat n)) a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_MEMCPY_TR) fc None m (seg_rom psegsAUS)).
  Proof using H1_heap H1_rt HRIMG HRSTK HUSP.
    intros until fc. intros MR INB BR HD1 HD2 HN SRC LEN S0 SRR SEP DST SZS SZD AWS AWD RS RD WS WD K.
    pose proof MR as (HP & MI & ST & SZ & SW & KP & ERR & STG & FP).
    destruct HUSP as (U0 & U1 & U2 & U3 & U4).
    unfold MN_STACK_A, A_MN_FRAME, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.TR_STACK_SAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_TR_FRAME, ArmStmtSAU.ARM_STACK_A in U2. unfold HIGHMEM_LO in U0.
    pose proof (@ATOP_lo rc) as AL.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INB) as BB.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in BB.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BB.
    unfold A_MN_MEMCPY_TR.
    eapply evtF_cut.
    - eapply (A_aefXF.imemcpyA_spec RNG ra SP gp tp t0 t1 t2 s0 s1 (wz dst) (wz src) (wz (Z.of_nat n)) a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo (usp + -128) dst src n bs junk);
        try first [ reflexivity | exact ST | exact SRC | exact LEN | exact DST | exact SZS | exact SZD | exact AWS | exact AWD
                  | exact MI | exact RS | exact RD | exact WS | exact WD | ul
                  | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ H1_heap HP H1_rt)
                  | exact (artcells_imem m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP)) ].
      + destruct SRR as [SRR|SRR]; [ul|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in SRR. ul.
      + unfold stk_shz0 in *.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ]; ul.
      + eapply mapped_of_stk; [exact ST| ul| ul| ul].
      + destruct SRR as [SRR|SRR]; [left; ul|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in SRR. left; ul.
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMG| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrA.mzap].
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FP| exact HRSTK| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrA.mzap]| ul| ul].
    - intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                  & EMS & MU & WM & MI' & RW & SZW & ST'). subst ms'.
       
      assert (SH0 : shadow_of (usp + -128 - 4096) = (usp + -128 - 4096) / 8 + SHB) by (apply shadow_of_div8; ul).
      assert (NS : Z.of_nat (nshz (usp + -128 - 4096) 4096) = 512).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by ul. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; ul). Z.div_mod_to_equations; ul. }
      assert (ABR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk dst (dst + Z.of_nat n)).
      { destruct BR as (BK & _). eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_sub; [exact BK| ul| ul]. }
      eapply K; [| exact RW| exact MU| exact WM].
      split.
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU| exact WM|].
        apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_app_range; unfold fst, snd; cbv beta iota.
        - right. left. exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.HB p A cap). split; [exact INB|].
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]. ul.
        - left. left. ul.
        - right. right. left. rewrite NS, SH0.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB. Z.div_mod_to_equations. ul. }
      split; [exact MI'|].
      split; [exact ST'|].
      split.
      {  
        unfold stk_shz0 in *.
        assert (E : shz0 psegsAUS m' (usp + -128 - (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU)) ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU - 4096) + 4096)).
        { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app; [ul| ul| ul| Z.div_mod_to_equations; ul
                                                                               | Z.div_mod_to_equations; ul| ul| |].
          - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.shz0_munchA;
              [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ]; ul| exact MU|].
            cbn [disjoint_from]. rewrite SH0, NS. rewrite !shadow_of_div8 by ul.
            unfold nshz. rewrite !Z.shiftr_div_pow2 by ul. change (2 ^ 3) with 8.
            rewrite Z2Nat.id by (Z.div_mod_to_equations; ul). unfold SHB.
            destruct BR as (BK & _). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in BK.
            repeat split; Z.div_mod_to_equations; ul.
          - replace (usp + -128 - (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU) + (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU - 4096)) with (usp + -128 - 4096) by ul. exact SZW. }
        replace ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU - 4096) + 4096) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU) in E by ul. exact E. }
      split.
      { unfold stk_shw, shw in *. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *.
        exact (wr_at_transport psegsAUS m m' _ _ SW WM). }
      split.
      { eapply DrvAgree.magree_trans; [exact KP|].
        eapply (mn_keep_munch AI usp _ m m'); [ul| ul| ul| exact U3| exact MU| exact WM|].
        apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]; unfold mn_wsafe; unfold fst, snd;
          cbv beta iota.
        - right. right. right. right. exact ABR.
        - left. ul.
        - right. left. rewrite NS, SH0. rewrite !shadow_of_div8 by ul. unfold SHB. Z.div_mod_to_equations. ul. }
      destruct ERR as (errv & ER & EOK). destruct STG as (sj & SJL & SJ).
      destruct BR as (BK & _). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in BK.
      split.
      { exists errv. split; [| exact EOK]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact ER| exact MU|].
        cbn [cells_size csize disjoint_from]. rewrite SH0, NS. unfold SHB. repeat split; Z.div_mod_to_equations; ul. }
      split.
      { exists sj. split; [exact SJL|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact SJ| exact MU|].
        cbn [cells_size csize disjoint_from]. rewrite SH0, NS. unfold SHB. rewrite ?Z2Nat.id by ul.
        repeat split; Z.div_mod_to_equations; ul. }
      exact FP.
  Qed.
End MnBrC.
