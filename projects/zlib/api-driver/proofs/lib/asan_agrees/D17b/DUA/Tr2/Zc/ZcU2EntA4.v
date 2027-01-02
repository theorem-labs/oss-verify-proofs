(* reloc14 47cedd5d9aab2e6299c2901d3e6419a2 *)
(* unit-d            (ZC on ASan, W5): uncompress2 from its entry to the return of __asan_stack_malloc_2 (+0x7c), at the
   machine-state level of the statement (evtF over MS): ZcC2EntA4.c2_entry_pre at uncompress2's frame (ZcU2EntA1's
   prologue, then FrameOccA.stack_malloc_occ6a for class 2). The post names the fake frame F, the registers the rest
   of the entry reads (s2 = sourceLen, s3 = destLen, s4 = source, s7 = dest, s10 = the shadow base), the save area
   and FrameOccA's facts about F and the memory. NEW. *)
(* zlib 1.4 (              ,           , over       's 1.4 u2_pro_a): the walk starts at uncompress2_z's entry
   (pcz_u2 = AddrA.f_uncompress2_z, [a1115]; uncompress2 and uncompress are wrappers), and the post names the 1.4
   roles: s4 (x20) = sourceLen's cell, s3 (x19) = destLen, s6 (x22) = source, s7 (x23) = dest, s10 (x26) = the shadow
   base. The stack it asks below uncompress2_z's sp is 65472 bytes (ZC_STACK_A less 64, for the wrappers' frames). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA ShadowWrA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA FrameA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbStk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require Import ZcKitA ZcC2EntA1 ZcC2EntA4 ZcU2EntA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require CellBridge Step Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.
Module BK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP.RegsFull.

Lemma ret_pc_u2ret0 : ret_pc (zw pcz_u2ret0) = zw pcz_u2ret0.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Section Pre.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis HSM2 : FrameOccA.stack_malloc_occ6a AHEAPa 2.

  (** what holds at __asan_stack_malloc_2's return: the frame F, the registers, the save area, the heap with F,
      FrameOccA's facts on F, and how the memory relates to the call's *)
  Definition u2_pre_post (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint)
      (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate) (LBk : list OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32) (R0 : bvmap 5 word) (sp dst dlc src slc : Z)
      (ms' : machine_state) : Prop :=
    exists (F : Z) (R : bvmap 5 word) (M : word -> option byte),
      ms' = MS R FR (zw pcz_u2ret0) fc None M (seg_rom psegs) /\ RF.rfull R
      /\ getr R 2 = zw (fz_of sp) /\ getr R 8 = zw sp /\ getr R 9 = zw (fz_of sp) /\ getr R 10 = zw F
      /\ getr R 20 = zw slc /\ getr R 19 = zw dlc /\ getr R 22 = zw src /\ getr R 23 = zw dst /\ getr R 26 = zw SHB
      /\ getr R 1 = zw pcz_u2ret0 /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4
      /\ (forall r o, In (r, o) c2_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell s6a_segs M (sp - ZC_SAVE + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r))))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell s6a_segs M (sp - ZC_SAVE) 8 0
      /\ AHEAPa L RNG st (FKBo 2 F :: LBk) M
      /\ 0 < F /\ F mod 64 = 0
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk F (F + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 2)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L <= F
      /\ F + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 2
           <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ
      /\ shz0 s6a_segs M F (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 2)
      /\ shw s6a_segs M F (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 2)
      /\ (exists (j0 j1 j2 : word) (junk : list byte),
            Step.rw_cells s6a_segs M F [C8 j0; C8 j1; C8 j2;
                                        CB (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 2 - 32)) junk;
                                        C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 2 F))])
      /\ Mem.mem_inv s6a_segs M /\ RtCellsA.rt_cellsA M /\ stk_shz0 s6a_segs M (fz_of sp) 4096
      /\ (forall x : word, ~ (fz_of sp <= bv_unsigned x < sp) ->
            ~ in_franges (FrameA.fake_out L ++ stk_out (fz_of sp) 4096) (bv_unsigned x) -> M x = m x)
      /\ FrameA.fk_keep LBk m M
      /\ (forall x : word, m x <> None -> M x <> None).

  Lemma u2_entry_pre : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint)
      (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate) (LBk : list OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dst dlc src slc : Z),
    AHEAPa L RNG st LBk m -> FrameOccA.sm_free L LBk 2 -> Mem.mem_inv s6a_segs m -> RtCellsA.rt_cellsA m ->
    stk psegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + 65472 <= bv_unsigned sp ->
    bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
    stk_shz0 s6a_segs m (bv_unsigned sp) 65472 -> tp = zw RATP_A ->
    rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
    evtF psegs RNG
      (u2_pre_post L RNG st LBk m FR fc
         (mkR ra sp gp tp t0 t1 t2 s0 s1 (zw dst) (zw dlc) (zw src) (zw slc) a4
              a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (bv_unsigned sp) dst dlc src slc)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (zw dst) (zw dlc) (zw src) (zw slc) a4
               a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (zw pcz_u2) fc None m (seg_rom psegs)).
  Proof.
    intros L RNG st LBk m FR fc ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo dst dlc src slc AH SMF MI RTC STK HAT HHI HLO HTOP HSP SZ HTP RLO RIMG RFK.
    subst tp.
    set (R0 := mkR ra sp gp (zw RATP_A) t0 t1 t2 s0 s1 (zw dst) (zw dlc) (zw src) (zw slc) a4
                   a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
    set (SP := bv_unsigned sp) in *.
    pose proof (fz_of_bounds SP) as (Fa1 & Fa2). unfold ZC_SAVE in *.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ AH)
      as (Ly1 & Ly2 & Ly3 & Ly4 & _).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    let v := eval vm_compute in AddrA.img_hi in assert (Ei : AddrA.img_hi = v) by reflexivity.
    unfold HIGHMEM_LO in HHI.
    assert (SPb : 0 <= SP < 2 ^ 64) by (subst SP; apply bv_unsigned_in_range).
    pose proof RTC as (SHB0 & UAR0 & GOT0 & _).
    pose proof (shbase_cells s6a_segs m SHB0) as (CSG & CSV).
    pose proof (uar_on_cell s6a_segs m UAR0) as CU.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.CellBridge.rw_cells_C8_cell s6a_segs m _ _ GOT0) as CUG.
    pose proof (ZdDeflRepA.mapped_of_stkA m lo SP (fz_of SP) (SP - fz_of SP) STK ltac:(lia) ltac:(lia) ltac:(lia)) as MF.
    destruct (@u2_pro_a (OP.mkFP FR fc) RNG m R0 SP ltac:(subst R0; subst SP; rewrite zw_u; reflexivity)
                ltac:(lia) ltac:(lia) CUG CU CSG CSV ltac:(intros x Hx; apply MF; lia)
                ltac:(eapply rng_sub; [exact RLO | lia | lia]) RIMG)
      as (R1 & M1 & MS1 & R1_1 & R1_2 & R1_8 & R1_9 & R1_10 & R1_26 & R1_20 & R1_19 & R1_22 & R1_23 & FR1 & SV1 & C0
          & AG1 & G1).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ AH)
      as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in AF1.
    assert (UFA : bv_unsigned (zw (fz_of SP)) = fz_of SP) by (apply u_zw_small; lia).
    (* the memory after the prologue: only the save area and the frame below it changed, and they are client stack *)
    assert (AG1' : agree_out [(fz_of SP, SP - fz_of SP)] m M1).
    { intros x Hx. apply AG1. intros Hin. apply Hx. cbn [in_franges]. left. lia. }
    assert (D1 : disj_franges [(fz_of SP, SP - fz_of SP)] 0 AddrA.img_hi).
    { intros x Hx Hin. cbn [in_franges] in Hin. lia. }
    pose proof (IbRt6a.rt_cellsA_agree _ m M1 AG1' D1 RTC) as RTC1.
    assert (MI1 : Mem.mem_inv s6a_segs M1).
    { eapply IbRt6a.mem_inv_agree; [exact AG1' | | exact MI]. intros x Hx. cbn [in_franges] in Hx. apply MF. lia. }
    assert (HA1 : AHEAPa L RNG st LBk M1).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG st LBk m M1 [(fz_of SP, SP)] AH).
      - intros x Hx. cbn [outside] in Hx. apply AG1. lia.
      - exact (ShadowKitA.wmono_grow _ m M1 G1).
      - constructor; [| constructor]. cbn [fst snd]. left. left. split; lia. }
    pose proof RTC1 as (SHB1 & UAR1 & _).
    assert (MF2 : mapped m (fz_of SP - 4096) 4096) by (eapply ZdDeflRepA.mapped_of_stkA; [exact STK | lia | lia | lia]).
    assert (SZ1 : stk_shz0 s6a_segs M1 (fz_of SP) 4096).
    { unfold stk_shz0 in SZ |- *.
      assert (S0 : shz0 s6a_segs m (fz_of SP - 4096) 4096).
      { eapply (zc_shz0_mid m (SP - 65472) 65472); [exact SZ | Z.div_mod_to_equations; lia | lia | Z.div_mod_to_equations; lia
          | lia | lia | reflexivity | reflexivity | lia]. }
      eapply (shz0_agree s6a_segs _ m M1); [exact AG1' | | exact S0].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold nshz, shadow_of, SHB in Hx.
      rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx. Z.div_mod_to_equations. lia. }
    (* what __asan_stack_malloc_2 may change lies below the save area's frame or in the fake stack: the frame and the
       image are outside it *)
    assert (DJF : forall x, fz_of SP <= x < SP \/ 0 <= x < AddrA.img_hi ->
              ~ in_franges (FrameA.fake_out L ++ stk_out (fz_of SP) FrameA.SM_STK) x).
    { intros x Hx. cbn [FrameA.fake_out stk_out app in_franges].
      unfold shadow_of, SHB, nshz, FrameA.SM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      intros [H|[H|[H|[H|[]]]]]; Z.div_mod_to_equations; lia. }
    (* the prologue's run, then the call *)
    eapply (zc_evtF_of_mstepsF_mkR' psegs RNG _ R0 FR (zw pcz_u2) (zw pcz_sm2) fc m M1 (seg_rom psegs) R1).
    { apply RF.rfull_mkR. }
    { exact MS1. }
    intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
      x31 ER1.
    destruct (BK.getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 x28 x29 x30 x31)
      as (g1 & g2 & g3 & g4 & _ & _ & _ & g8 & g9 & g10 & _ & _ & _ & _ & _ & _ & _ & _ & g19 & g20 & _ & g22 & g23 & _
          & _ & g26 & _).
    subst R1.
    rewrite g1 in R1_1. rewrite g2 in R1_2. rewrite g8 in R1_8. rewrite g9 in R1_9. rewrite g10 in R1_10.
    rewrite g26 in R1_26. rewrite g20 in R1_20. rewrite g19 in R1_19. rewrite g22 in R1_22. rewrite g23 in R1_23.
    pose proof (FR1 (3%bv) eq_refl) as X3. rewrite g3 in X3.
    pose proof (FR1 (4%bv) eq_refl) as X4. rewrite g4 in X4.
    clear g1 g2 g3 g4 g8 g9 g10 g19 g20 g22 g23 g26 FR1 MS1.
    subst x1 x2 x3 x4 x8 x9 x10 x19 x20 x22 x23 x26.
    eapply evtF_cut.
    { eapply (HSM2 L RNG st LBk M1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc 192 lo);
        rewrite ?UFA.
      - unfold FrameA.stkm_class. lia.
      - exact HA1.
      - exact UAR1.
      - exact SHB1.
      - exact MI1.
      - unfold FrameA.SM_STK. lia.
      - lia.
      - exact SZ1.
      - intros x Hx. apply G1. apply MF2. unfold FrameA.SM_STK in Hx. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize. cbn. lia.
      - reflexivity.
      - reflexivity.
      - unfold FrameA.SM_STK. lia.
      - exact RLO.
      - exact RIMG.
      - exact RFK.
      - exact SMF. }
    intros ms' POST.
    destruct POST as (F & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & M2 & EMS
                      & AGO & FKK & GR & SZ2 & MI2 & F0 & F64 & ABK & FIN1 & FIN2 & HA2 & SZF & SWF
                      & (j0 & j1 & j2 & jk & FRC)).
    subst ms'. rewrite UFA in AGO, SZ2.
    apply evtF_done. exists F. do 2 eexists.
    split; [rewrite ret_pc_u2ret0; reflexivity|]. split; [apply RF.rfull_mkR|].
    do 12 (split; [reflexivity|]).
    unfold ZC_SAVE in *.
    split.
    { intros r o Hro. specialize (SV1 r o Hro).
      pose proof (c2_saved_off r o Hro) as Ho.
      eapply cell_agree_out; [exact AGO | | lia | lia | exact SV1].
      intros x Hx. apply DJF. left. cbn in Hx. lia. }
    split.
    { eapply cell_agree_out; [exact AGO | | lia | lia | exact C0].
      intros x Hx. apply DJF. left. cbn in Hx. lia. }
    split; [exact HA2|]. split; [exact F0|]. split; [exact F64|]. split; [exact ABK|]. split; [exact FIN1|].
    split; [exact FIN2|]. split; [exact SZF|]. split; [exact SWF|].
    split; [exists j0, j1, j2, jk; exact FRC|].
    split; [exact MI2|].
    split.
    { eapply (IbRt6a.rt_cellsA_agree _ M1 M2 AGO); [| exact RTC1]. intros x Hx. apply DJF. right. lia. }
    split; [exact SZ2|].
    split.
    { intros x Hx Hout. rewrite (AGO x Hout). apply AG1. exact Hx. }
    split.
    { intros a Ha Hb. rewrite (FKK a Ha Hb). apply AG1. change (Z_to_bv 64 a) with (zw a). rewrite u_zw_small by lia.
      destruct Hb as [(b & Hin & B1 & B2) | (a' & (cls & A & n & Hin & B1 & B2) & ->)].
      - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st LBk m b AH Hin)
          as (BB1 & BB2 & BB3).
        lia.
      - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st LBk m _ AH Hin)
          as (BB1 & BB2 & BB3).
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]
          in BB1, BB2, BB3.
        unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    intros x Hx. apply GR. apply G1. exact Hx.
  Qed.
End Pre.
