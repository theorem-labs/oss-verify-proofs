(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Export SA_A44_write_buf SA_A44_write_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzArmCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LblNoDupA GzSlotLeafSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Definition write_rwant44 (gr : readrep44) := forall m L p g, gr m L p g -> GzStateS.gz_mode g = GzStateS.GZ_READ ->
  GzStateS.gz_size g = 0 -> 2 * GzStateS.gz_want g <= ABase.AREQMAX.
Definition write_aci44 {rc : runConstT} (AI : AMalloc_iface.AMallocIface) :=
  exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.

Lemma write_want44 : forall gd gi gr m d LBL p g,
  write_rwant44 gr -> GzWriteSA.gz_ahandleA gd gi gr m d LBL p g -> GzStateS.gz_size g = 0 -> 2*GzStateS.gz_want g <= ABase.AREQMAX.
Proof.
  intros gd gi gr m d LBL p g LAW ((H & READ & WRITE) & _) SZ.
  destruct H as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & MODE & _).
  destruct MODE as [MR|MW].
  - exact (LAW _ _ _ _ (READ MR) MR SZ).
  - destruct (WRITE MW) as (_ & (W & _) & _). unfold GzWrite_m.gz_wok in W.
    assert (E : 2*GzStateS.gz_want g <= 8388640) by tauto. unfold ABase.AREQMAX; lia.
Qed.

Section Entry.
  Context {rc : runConstT}.
  Definition write_prekit44 (AI : AMalloc_iface.AMallocIface) RESV :=
    @GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi (AMalloc_iface.AHEAP AI)
      GzCallInstSA.gzc_sched_repA rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_errno_addrA
      ABase.ATP GzCallInstSA.gzc_rt_cellsA glob_shzSA atraces_okA (fun L => AMalloc_iface.aresv_ok L RESV).
  Lemma write_pre44 : forall librep hp AI RESV F FB RNG (d : ds44) s m c LA LBL errv sv fc,
    SA_A53_state.ctx53 RESV F FB sv -> fpA F RNG -> A_minvA.MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
    write_blocks44 librep -> dinv d -> d_alloc_n d + 32 < 2^31 -> GzCallInstSA.gzc_rt_cellsA m ->
    GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA m (w44 RATP_A) -> frm0 fc ->
    write_prekit44 AI RESV write_depth44 GzWriteSA.GZWRITEF_TICKS_A (ac_L F) RNG m s d (ac_lb F ++ LA) LBL (ac_fk (arm_ctxA F FB))
      (w44 SA_A44_pc.SA44_RET_GZW) (w44 (ac_s1 F)) (w44 RATP_A) fc (ac_lo F) (ac_ab F).
  Proof.
    intros librep hp AI RESV F FB RNG d s m c LA LBL errv sv fc (OK & ESP & _ & _ & RSV) FP MO LR DI BUD RT4 PIN FR.
    destruct depth_room44 as [DP DB]. pose proof (proj1 OK) as AL.
    assert (SA : ac_s1 F mod 16 = 0) by (unfold SA_DS_FRAME in ESP; Z.div_mod_to_equations; lia).
    assert (PR := GzArmCallSA.minv_gz_call_preA RESV librep hp AI RtCellsA.rt_cellsA (fun _ H => H)
      F FB RNG d s m c LA LBL errv (ac_s1 F) write_depth44 GzWriteSA.GZWRITEF_TICKS_A (w44 SA_A44_pc.SA44_RET_GZW) fc
      OK ESP FP MO (fun m0 d0 ps la lb L => proj2 (LR m0 d0 ps la lb L)) DI BUD RSV DP ltac:(lia) (Z.le_refl _) SA
      ltac:(vm_compute; reflexivity) FR (GzCallA.gz_locale_pin_okA _ _ _ _ PIN)).
    unfold write_prekit44. unfold GzCallA.gz_call_preA, GzCallA.gz_dpreA in PR |- *.
    destruct PR as [(HE & LB & ND & AUX & AB & SYS & EP & SC & LO & MI & RT & G & SZ & SW & FP0 & ER) XP].
    split; [|exact XP]. repeat first [assumption | split].
  Qed.
  Lemma write_handle44 : forall (librep : lr44) gd gi gr hp AI F FB RNG (d : ds44) s m c LA LBL errv slot g pv,
    SA_A53_slot.slot_rep53_law librep gr gd gi -> A_minvA.MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
    dinv d -> SA_A53_state.gzslot53 d c slot g pv -> GzWriteSA.gz_ahandleA gd gi gr m d LBL pv g.
  Proof.
    intros librep gd gi gr hp AI F FB RNG d s m c LA LBL errv slot g pv LR (_ & _ & _ & _ & _ & HE & REP & _) DI (_ & SL & H & PW).
    pose proof (AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HE) as IDS.
    pose proof (LblNoDupA.lbl_ptr_nodupA (ac_lb (arm_ctxA F FB)) LA LBL (ac_fk (arm_ctxA F FB)) IDS) as ND.
    rewrite <- PW. exact (LR _ _ _ _ _ slot g REP SL (proj2 (di_ids _ DI)) ND H).
  Qed.
End Entry.
