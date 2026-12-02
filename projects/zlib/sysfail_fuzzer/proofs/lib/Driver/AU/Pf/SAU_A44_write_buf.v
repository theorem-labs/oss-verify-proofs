(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Export SAU_A44_write_defs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzArmCallFsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU F_tramp_sysm_file_get.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma write_scio_range44 : 0 < AddrAUS.d_sc_io /\ AddrAUS.d_sc_io + 32769 < 2^60 /\ AddrAUS.d_sc_io + 32769 <= ABase.AIMG_HI.
Proof. repeat split; first [apply Z.ltb_lt | apply Z.leb_le]; vm_compute; reflexivity. Qed.

Lemma write_scio_row44 : In (AddrAUS.d_sc_io,32769) GlobShzA.ASAN_GLOBALS_A /\ ~ GlobShzA.relro_globA AddrAUS.d_sc_io.
Proof.
  split.
  - change (In (AddrAUS.d_sc_io,32769) GlobShzA.ASAN_GLOBALS_A). unfold GlobShzA.ASAN_GLOBALS_A.
    repeat first [left; reflexivity | right].
  - unfold GlobShzA.relro_globA. intros [A B].
    first [apply Z.leb_le in A; vm_compute in A; discriminate A |
           apply Z.ltb_lt in B; vm_compute in B; discriminate B].
Qed.

Section Buffer.
  Context {rc : runConstT}.
  Lemma write_scio_asan44 : forall F RNG m n, fpA F RNG -> glob_shzSAU m -> 0 < n <= 32768 ->
    TrampSysStmt2SAU.buf_asanA m RNG AddrAUS.d_sc_io n.
  Proof.
    intros F RNG m n (_ & _ & I & IS & _) (G & _) NN.
    destruct write_scio_range44 as (P & E & _). destruct write_scio_row44 as [ROW NR].
    destruct (GlobShzA.glob_okA m _ _ G ROW NR) as (SH & WIN). right.
    split.
    - exact (F_tramp_sysm_file_get.fgk_shz_sub m AddrAUS.d_sc_io 32769 AddrAUS.d_sc_io n
        (Z.lt_le_incl _ _ P) (Z.le_refl _) (proj1 NN) ltac:(lia) (Z.lt_le_incl _ _ E) SH).
    - split; [exact (F_tramp_sysm_file_get.fgk_asan_win_sub m AddrAUS.d_sc_io 32769 AddrAUS.d_sc_io n
        WIN (Z.le_refl _) ltac:(lia) ltac:(lia))|].
      split.
      + eapply (F_tramp_sysm_file_get.fgk_win_shad_rng_sub RNG AddrAUS.d_sc_io 32769 AddrAUS.d_sc_io n); [|lia|lia|lia|lia].
        unfold CalleeF6a.win_shad_rng. eapply ExecF.rng_sub; [exact IS|apply Z.leb_le; vm_compute; reflexivity|apply Z.leb_le; vm_compute; reflexivity].
      + eapply ExecF.rng_sub; [exact I|apply Z.leb_le; vm_compute; reflexivity|].
        assert (AddrAUS.d_sc_io + 32769 <= AddrAUS.img_lo + (AddrAUS.img_hi - AddrAUS.img_lo)) by (apply Z.leb_le; vm_compute; reflexivity). lia.
  Qed.
  Lemma write_scio_kept44 : forall AI LB sp n,
    (exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv) ->
    0 <= n <= 32768 -> GzCallAU.gz_str_keptA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
      (GzCallInstSAU.gzc_aclientA AI) LB sp (w44 RATP_A) AddrAUS.d_sc_io n.
  Proof.
    intros AI LB sp n (iv & IN & LO & HI) N a A. split.
    - right; left. exists iv. split; [exact IN|].
      destruct GzArmCallFsAU.statics_layout_fA as (_ & _ & D1 & D2 & _). lia.
    - apply (GzArmCallFsAU.xoffb_ok AddrAUS.d_sc_io 32769 a); [vm_compute; reflexivity|lia].
  Qed.
  Lemma write_scio_apart44 : forall AI F FB RNG s m LA LBL (d : ds44) pv g gd gi,
    AMalloc_iface.AHEAP AI (ac_L F) RNG s (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk (arm_ctxA F FB)) m ->
    GzLeafStateAU.gzrepA gd gi m (LibBlkMapA.bmapA (d_blocks d) LBL) pv g ->
    forall a, AddrAUS.d_sc_io <= a < AddrAUS.d_sc_io + 32769 ->
      ~ GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) LBL) pv g a.
  Proof.
    intros AI F FB RNG s m LA LBL d pv g gd gi HA REP a IO X.
    assert (LIST : exists k, In k LBL /\ ab3_addr k <= a < ab3_addr k + ab3_size k).
    { destruct X as [H|(b & k & _ & _ & EQ & H)].
      - destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 & (k & EQ & AD & SZ) & _).
        exists k. split; [eapply LibBlkMapA.bmapA_In; exact EQ|]. change (ab3_addr k = pv) in AD. change (248 <= ab3_size k) in SZ. lia.
      - exists k. split; [eapply LibBlkMapA.bmapA_In; exact EQ|exact H]. }
    destruct LIST as (k & IN & RA).
    assert (IK : In (to_ablock k) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk (arm_ctxA F FB))) by
      (apply in_or_app; left; apply in_map; apply in_or_app; right; apply in_or_app; right; exact IN).
    pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA IK) as B. destruct k as [[p addr] len].
    change (ABase.AIMG_HI <= addr /\ 0 <= len /\ addr + len <= ATOP) in B. change (addr <= a < addr + len) in RA.
    destruct write_scio_range44 as (_ & _ & E). lia.
  Qed.
End Buffer.
