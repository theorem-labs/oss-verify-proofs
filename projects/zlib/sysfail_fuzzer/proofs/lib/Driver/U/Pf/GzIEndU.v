(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeep BrkKeepD BrkKeepMalloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_ifaceP RMallocE RF_freeE SchedRepSU GzCallConcU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require IS6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiCopyWalkU ZiRepU ZiLawsU ZiEndWalkU ZiEndWalkUProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzIEndWalkU GzFreeCalleeSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts GzCloseM GzCloseCalleeS LibBlkMap LibBlkMapKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP ZliftSKitP SysCellsP TrampSysStmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DSZ := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Lemma ie_gz_in : forall s b, In b (ZiEndWalkU.ie_frees s) <-> In b (gz_inf_blks s).
Proof. intros s b. unfold ZiEndWalkU.ie_frees, gz_inf_blks, gz_oblk. destruct (is_window_blk s) as [w|]; cbn; tauto. Qed.

Lemma ie_gz_existsb : forall s x, existsb (N.eqb x) (ZiEndWalkU.ie_frees s) = existsb (N.eqb x) (gz_inf_blks s).
Proof.
  intros s x. unfold ZiEndWalkU.ie_frees, gz_inf_blks, gz_oblk. destruct (is_window_blk s) as [w|]; cbn; [| reflexivity].
  destruct (x =? w)%N, (x =? is_self_blk s)%N; reflexivity.
Qed.

Lemma ie_nodup : forall s, List.NoDup (gz_inf_blks s) -> List.NoDup (ZiEndWalkU.ie_frees s).
Proof.
  intros s ND. unfold ZiEndWalkU.ie_frees. unfold gz_inf_blks, gz_oblk in ND. destruct (is_window_blk s) as [w|]; [| exact ND].
  apply NoDup_cons_iff in ND. destruct ND as (NI & _). constructor.
  - intros [E|[]]. apply NI. left. exact (eq_sym E).
  - constructor; [intros []| constructor].
Qed.

 
 
 
Lemma lrems_keep : forall F bl LBL k, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) -> List.NoDup F -> In k LBL ->
  In k (LibBlkMap.lrems F bl LBL) \/ exists b, In b F /\ LibBlkMap.bmap bl LBL b = Some k.
Proof.
  induction F as [|b F IH]; intros bl LBL k Hr ND NDF Hk; [left; exact Hk|].
  cbn [LibBlkMap.lrems]. apply NoDup_cons_iff in NDF. destruct NDF as (NIb & NDF').
  pose proof (LibBlkMap.lrem_brem_rel b bl LBL Hr) as Hr'.
  pose proof (LibBlkMap.NoDup_brem b bl ND) as ND'.
  assert (BM : forall x, x <> b -> LibBlkMap.bmap (LibBlkMap.brem b bl) (LibBlkMap.lrem b bl LBL) x = LibBlkMap.bmap bl LBL x).
  { intros x NE. rewrite LibBlkMap.brem_remove. exact (LibBlkMap.bmap_rem b bl LBL x ND NE Hr). }
  assert (Hk' : In k (LibBlkMap.lrem b bl LBL) \/ LibBlkMap.bmap bl LBL b = Some k).
  { destruct (LibBlkMap.bmap bl LBL b) as [blk|] eqn:EB.
    - destruct (Permutation_in _ (Permutation_sym (LibBlkMap.lrem_perm b bl LBL blk Hr EB)) Hk) as [<-|H];
        [right; reflexivity| left; exact H].
    - left. rewrite (LibBlkMap.lrem_none b bl LBL Hr EB). exact Hk. }
  destruct Hk' as [Hk'|Hb]; [| right; exists b; split; [left; reflexivity| exact Hb]].
  destruct (IH _ _ k Hr' ND' NDF' Hk') as [H|(b' & Hb' & Lb')]; [left; exact H|].
  right. exists b'. split; [right; exact Hb'|]. rewrite <- (BM b'); [exact Lb'|]. intros ->. exact (NIb Hb').
Qed.

Lemma brems_lookup : forall F (bl : list (N * (bptr * Z))) x, List.NoDup (map fst bl) ->
  ZHooksD.blk_lookup x (LibBlkMap.brems F bl) = if existsb (N.eqb x) F then None else ZHooksD.blk_lookup x bl.
Proof.
  induction F as [|b F IH]; intros bl x ND; [reflexivity|].
  cbn [LibBlkMap.brems existsb]. rewrite (IH _ x (LibBlkMap.NoDup_brem b bl ND)).
  rewrite LibBlkMap.brem_remove, (GzFreeCalleeSU.lookup_blk_removeU b x bl ND). cbn [existsb]. rewrite orb_false_r.
  destruct (N.eqb x b), (existsb (N.eqb x) F); reflexivity.
Qed.

Lemma NoDup_brems : forall F (bl : list (N * (bptr * Z))), List.NoDup (map fst bl) ->
  List.NoDup (map fst (LibBlkMap.brems F bl)).
Proof.
  induction F as [|b F IH]; intros bl ND; [exact ND|]. cbn [LibBlkMap.brems]. apply IH. apply LibBlkMap.NoDup_brem. exact ND.
Qed.

Lemma brems_incl : forall F (bl : list (N * (bptr * Z))) x, In x (LibBlkMap.brems F bl) -> In x bl.
Proof.
  induction F as [|b F IH]; intros bl x H; [exact H|]. cbn [LibBlkMap.brems] in H.
  apply IH in H. rewrite LibBlkMap.brem_remove in H. exact (GzFreeCalleeSU.blk_remove_inclU b bl x H).
Qed.

 
Lemma dexit_fields : forall (d : DSZ) bl',
  DState.d_blocks (DState.sd_alloc_n (DState.sd_blocks d bl') (DState.d_alloc_n d)) = bl'
  /\ DState.d_t (DState.sd_alloc_n (DState.sd_blocks d bl') (DState.d_alloc_n d)) = DState.d_t d
  /\ DState.d_alloc_n (DState.sd_alloc_n (DState.sd_blocks d bl') (DState.d_alloc_n d)) = DState.d_alloc_n d
  /\ DState.d_sched32 (DState.sd_alloc_n (DState.sd_blocks d bl') (DState.d_alloc_n d)) = DState.d_sched32 d
  /\ DState.d_cfg (DState.sd_alloc_n (DState.sd_blocks d bl') (DState.d_alloc_n d)) = DState.d_cfg d
  /\ DState.sd_alloc_n (DState.sd_blocks d bl') (DState.d_alloc_n d)
     = DState.sd_blocks d (DState.d_blocks (DState.sd_alloc_n (DState.sd_blocks d bl') (DState.d_alloc_n d))).
Proof. intros d bl'. destruct d. repeat split; reflexivity. Qed.

 
 
 
 
Lemma zliftD_unit_tail : forall {A} (req garb : Z -> Z -> Z) (m : ZIface.zhooks zghost -> ZIface.SM zghost A) (d : DSZ) a g
    st (Q : unit * DSZ -> PState -> machine_state -> Prop) ms,
  m (hooksD req garb) (mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []) = Prog.MRet (a, g) ->
  implM psegsUS (zliftD raw_malloc raw_free req garb m d) st (fun r st' ms' => Q (tt, snd r) st' ms') ms ->
  implM psegsUS (zliftD raw_malloc raw_free req garb (fun hk => ZIface.sbind (m hk) (fun _ => ZIface.sret tt)) d) st Q ms.
Proof.
  intros A req garb m d a g st Q ms E H.
  apply (proj1 (ZcLift.zliftD_unfold psegsUS raw_malloc raw_free req garb m d a g st _ ms E)) in H.
  apply (proj2 (ZcLift.zliftD_unfold psegsUS raw_malloc raw_free req garb
                  (fun hk => ZIface.sbind (m hk) (fun _ => ZIface.sret tt)) d tt g st Q ms
                  ltac:(cbv beta; unfold ZIface.sbind; cbv beta; rewrite E; reflexivity))).
  eapply ZcLift.implMD_bind_contP; [| exact H|].
  { eapply ZcLift.mleaves_mono; [apply ZcLift.replayD_leaves| intros; exact I]. }
  intros u d' s' ms' _ H'. apply ZcLift.implMD_modify_r in H'. apply ZcLift.implMD_modify_l. exact H'.
Qed.

 
Lemma iend_model : forall (d : DSZ) (s : inflate_state) (z : ZIface.zstrm) st Q ms,
  Inflate.inflateStateCheck s = false ->
  implM psegsUS (zliftD raw_malloc raw_free ZHooksD.req_zc ZHooksD.G0
                   (fun hk => Inflate.inflateEnd_m hk s (ZIface.mkZCall [] 0 z)) d) st
    (fun r st' ms' => Q (tt, snd r) st' ms') ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzCloseM.gzc_strm_end hk (GzInf z s)) d) st Q ms.
Proof.
  intros d s z st Q ms ISC H.
  set (mz := fun (G : Type) (zh : ZIface.zhooks G) =>
               ZIface.sbind (Inflate.inflateEnd_m zh s (ZIface.mkZCall [] 0 z)) (fun _ => ZIface.sret tt)).
  change (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzCloseM.gzc_strm_end hk (GzInf z s)) d)
    with (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => mz ZHooksS.zgS (ZHooksS.gh_z hk)) d).
  assert (RD : exists g, Inflate.inflateEnd_m (hooksD ZHooksD.req_zc ZHooksD.G0) s (ZIface.mkZCall [] 0 z)
                           (mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) [])
                         = Prog.MRet (zret0 z Z_OK, g)).
  { unfold Inflate.inflateEnd_m. rewrite ISC. destruct (is_window_blk s); eexists; reflexivity. }
  destruct RD as (g & RD).
  assert (NODENY : ZHooksS.has_deny (ZHooksSFacts.zlog ZHooksD.req_zc ZHooksD.G0 (mz zghost) d) = false).
  { unfold ZHooksSFacts.zlog, mz, Inflate.inflateEnd_m. cbv beta. rewrite ISC. destruct (is_window_blk s); reflexivity. }
  pose proof (zliftD_unit_tail ZHooksD.req_zc ZHooksD.G0 (fun hk => Inflate.inflateEnd_m hk s (ZIface.mkZCall [] 0 z))
                d _ g st Q ms RD H) as HZ.
  pose proof (proj2 (ZHooksSFacts.zliftZC_implM_nodeny raw_malloc raw_free psegsUS unit ZHooksD.req_zc ZHooksD.G0
                       (mz zghost) d st Q ms NODENY) HZ) as HZC.
  destruct (is_window_blk s) as [bw|] eqn:EW.
  - eapply (ZliftSKitP.zliftS_of_zc raw_malloc raw_free psegsUS unit ZHooksD.G0 mz d tt).
    + unfold mz, Inflate.inflateEnd_m. cbv beta. rewrite ISC, EW. reflexivity.
    + unfold mz, Inflate.inflateEnd_m. cbv beta. rewrite ISC, EW. reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + exact HZC.
  - eapply (ZliftSKitP.zliftS_of_zc raw_malloc raw_free psegsUS unit ZHooksD.G0 mz d tt).
    + unfold mz, Inflate.inflateEnd_m. cbv beta. rewrite ISC, EW. reflexivity.
    + unfold mz, Inflate.inflateEnd_m. cbv beta. rewrite ISC, EW. reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + exact HZC.
Qed.

 
 
 
 
Lemma seq_core3h : forall s s', InflateIeq.SEQ s s' ->
  is_mode s' = is_mode s /\ is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s.
Proof. intros s s' (E & _). unfold InflateIeq.icoreq in E. injection E. intros. repeat split; assumption. Qed.

Section Bridge.
  Context {rc : runConstT}.

  Lemma wr_at_subh : forall (m : mem) A n A' n', wr_at psegsUS m A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
    wr_at psegsUS m A' n'.
  Proof using.
    intros m A n A' n' (H0 & H1 & H) L1 L2 L3. split; [lia|]. split; [lia|]. intros j Hj.
    replace (A' + j) with (A + (A' - A + j)) by lia. apply H. lia.
  Qed.

   
  Lemma cell_rw_C8h : forall (m : mem) a v A n, MemRel.cell psegsUS m a 8 v -> wr_at psegsUS m A n -> A <= a -> a + 8 <= A + n ->
    rw_cells psegsUS m a [C8 (Z_to_bv 64 v)].
  Proof using.
    intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
    split; [apply (CellBridge.cell_ro_cells_C8 psegsUS); [exact C| lia| lia]|]. cbn. eapply wr_at_subh; [exact W| lia| lia| lia].
  Qed.
  Lemma cell_rw_C4h : forall (m : mem) a v A n, MemRel.cell psegsUS m a 4 v -> wr_at psegsUS m A n -> A <= a -> a + 4 <= A + n ->
    rw_cells psegsUS m a [C4 (Z_to_bv 64 v)].
  Proof using.
    intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
    split; [apply (CellBridge.cell_ro_cells_C4 psegsUS); [exact C| lia| lia]|]. cbn. eapply wr_at_subh; [exact W| lia| lia| lia].
  Qed.

  Theorem srep_end_bytes : forall hk (m : mem) L HA pv z s, 0 <= ZRepU.hk_hdr hk ->
    ZiRepU.srep_inf_h hk m L HA pv z s ->
    exists S W,
      rw_cells psegsUS m (pv + 56) (ZiEndWalkU.zs4_cells S (ZRepU.hk_za hk) (ZRepU.hk_zf hk) 0)
      /\ 0 < pv /\ pv mod 8 = 0
      /\ rw_cells psegsUS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (is_mode s))]
      /\ rw_cells psegsUS m (S + 88) [C8 (Z_to_bv 64 W)]
      /\ 0 < S /\ S + ZiCopyWalkU.IST_SIZE <= 2^47 /\ S mod 8 = 0
      /\ Inflate.inflateStateCheck s = false
      /\ (exists bS, L (is_self_blk s) = Some bS /\ S = blk_addr bS + ZRepU.hk_hdr hk
                     /\ S + ZiCopyWalkU.IST_SIZE <= blk_addr bS + blk_size bS)
      /\ match is_window_blk s with
         | Some bw => exists bW, L bw = Some bW /\ W = blk_addr bW + ZRepU.hk_hdr hk /\ bw <> is_self_blk s
         | None => W = 0
         end.
  Proof using.
    intros hk m L HA pv z s H0 (s' & (SQ & _) & S & W & h & SAt).
    destruct (seq_core3h s s' SQ) as (EMD & ESF & EWB).
    destruct SAt as (ZSr & GZ & SC & AR & WN & RG & BLK & WRb & APt & IV).
    destruct ZSr as (C1 & C2 & C3 & C4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & _).
    pose proof (IS6.is6_strm _ _ _ _ SC) as CSTRM. pose proof (IS6.is6_mode _ _ _ _ SC) as CMODE.
    pose proof (IS6.is6_window _ _ _ _ SC) as CWIN.
    cbn [ISLayout.q_strm ISLayout.q_window is_mode iset_head] in CSTRM, CMODE, CWIN. unfold Segs6u.s6u_segs in CSTRM, CMODE, CWIN.
    rewrite EMD in CMODE.
    destruct WRb as (WRS & _). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in WRS.
    destruct BLK as ((bS & LS & ES & RS) & GW).
    destruct IV as (S8 & (SLO & _) & SHI & WE & WP & _). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SHI, RS.
    destruct RG as (MR & _). unfold HEAD, SYNC in MR.
    rewrite ESF in LS. rewrite EWB in GW, WE.
    exists S, W.
    split; [apply ZiEndWalkUProof.zs4_cells_split; split; [exact C1| split; [exact C2| split; [exact C3| exact C4]]]|].
    split; [exact PV0|]. split; [exact PV8|].
    split.
    { apply ZiEndWalkUProof.strm_mode_split. split.
      - eapply cell_rw_C8h; [rewrite Z.add_0_r in CSTRM; exact CSTRM| exact WRS| lia| lia].
      - eapply cell_rw_C4h; [exact CMODE| exact WRS| lia| lia]. }
    split; [eapply cell_rw_C8h; [exact CWIN| exact WRS| lia| lia]|].
    split; [lia|]. split; [unfold ZiCopyWalkU.IST_SIZE; lia|]. split; [exact S8|].
    split.
    { unfold Inflate.inflateStateCheck. rewrite <- EMD. unfold HEAD, SYNC. apply orb_false_iff.
      split; apply Z.ltb_ge; lia. }
    split; [exists bS; split; [exact LS|]; split; [exact ES| unfold ZiCopyWalkU.IST_SIZE; lia]|].
    destruct (is_window_blk s) as [bw|] eqn:EWs; cbn [ZRepU.ogrant_at_hz] in GW.
    - destruct GW as (bW & LW & EW' & RW). exists bW. split; [exact LW|]. split; [exact EW'|].
      intros Ebw. subst bw. rewrite LS in LW. injection LW as <-.
      assert (WNZ : W <> 0) by (intros W0; apply (proj1 WE) in W0; discriminate W0).
      destruct (WP WNZ) as (_ & WL & _).
      destruct APt as (_ & AW). destruct (AW WNZ) as (_ & AWS).
      pose proof (Z.pow_pos_nonneg 2 (is_wbits s') ltac:(lia) ltac:(lia)).
      unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in AWS. lia.
    - exact GW.
  Qed.
End Bridge.

 
 
 
Section IEndU.
  Context {rc : runConstT}.

  Theorem iend_gz_spec_zSU : forall D, ZiEndWalkU.IE_STACK_U <= D ->
    @GzCloseCalleeS.iend_gz_spec_zS_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
      GzRepsC.gz_infrepC AddrUS.f_inflateEnd D.
  Proof using.
    intros D HD. unfold GzCloseCalleeS.iend_gz_spec_zS_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
           pv z s lo B A0 IR ISC IL LOC PRE.
    destruct PRE as (Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOCL & HS32 & HAN0 & HANT & HCFG & HIDS).
    subst tp.
    assert (EA0 : a0 = Z_to_bv 64 pv) by (rewrite <- A0; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
     
    destruct LOC as (k & Ik & Kk1 & Kk2 & KNF).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ k HR0 ltac:(apply in_or_app; right; exact Ik)) as KR.
    unfold RMalloc_iface.rblock_range in KR.
     
    destruct IR as (HA & SR).
    destruct (srep_end_bytes ZRepU.HK_ZC m _ HA pv z s ltac:(cbn; lia) SR)
      as (S & W & ZS & PV0 & PV8 & CS & CW & S0 & SH & S8 & ISC' & (bS & BS & ES & RS) & BW).
    cbn [ZRepU.hk_za ZRepU.hk_zf ZRepU.hk_hdr ZRepU.HK_ZC] in ZS, ES, BW. rewrite Z.add_0_r in ES.
    pose proof (LibBlkMap.bmap_In _ _ _ _ BS) as INS.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bS HR0 ltac:(apply in_or_app; right; exact INS)) as (RS1 & _).
    assert (BS' : exists bS0, LibBlkMap.bmap (DState.d_blocks d) LBL (is_self_blk s) = Some bS0 /\ S = blk_addr bS0)
      by (exists bS; auto).
    assert (BW' : match is_window_blk s with
                  | Some bw => exists bW, LibBlkMap.bmap (DState.d_blocks d) LBL bw = Some bW /\ W = blk_addr bW
                                          /\ bw <> is_self_blk s
                  | None => W = 0
                  end).
    { destruct (is_window_blk s) as [bw|]; [destruct BW as (bW & LW & EW & NE); exists bW; rewrite Z.add_0_r in EW; auto| exact BW]. }
    assert (NDF : List.NoDup (ZiEndWalkU.ie_frees s)) by exact (ie_nodup s (proj1 (NoDup_ListNoDup _) (proj1 IL))).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (OST : AddrUS.o_z_stream__state = 56) by (vm_compute; reflexivity).
    assert (IE0 : 0 <= ZiEndWalkU.IE_STACK_U) by (vm_compute; discriminate).
     
    apply iend_model; [exact ISC|].
    pose proof (@GzIEndWalkU.end_walkZ_gz_ok rc (RMallocE.rfree_stmt_of_e RF_freeE.rfree_spec_e) ZHooksD.req_zc) as E.
    unfold GzIEndWalkU.end_walkZ_gz in E.
    eapply implM_mono.
    { eapply (BrkKeepD.c_brk_keep_zliftD raw_malloc raw_free BrkKeepMalloc.brk_keeps_raw_malloc
                                         BrkKeepMalloc.brk_keeps_raw_free); [| exact HBRK].
      eapply E with (LB := LB) (LBL := LBL) (K := [k]) (lo := lo) (ab := B)
                    (errv := Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d))) (S := S) (W := W) (opq := 0) (mode := is_mode s).
      - exact HR0.
      - exact HL0.
      - exact HND.
      - exact HERR.
      - exact HAUX.
      - exact HMI.
      - exact HSTK.
      - exact HATL.
      - lia.
      - exact HSPB.
      - exact HB47.
      - exact HSP16.
      - reflexivity.
      - exact HRA.
      - exact HFRM.
      - exact ZS.
      - exact PV0.
      - unfold ZiCopyWalkU.ZS_SIZE. lia.
      - exact PV8.
      - right. right. exists k. split; [apply in_or_app; right; left; reflexivity| unfold ZiCopyWalkU.ZS_SIZE; lia].
      - intros k' [<-|[]]. split; [exact Ik|]. intros b Hb. exact (KNF b (proj1 (ie_gz_in s b) Hb)).
      - unfold ZiCopyWalkU.ZS_SIZE. lia.
      - exact CS.
      - exact CW.
      - exact S0.
      - exact SH.
      - exact S8.
      - right. right. exists bS. split; [apply in_or_app; right; exact INS| unfold ZiCopyWalkU.IST_SIZE in *; lia].
      - reflexivity.
      - exact ISC.
      - exact BS'.
      - exact BW'. }
    intros [zr d'] st' ms' [POST BRK']. cbv beta iota in POST |- *.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                      & EMS & FRM' & EZR & ED' & HP' & SO' & MI' & ST' & ERR' & AUX' & ZS' & RP').
    subst ms' d'.
    set (BL' := LibBlkMap.brems (ZiEndWalkU.ie_frees s) (DState.d_blocks d)) in *.
    set (LBL' := LibBlkMap.lrems (ZiEndWalkU.ie_frees s) (DState.d_blocks d) LBL) in *.
    destruct (dexit_fields d BL') as (DB & DT & DA & DSc & DC & DE).
     
    assert (AG : DrvAgree.magree psegsUS
                   (fun a => RMalloc_iface.rclient_addr (LB ++ LBL') (bv_unsigned sp) a
                             /\ ~ (pv + AddrUS.o_z_stream__state <= a < pv + AddrUS.o_z_stream__state + 8)) m m').
    { intros a Ha (Hc & Hx). exact (RP' a Ha Hc Hx). }
    unfold GzCloseCalleeS.callee_post. cbv beta iota.
    exists t0', t1', t2', (Z_to_bv 64 Z_OK), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', LBL'.
    split; [reflexivity|].
    split.
    {  
      unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      refine (conj _ (conj (conj FRM' BRK') (conj _ _))).
      - split; [exact MI'|]. split; [exact ST'|]. split; [exact AUX'|].
        split; [exact HP'|].
        split; [rewrite DB; exact (LibBlkMap.lbl_rel_rems _ _ _ HL0)|].
        split.
        {  
          unfold USpPres.rpres. intros a Ha Hcl Hx. apply RP'; [exact Ha| |].
          - destruct Hcl as [Hc1|[Hc1|(kb & Hkb & Hr)]]; [left; exact Hc1| right; left; exact Hc1|].
            apply in_app_or in Hkb. destruct Hkb as [HkbB|HkbL].
            + right. right. exists kb. split; [apply in_or_app; left; exact HkbB| exact Hr].
            + destruct (lrems_keep _ _ _ kb HL0 HND NDF HkbL) as [IN'|(b & Hb & Lb)].
              * right. right. exists kb. split; [apply in_or_app; right; exact IN'| exact Hr].
              * exfalso. apply Hx. left. left. exists b, kb. split; [exact (proj1 (ie_gz_in s b) Hb)|]. split; [exact Lb| exact Hr].
          - intros Hw. apply Hx. left. right. try rewrite OST in Hw. lia. }
        split.
        {  
          rewrite DT.
          eapply SysCellsP.sys_cells_magree; [exact AG| | exact HSYS]. intros a Ha. cbv beta. try rewrite OST.
          unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha. split.
          - right. left. split; [clear - Ha; lia|].
            unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD,
              RMallocRep.RGOT_SSP. clear - Ha; lia.
          - intros Hw. lia. }
        split.
        {  
          rewrite DT. exact ERR'. }
        split.
        {  
          assert (SCH' : SchedRepSU.sched_repSU m' d).
          { eapply SchedRepSU.sched_repSU_magree; [exact AG| | exact HSCH]. intros a Ha. cbv beta. try rewrite OST.
            unfold SchedRepSU.sched_fpSU, DUSImg.PAEF_BLOCK, DUSImg.PAEF_EXT in Ha. split.
            - right. left. split; [clear - Ha; lia|].
              unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO,
                RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. clear - Ha; lia.
            - intros Hw. lia. }
          eapply GzCallConcU.gzc_sched_dstateU; [exact SCH'| rewrite DSc; reflexivity| rewrite DA; reflexivity|
                                                rewrite DC; reflexivity]. }
         
        intros k' Hk'.
        destruct (lrems_keep _ _ _ k' HL0 HND NDF Hk') as [IN'|(b & Hb & Lb)]; [left; exact IN'| right].
        intros a Ha. left. exists b, k'. split; [exact (proj1 (ie_gz_in s b) Hb)|]. split; [exact Lb| exact Ha].
      - rewrite DB. exact (NoDup_brems _ _ HND).
      - unfold GzCallP.gz_ids_ok in *. destruct HIDS as [HID1 HID2]. rewrite DB, DA. split.
        + rewrite Forall_forall in *. intros x Hx. apply HID1. exact (brems_incl _ _ x Hx).
        + exact (NoDup_brems _ _ HID2). }
    split; [| exact I].
     
    unfold GzCloseCalleeS.freed_post.
    split; [exact DE|].
    split; [intros x; rewrite DB, (brems_lookup _ _ x HND), ie_gz_existsb; reflexivity|].
    split.
    { intros k0 Hk0 Hn.
      destruct (lrems_keep _ _ _ k0 HL0 HND NDF Hk0) as [IN'|(b & Hb & Lb)]; [exact IN'|].
      exfalso. exact (Hn b (proj1 (ie_gz_in s b) Hb) Lb). }
    intros x k0 Hx Hm. rewrite DB.
    rewrite (LibBlkMap.bmap_rems _ _ _ x HND ltac:(intros Hin; apply Hx; exact (proj1 (ie_gz_in s x) Hin)) HL0).
    exact Hm.
  Qed.
End IEndU.
