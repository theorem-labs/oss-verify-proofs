(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeep BrkKeepD BrkKeepMalloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_ifaceP RMallocE RF_freeE SchedRepSU GzCallConcU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u DS6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiEndWalkU ZiEndWalkUProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdRawU ZdModelU ZdEndRawU ZdEndWalkZU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzIEndU GzDEndWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts GzCloseM GzCloseCalleeS GzCloseWCalleeS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP ZliftSKitP SysCellsP TrampSysStmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DSZ := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition hptr (L : N -> option block) (hdr : Z) (ob : option N) (P : Z) : Prop :=
  match ob with
  | Some b => exists blk, L b = Some blk /\ P = blk_addr blk + hdr
  | None => P = 0
  end.

 
Lemma ids_ne_apart : forall (L : N -> option block) b1 b2 blk1 blk2 A1 A2 n1 n2 hdr,
  L b1 = Some blk1 -> L b2 = Some blk2 -> A1 = blk_addr blk1 + hdr -> A2 = blk_addr blk2 + hdr -> 0 < n1 -> 0 < n2 ->
  (A1 + n1 <= A2 \/ A2 + n2 <= A1) -> b1 <> b2.
Proof. intros L b1 b2 blk1 blk2 A1 A2 n1 n2 hdr H1 H2 E1 E2 N1 N2 AP E. subst b2. rewrite H1 in H2. injection H2 as <-. lia. Qed.

 
Lemma all_apart_in : forall a n r, ZdRepU.all_apart ((a, n) :: r) -> forall b k, In (b, k) r -> a + n <= b \/ b + k <= a.
Proof. intros a n r [F _] b k Hin. rewrite Forall_forall in F. exact (F (b, k) Hin). Qed.
Lemma all_apart_tl : forall x r, ZdRepU.all_apart (x :: r) -> ZdRepU.all_apart r.
Proof. intros [a n] r [_ T]. exact T. Qed.

Section B.
  Context {rc : runConstT}.

   
  Theorem srep_dend_bytes : forall hk (m : mem) L HA pv z ds, 0 <= ZRepU.hk_hdr hk ->
    ZdRepU.srep_def_h hk m L HA pv z ds ->
    exists S PB HD PR WN,
      rw_cells psegsUS m (pv + 56) (ZiEndWalkU.zs4_cells S (ZRepU.hk_za hk) (ZRepU.hk_zf hk) 0)
      /\ 0 < pv /\ pv mod 8 = 0
      /\ rw_cells psegsUS m S [C8 (Z_to_bv 64 pv)] /\ rw_cells psegsUS m (S + 8) [C4 (Z_to_bv 64 (ds_status ds))]
      /\ rw_cells psegsUS m (S + 16) [C8 (Z_to_bv 64 PB)] /\ rw_cells psegsUS m (S + 96) [C8 (Z_to_bv 64 WN)]
      /\ rw_cells psegsUS m (S + 112) [C8 (Z_to_bv 64 PR)] /\ rw_cells psegsUS m (S + 120) [C8 (Z_to_bv 64 HD)]
      /\ 0 < S /\ S + 5968 <= 2^47 /\ S mod 8 = 0
      /\ Deflate.deflateStateCheck ds = false /\ -2^31 <= ds_status ds < 2^31
      /\ (exists bS, L (ds_self_blk ds) = Some bS /\ S = blk_addr bS + ZRepU.hk_hdr hk /\ S + 5968 <= blk_addr bS + blk_size bS)
      /\ hptr L (ZRepU.hk_hdr hk) (ds_pending_buf_blk ds) PB /\ hptr L (ZRepU.hk_hdr hk) (ds_head_blk ds) HD
      /\ hptr L (ZRepU.hk_hdr hk) (ds_prev_blk ds) PR /\ hptr L (ZRepU.hk_hdr hk) (ds_window_blk ds) WN
      /\ List.NoDup (GzDEndWalkU.de_frees ds).
  Proof using.
    intros hk m L HA pv z ds H0 (ds' & DQ & S0' & R4 & [CHK MR] & _).
    destruct S0' as (S & p & gh & SAt).
    destruct SAt as (ZSr & PSTRM & S0 & S8 & SH & GZ & SC & ARr & TLr & RG & DZ & DB8 & WAr & PAr & HDr & PBr & BLK & WRb & APt & DIv).
    destruct ZSr as (C1 & C2 & C3 & C4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & _).
    destruct WRb as (WRS & _). unfold DS6u.ds6u_SIZE in WRS.
    destruct BLK as ((bS & LS & ES & RS) & (iw & EWi & (bw & LW & EWa & RW)) & (ip & EPi & (bp & LP & EPa & RP))
                     & (ih & EHi & (bh & LH & EHa & RH)) & (ib & EBi & (bb & LBb & EBa & RB)) & _).
    unfold DS6u.ds6u_SIZE in RS.
    destruct DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SLO & SHI & _). unfold DS6u.ds6u_SIZE in SHI.
    destruct RG as (STR & _).
    destruct DZ as (WB & HB & WS & _ & HS & _ & _ & LS6 & _ & AW & AP & AH & ABf & _).
    assert (EST : ds_status ds' = ds_status ds) by ZdTwinU.deq_eq DQ.
    assert (ESF : ds_self_blk ds' = ds_self_blk ds) by ZdTwinU.deq_eq DQ.
    assert (EW : ds_window_blk ds' = ds_window_blk ds) by ZdTwinU.deq_eq DQ.
    assert (EP : ds_prev_blk ds' = ds_prev_blk ds) by ZdTwinU.deq_eq DQ.
    assert (EH : ds_head_blk ds' = ds_head_blk ds) by ZdTwinU.deq_eq DQ.
    assert (EB : ds_pending_buf_blk ds' = ds_pending_buf_blk ds) by ZdTwinU.deq_eq DQ.
    rewrite ESF in LS. rewrite EW in EWi. rewrite EP in EPi. rewrite EH in EHi. rewrite EB in EBi. rewrite EST in STR.
    pose proof (DS6u.ds6u_strm _ _ _ _ SC) as CSTRM. pose proof (DS6u.ds6u_status _ _ _ _ SC) as CSTAT.
    pose proof (DS6u.ds6u_pending_buf _ _ _ _ SC) as CPB. pose proof (DS6u.ds6u_window _ _ _ _ SC) as CWN.
    pose proof (DS6u.ds6u_prev _ _ _ _ SC) as CPR. pose proof (DS6u.ds6u_head _ _ _ _ SC) as CHD.
    unfold Segs6u.s6u_segs in CSTRM, CSTAT, CPB, CWN, CPR, CHD.
    rewrite PSTRM in CSTRM. cbn [ds_status set_gzhead] in CSTAT. rewrite EST in CSTAT.
     
    assert (EF : GzDEndWalkU.de_frees ds = [ib; ih; ip; iw; ds_self_blk ds])
      by (unfold GzDEndWalkU.de_frees; rewrite EWi, EPi, EHi, EBi; reflexivity).
    pose proof (Z.pow_pos_nonneg 2 (ds_w_bits ds') ltac:(lia) ltac:(lia)) as PW.
    pose proof (Z.pow_pos_nonneg 2 (ds_hash_bits ds') ltac:(lia) ltac:(lia)) as PH.
    pose proof (Z.pow_pos_nonneg 2 (ds_hash_bits ds' - 1) ltac:(lia) ltac:(lia)) as PL.
    assert (NW : 0 < arr_len (ds_window ds')) by lia. assert (NP : 0 < 2 * arr_len (ds_prev ds')) by lia.
    assert (NH : 0 < 2 * arr_len (ds_head ds')) by lia. assert (NB : 0 < arr_len (ds_pending_buf ds')) by lia.
    assert (NS : 0 < DS6u.ds6u_SIZE) by (unfold DS6u.ds6u_SIZE; lia).
    unfold ZdRepU.dsk_apart in APt. apply all_apart_tl in APt.
    pose proof (all_apart_in _ _ _ APt) as AS_. apply all_apart_tl in APt.
    pose proof (all_apart_in _ _ _ APt) as AW_. apply all_apart_tl in APt.
    pose proof (all_apart_in _ _ _ APt) as AP_. apply all_apart_tl in APt.
    pose proof (all_apart_in _ _ _ APt) as AH_.
    assert (NDF : List.NoDup (GzDEndWalkU.de_frees ds)).
    { rewrite EF.
      constructor; [| constructor; [| constructor; [| constructor; [| constructor; [| constructor]]]]].
      - intros [E|[E|[E|[E|[]]]]].
        + exact (ids_ne_apart L ih ib bh bb _ _ _ _ _ LH LBb EHa EBa NH NB (AH_ _ _ (or_introl eq_refl)) E).
        + exact (ids_ne_apart L ip ib bp bb _ _ _ _ _ LP LBb EPa EBa NP NB (AP_ _ _ (or_intror (or_introl eq_refl))) E).
        + exact (ids_ne_apart L iw ib bw bb _ _ _ _ _ LW LBb EWa EBa NW NB
                   (AW_ _ _ (or_intror (or_intror (or_introl eq_refl)))) E).
        + exact (ids_ne_apart L (ds_self_blk ds) ib bS bb _ _ _ _ _ LS LBb ES EBa NS NB
                   (AS_ _ _ (or_intror (or_intror (or_intror (or_introl eq_refl))))) E).
      - intros [E|[E|[E|[]]]].
        + exact (ids_ne_apart L ip ih bp bh _ _ _ _ _ LP LH EPa EHa NP NH (AP_ _ _ (or_introl eq_refl)) E).
        + exact (ids_ne_apart L iw ih bw bh _ _ _ _ _ LW LH EWa EHa NW NH (AW_ _ _ (or_intror (or_introl eq_refl))) E).
        + exact (ids_ne_apart L (ds_self_blk ds) ih bS bh _ _ _ _ _ LS LH ES EHa NS NH
                   (AS_ _ _ (or_intror (or_intror (or_introl eq_refl)))) E).
      - intros [E|[E|[]]].
        + exact (ids_ne_apart L iw ip bw bp _ _ _ _ _ LW LP EWa EPa NW NP (AW_ _ _ (or_introl eq_refl)) E).
        + exact (ids_ne_apart L (ds_self_blk ds) ip bS bp _ _ _ _ _ LS LP ES EPa NS NP (AS_ _ _ (or_intror (or_introl eq_refl))) E).
      - intros [E|[]].
        exact (ids_ne_apart L (ds_self_blk ds) iw bS bw _ _ _ _ _ LS LW ES EWa NS NW (AS_ _ _ (or_introl eq_refl)) E).
      - intros []. }
    exists S, (DSLayout.p_pending_buf p), (DSLayout.p_head p), (DSLayout.p_prev p), (DSLayout.p_window p).
    split; [apply ZiEndWalkUProof.zs4_cells_split; split; [exact C1| split; [exact C2| split; [exact C3| exact C4]]]|].
    split; [exact PV0|]. split; [exact PV8|].
    split; [eapply GzIEndU.cell_rw_C8h; [rewrite Z.add_0_r in CSTRM; exact CSTRM| exact WRS| lia| lia]|].
    split; [eapply GzIEndU.cell_rw_C4h; [exact CSTAT| exact WRS| lia| lia]|].
    split; [eapply GzIEndU.cell_rw_C8h; [exact CPB| exact WRS| lia| lia]|].
    split; [eapply GzIEndU.cell_rw_C8h; [exact CWN| exact WRS| lia| lia]|].
    split; [eapply GzIEndU.cell_rw_C8h; [exact CPR| exact WRS| lia| lia]|].
    split; [eapply GzIEndU.cell_rw_C8h; [exact CHD| exact WRS| lia| lia]|].
    split; [exact S0|]. split; [lia|]. split; [exact S8|].
    split; [exact CHK|]. split; [exact STR|].
    split; [exists bS; split; [exact LS|]; split; [exact ES| lia]|].
    split; [unfold hptr; rewrite EBi; exists bb; split; [exact LBb| exact EBa]|].
    split; [unfold hptr; rewrite EHi; exists bh; split; [exact LH| exact EHa]|].
    split; [unfold hptr; rewrite EPi; exists bp; split; [exact LP| exact EPa]|].
    split; [unfold hptr; rewrite EWi; exists bw; split; [exact LW| exact EWa]|].
    exact NDF.
  Qed.

  Lemma hptr_dptrZ : forall bl LBL ob P, hptr (bmap bl LBL) 0 ob P -> GzDEndWalkU.dptr bl LBL ob P.
  Proof using. intros bl LBL [b|] P H; cbn in H |- *; [destruct H as (blk & E1 & E2); exists blk; rewrite Z.add_0_r in E2; auto| exact H]. Qed.

End B.

 
 
 
Lemma de_gz_in : forall ds b, In b (GzDEndWalkU.de_frees ds) <-> In b (gz_def_blks ds).
Proof.
  intros ds b. unfold GzDEndWalkU.de_frees, gz_def_blks, gz_oblk, oblk.
  destruct (ds_pending_buf_blk ds), (ds_head_blk ds), (ds_prev_blk ds), (ds_window_blk ds); cbn; tauto.
Qed.

Lemma existsb_eqb_iff : forall x l1 l2, (forall y, In y l1 <-> In y l2) -> existsb (N.eqb x) l1 = existsb (N.eqb x) l2.
Proof.
  intros x l1 l2 H.
  destruct (existsb (N.eqb x) l1) eqn:E1, (existsb (N.eqb x) l2) eqn:E2; try reflexivity; exfalso.
  - apply existsb_exists in E1. destruct E1 as (y & Hy & Ey). apply N.eqb_eq in Ey. subst y.
    assert (T : existsb (N.eqb x) l2 = true) by (apply existsb_exists; exists x; split; [apply H; exact Hy| apply N.eqb_refl]).
    rewrite T in E2. discriminate E2.
  - apply existsb_exists in E2. destruct E2 as (y & Hy & Ey). apply N.eqb_eq in Ey. subst y.
    assert (T : existsb (N.eqb x) l1 = true) by (apply existsb_exists; exists x; split; [apply H; exact Hy| apply N.eqb_refl]).
    rewrite T in E1. discriminate E1.
Qed.

 
 
 
 
Lemma dend_model : forall (d : DSZ) (ds : deflate_state) (z : ZIface.zstrm) st Q ms,
  Deflate.deflateStateCheck ds = false ->
  implM psegsUS (zliftD raw_malloc raw_free ZHooksD.req_zc ZHooksD.G0
                   (fun hk => Deflate.deflateEnd_m hk ds (ZIface.mkZCall [] 0 z)) d) st
    (fun r st' ms' => Q (tt, snd r) st' ms') ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzCloseM.gzc_strm_end hk (GzDef z ds)) d) st Q ms.
Proof.
  intros d ds z st Q ms CHK H.
  set (mz := fun (G : Type) (zh : ZIface.zhooks G) =>
               ZIface.sbind (Deflate.deflateEnd_m zh ds (ZIface.mkZCall [] 0 z)) (fun _ => ZIface.sret tt)).
  change (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzCloseM.gzc_strm_end hk (GzDef z ds)) d)
    with (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => mz ZHooksS.zgS (ZHooksS.gh_z hk)) d).
  pose proof (GzDEndWalkU.deflateEnd_run ZHooksD.req_zc ZHooksD.G0 ds (ZIface.mkZCall [] 0 z)
                (mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []) CHK) as RD.
  assert (NODENY : ZHooksS.has_deny (ZHooksSFacts.zlog ZHooksD.req_zc ZHooksD.G0 (mz zghost) d) = false).
  { unfold ZHooksSFacts.zlog, mz. cbv beta. unfold ZIface.sbind. cbv beta. rewrite RD. cbn [zg_log].
    rewrite app_nil_r. unfold ZLogFacts.dend_frees, ZLogFacts.ofree.
    destruct (ds_pending_buf_blk ds), (ds_head_blk ds), (ds_prev_blk ds), (ds_window_blk ds); reflexivity. }
  pose proof (GzIEndU.zliftD_unit_tail ZHooksD.req_zc ZHooksD.G0 (fun hk => Deflate.deflateEnd_m hk ds (ZIface.mkZCall [] 0 z))
                d _ _ st Q ms RD H) as HZ.
  pose proof (proj2 (ZHooksSFacts.zliftZC_implM_nodeny raw_malloc raw_free psegsUS unit ZHooksD.req_zc ZHooksD.G0
                       (mz zghost) d st Q ms NODENY) HZ) as HZC.
  clear RD NODENY HZ H.
  destruct (ds_pending_buf_blk ds) eqn:E1, (ds_head_blk ds) eqn:E2, (ds_prev_blk ds) eqn:E3, (ds_window_blk ds) eqn:E4;
    (eapply (ZliftSKitP.zliftS_of_zc raw_malloc raw_free psegsUS unit ZHooksD.G0 mz d tt);
     [ unfold mz, Deflate.deflateEnd_m; cbv beta; rewrite CHK; unfold Deflate.deflateEnd_core, Deflate.try_free;
       rewrite ?E1, ?E2, ?E3, ?E4; reflexivity
     | unfold mz, Deflate.deflateEnd_m; cbv beta; rewrite CHK; unfold Deflate.deflateEnd_core, Deflate.try_free;
       rewrite ?E1, ?E2, ?E3, ?E4; reflexivity
     | reflexivity| reflexivity| reflexivity| reflexivity| exact HZC ]).
Qed.

 
 
 
Section DEndU.
  Context {rc : runConstT}.

  Theorem dend_gz_spec_zSU : forall D, GzDEndWalkU.DE_STACK_U <= D ->
    @GzCloseWCalleeS.dend_gz_spec_zS_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
      GzRepsC.gz_defrepC AddrUS.f_deflateEnd D.
  Proof using.
    intros D HD. unfold GzCloseWCalleeS.dend_gz_spec_zS_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
           pv z ds lo B A0 IR CHK IL LOC PRE.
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
    destruct (srep_dend_bytes ZRepU.HK_ZC m _ HA pv z ds ltac:(cbn; lia) SR)
      as (S & PB & HDp & PR & WN & ZS & PV0 & PV8 & CS & CST & C16 & C96 & C112 & C120 & S0 & SH & S8 & CHK' & STR
          & (bS & BS & ES & RS) & DPB & DHD & DPR & DWN & NDF).
    cbn [ZRepU.hk_za ZRepU.hk_zf ZRepU.hk_hdr ZRepU.HK_ZC] in ZS, ES, DPB, DHD, DPR, DWN. rewrite Z.add_0_r in ES.
    assert (BS' : exists bS0, LibBlkMap.bmap (DState.d_blocks d) LBL (ds_self_blk ds) = Some bS0 /\ S = blk_addr bS0
                              /\ S + 5968 <= blk_addr bS0 + blk_size bS0) by (exists bS; auto).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (DE0 : 0 <= GzDEndWalkU.DE_STACK_U) by (vm_compute; discriminate).
     
    apply dend_model; [exact CHK|].
    pose proof (@GzDEndWalkU.dend_walkZ_gz_ok rc (RMallocE.rfree_stmt_of_e RF_freeE.rfree_spec_e) ZHooksD.req_zc) as E.
    unfold GzDEndWalkU.dend_walkZ_gz in E.
    eapply implM_mono.
    { eapply (BrkKeepD.c_brk_keep_zliftD raw_malloc raw_free BrkKeepMalloc.brk_keeps_raw_malloc
                                         BrkKeepMalloc.brk_keeps_raw_free); [| exact HBRK].
      eapply E with (LB := LB) (LBL := LBL) (K := [k]) (lo := lo) (ab := B)
                    (errv := Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d))) (S := S) (opq := 0)
                    (PB := PB) (HD := HDp) (PR := PR) (WN := WN).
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
      - reflexivity.
      - exact ZS.
      - exact PV0.
      - lia.
      - exact PV8.
      - right. right. exists k. split; [apply in_or_app; right; left; reflexivity| lia].
      - intros k' [<-|[]]. split; [exact Ik|]. intros b Hb. exact (KNF b (proj1 (de_gz_in ds b) Hb)).
      - lia.
      - left. lia.
      - exact CS.
      - exact CST.
      - exact C16.
      - exact C96.
      - exact C112.
      - exact C120.
      - exact S0.
      - exact SH.
      - exact S8.
      - exact CHK.
      - exact STR.
      - exact BS'.
      - exact (hptr_dptrZ _ _ _ _ DPB).
      - exact (hptr_dptrZ _ _ _ _ DHD).
      - exact (hptr_dptrZ _ _ _ _ DPR).
      - exact (hptr_dptrZ _ _ _ _ DWN).
      - exact NDF. }
    intros [zr d'] st' ms' [POST BRK']. cbv beta iota in POST |- *.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                      & EMS & EZR & ED' & HP' & SO' & MI' & ST' & ERR' & AUX' & ZS' & RP').
    subst ms' d'.
    set (BL' := LibBlkMap.brems (GzDEndWalkU.de_frees ds) (DState.d_blocks d)) in *.
    set (LBL' := LibBlkMap.lrems (GzDEndWalkU.de_frees ds) (DState.d_blocks d) LBL) in *.
    destruct (GzIEndU.dexit_fields d BL') as (DB & DT & DA & DSc & DC & DE).
    assert (AG : DrvAgree.magree psegsUS
                   (fun a => RMalloc_iface.rclient_addr (LB ++ LBL') (bv_unsigned sp) a /\ ~ (pv + 56 <= a < pv + 64)) m m').
    { intros a Ha (Hc & Hx). exact (RP' a Ha Hc Hx). }
    unfold GzCloseCalleeS.callee_post. cbv beta iota.
    exists t0', t1', t2', (Z_to_bv 64 (zr_rc zr)), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m', LBL'.
    split; [reflexivity|].
    split.
    {  
      unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      refine (conj _ (conj (conj HFRM BRK') (conj _ _))).
      - split; [exact MI'|]. split; [exact ST'|]. split; [exact AUX'|].
        split; [exact HP'|].
        split; [rewrite DB; exact (LibBlkMap.lbl_rel_rems _ _ _ HL0)|].
        split.
        {  
          unfold USpPres.rpres. intros a Ha Hcl Hx. apply RP'; [exact Ha| |].
          - destruct Hcl as [Hc1|[Hc1|(kb & Hkb & Hr)]]; [left; exact Hc1| right; left; exact Hc1|].
            apply in_app_or in Hkb. destruct Hkb as [HkbB|HkbL].
            + right. right. exists kb. split; [apply in_or_app; left; exact HkbB| exact Hr].
            + destruct (GzIEndU.lrems_keep _ _ _ kb HL0 HND NDF HkbL) as [IN'|(b & Hb & Lb)].
              * right. right. exists kb. split; [apply in_or_app; right; exact IN'| exact Hr].
              * exfalso. apply Hx. left. left. exists b, kb. split; [exact (proj1 (de_gz_in ds b) Hb)|]. split; [exact Lb| exact Hr].
          - intros Hw. apply Hx. left. right. exact Hw. }
        split.
        {  
          rewrite DT.
          eapply SysCellsP.sys_cells_magree; [exact AG| | exact HSYS]. intros a Ha. cbv beta.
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
          { eapply SchedRepSU.sched_repSU_magree; [exact AG| | exact HSCH]. intros a Ha. cbv beta.
            unfold SchedRepSU.sched_fpSU, DUSImg.PAEF_BLOCK, DUSImg.PAEF_EXT in Ha. split.
            - right. left. split; [clear - Ha; lia|].
              unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO,
                RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. clear - Ha; lia.
            - intros Hw. lia. }
          eapply GzCallConcU.gzc_sched_dstateU; [exact SCH'| rewrite DSc; reflexivity| rewrite DA; reflexivity|
                                                rewrite DC; reflexivity]. }
         
        intros k' Hk'.
        destruct (GzIEndU.lrems_keep _ _ _ k' HL0 HND NDF Hk') as [IN'|(b & Hb & Lb)]; [left; exact IN'| right].
        intros a Ha. left. exists b, k'. split; [exact (proj1 (de_gz_in ds b) Hb)|]. split; [exact Lb| exact Ha].
      - rewrite DB. exact (GzIEndU.NoDup_brems _ _ HND).
      - unfold GzCallP.gz_ids_ok in *. destruct HIDS as [HID1 HID2]. rewrite DB, DA. split.
        + rewrite Forall_forall in *. intros x Hx. apply HID1. exact (GzIEndU.brems_incl _ _ x Hx).
        + exact (GzIEndU.NoDup_brems _ _ HID2). }
    split; [| exact I].
     
    unfold GzCloseCalleeS.freed_post.
    split; [exact DE|].
    split; [intros x; rewrite DB, (GzIEndU.brems_lookup _ _ x HND), (existsb_eqb_iff x _ _ (de_gz_in ds)); reflexivity|].
    split.
    { intros k0 Hk0 Hn.
      destruct (GzIEndU.lrems_keep _ _ _ k0 HL0 HND NDF Hk0) as [IN'|(b & Hb & Lb)]; [exact IN'|].
      exfalso. exact (Hn b (proj1 (de_gz_in ds b) Hb) Lb). }
    intros x k0 Hx Hm. rewrite DB.
    rewrite (LibBlkMap.bmap_rems _ _ _ x HND ltac:(intros Hin; apply Hx; exact (proj1 (de_gz_in ds x) Hin)) HL0).
    exact Hm.
  Qed.
End DEndU.
