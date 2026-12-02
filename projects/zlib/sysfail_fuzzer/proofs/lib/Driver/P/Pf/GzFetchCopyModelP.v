(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS SysState StrError GzErrorS GzReadM GzReadRun
  GzRunFacts GzRunS GzReadRunPf GzBytesL GzReadF2Keep GzRdErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadReadW GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma cm_ldres_fields : forall g rc g1, GzReadReadW.ldres g rc g1 ->
  gz_out g1 = gz_out g /\ gz_next g1 = gz_next g /\ gz_avail_in g1 = gz_avail_in g /\ gz_fd g1 = gz_fd g
  /\ gz_strm g1 = gz_strm g /\ gz_in g1 = gz_in g /\ gz_how g1 = gz_how g /\ gz_size g1 = gz_size g
  /\ gz_self g1 = gz_self g.
Proof.
  intros g rc g1 [(_ & [-> | [-> | ->]]) | (_ & g' & s & alloc & [-> | ->] & ->)];
    try (repeat split; reflexivity).
  all: destruct alloc; repeat split; reflexivity.
Qed.

 
Lemma cm_blks : forall g bo oo x n, gz_out g = Some (bo, oo) ->
  gz_blks (gz_set_have n (gz_set_out (Some (bo, x)) g)) = gz_blks g.
Proof. intros g bo oo x n E. unfold gz_blks. rewrite E. reflexivity. Qed.

 
Lemma cm_rhinv_copy_out : forall g bo oo bytes, GzReadM.gz_rhinv g -> gz_out g = Some (bo, oo) -> gz_next g = 0 ->
  Z.of_nat (length bytes) <= 2 * gz_size g ->
  GzReadM.gz_rhinv (gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g)).
Proof.
  intros g bo oo bytes RH EO EN LB.
  destruct RH as (M1 & H2 & O3 & H4 & H5 & R).
  split; [exact M1|]. split; [exact H2|].
  split.
  { destruct O3 as [(_ & _ & Eo) | (P & bi & ii & bo' & oo' & Ei & Li & Eo & Lo)].
    - rewrite EO in Eo. discriminate.
    - right. split; [exact P|]. rewrite EO in Eo. injection Eo as <- <-.
      exists bi, ii, bo, (GzReadM.write_at oo 0 bytes).
      split; [exact Ei|]. split; [exact Li|]. split; [reflexivity|].
      rewrite GzBytesL.len_write_at. exact Lo. }
  split; [change (0 <= Z.of_nat (length bytes)); lia|].
  split.
  { intros _. change (0 <= gz_next g /\ gz_next g + Z.of_nat (length bytes) <= 2 * gz_size g). rewrite EN. lia. }
  exact R.
Qed.

 
Lemma gf_copy_model : forall (d1 : DS) (g1 : gzst) (bo : N) (oo : list Z) (rc : Z) (bytes : list Z) (g1' : gzst)
    (gh2 : ZHooksS.zgS),
  GzReadM.gz_rhinv g1 -> GzReadRun.gz_wq g1 -> GzReadRun.gz_ui g1 -> GzReadRun.gz_msgok g1 -> GzReadRun.gz_rdWB g1 ->
  (SysState.desc_of (DslZlibS.zt_sys (DState.d_t d1)) (gz_fd g1) <> None ->
     SysState.s_size (DslZlibS.zt_sys (DState.d_t d1)) <= GzReadM.GZ_RD_FILE_MAX)
  /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))
  /\ - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d1) < 2 ^ 31 ->
  0 <= DState.d_alloc_n d1 -> DState.d_alloc_n d1 + 1 < 2 ^ 31 ->
  gz_how g1 = COPY -> gz_avail_in g1 = 0 -> gz_out g1 = Some (bo, oo) ->
  GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0)
      (GzReadM.gz_set_xfer (gz_have g1) 0 (gz_pos g1) (gz_skip g1) g1) (2 * gz_size g1) (ZHooksS.gs0 d1)
    = MRet ((rc, bytes, g1'), gh2) ->
  let g2 := gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1') in
  GzReadReadW.ldres (GzReadM.gz_set_xfer (gz_have g1) 0 (gz_pos g1) (gz_skip g1) g1) rc g1'
  /\ Z.of_nat (length bytes) <= 2 * gz_size g1
  /\ GzReadM.gz_rhinv g2 /\ GzReadRun.gz_wq g2 /\ GzReadRun.gz_ui g2 /\ GzReadRun.gz_msgok g2 /\ GzReadRun.gz_rdWB g2
  /\ (gz_how g2 = COPY -> gz_avail_in g2 = 0)
  /\ (forall d' : DS, DslZlibS.zt_sys (DState.d_t d') = ZHooksS.gs_sys gh2 ->
        DslZlibS.zt_errno (DState.d_t d') = ZHooksS.gs_errno gh2 ->
        (SysState.desc_of (DslZlibS.zt_sys (DState.d_t d')) (gz_fd g2) <> None ->
           SysState.s_size (DslZlibS.zt_sys (DState.d_t d')) <= GzReadM.GZ_RD_FILE_MAX)
        /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d'))
        /\ - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d') < 2 ^ 31)
  /\ gz_self g2 = gz_self g1
  /\ exists kept, Permutation (gz_blks g2) kept
       /\ (forall b, In b kept -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b).
Proof.
  intros d1 g1 bo oo rc bytes g1' gh2 RH WQ UI MO WB (F1 & SW1 & ER1) T0 TB HC HA HO EL. cbv zeta.
   
  assert (HI1 : GzReadSkipW.INVW g1) by exact (conj (conj RH MO) (conj WB (conj WQ UI))).
  assert (HIx : GzReadSkipW.INVW (GzReadM.gz_set_xfer (gz_have g1) 0 (gz_pos g1) (gz_skip g1) g1)).
  { pose proof RH as (_ & _ & _ & R4 & R5 & _ & _ & R8 & _).
    apply GzReadReadW.rdl_INVW_xfer; [exact HI1 | exact R4 | | exact R8].
    intros Hh. destruct (R5 Hh) as (N0 & N1). split; lia. }
  set (gx := GzReadM.gz_set_xfer (gz_have g1) 0 (gz_pos g1) (gz_skip g1) g1) in *.
  assert (L0 : 0 <= 2 * gz_size g1) by (pose proof RH as (_ & _ & R3 & _); destruct R3 as [(-> & _)|(P & _)]; lia).
   
  pose proof (GzReadReadW.rdl_load_runLd ZHooksD.G0 gx (2 * gz_size g1) (gz_blks gx) L0
                (GzReadSkipW.INVW_msgok gx HIx) (GzReadSkipW.INVW_path gx HIx) (Permutation_refl _)) as RUN.
  destruct (RUN (ZHooksS.gs0 d1) SW1) as (a & gh' & es & E & _ & _ & _ & EVOK & _ & NT & _ & _ & SW2 & HR).
  rewrite EL in E. injection E as Ea Eg. subst a gh'.
  destruct HR as (PK & LB & LD). cbn [fst snd] in PK, LB, LD.
  pose proof (cm_ldres_fields gx rc g1' LD) as (FO & FN & FA & FF & FS & FI & FH & FZ & FSL).
  assert (HI' : GzReadSkipW.INVW g1').
  { destruct LD as [(_ & G) | (_ & g' & s & alloc & G & ->)].
    - exact (proj1 (GzReadReadW.rdl_ldres0 gx g1' HIx G)).
    - exact (proj1 (GzReadReadW.rdl_ldres1 gx g' s alloc HIx G)). }
  destruct HI' as ((RH' & MO') & (WB' & WQ' & UI')).
  assert (Eout : gz_out g1' = Some (bo, oo)) by (rewrite FO; exact HO).
  split; [exact LD|].
  split; [exact LB|].
  split.
  { apply cm_rhinv_copy_out; [exact RH' | exact Eout | rewrite FN; reflexivity | rewrite FZ; exact LB]. }
  split; [exact WQ'|]. split; [exact UI'|]. split; [exact MO'|]. split; [exact WB'|].
  split; [intros _; change (gz_avail_in g1' = 0); rewrite FA; exact HA|].
  split.
  { intros d' ES EE. rewrite ES, EE.
    pose proof (GzReadF2Keep.load_rr ZHooksD.G0 gx (2 * gz_size g1) (ZHooksS.gs0 d1) (rc, bytes, g1') gh2 EL)
      as (RS & RD).
    split; [| split].
    - intros Dn. rewrite RS. apply F1. intros Dn0. apply Dn.
      change (SysState.desc_of (ZHooksS.gs_sys gh2) (gz_fd g1') = None). rewrite FF. exact (RD Dn0).
    - exact SW2.
    - exact (GzRdErrno.load_ek ZHooksD.G0 gx (2 * gz_size g1) (ZHooksS.gs0 d1) (rc, bytes, g1') gh2 ER1 EL). }
  split; [change (gz_self g1' = gz_self g1); rewrite FSL; reflexivity|].
  exists (GzRunS.gz_kept (gz_blks gx) es). split.
  - rewrite (cm_blks g1' bo oo _ _ Eout). exact PK.
  - intros b Hb. destruct (GzRunFacts.gz_kept_incl es (gz_blks gx) b Hb) as [I|I].
    + left. unfold gx in I. rewrite GzReadReadW.rdl_blks_xfer in I. exact I.
    + right.
      assert (TB' : ZHooksS.gs_tick (ZHooksS.gs0 d1) + Z.of_nat (GzRunS.gz_ntick es) < 2 ^ 31).
      { change (ZHooksS.gs_tick (ZHooksS.gs0 d1)) with (DState.d_alloc_n d1).
        unfold GzReadRunPf.n_rc1 in NT. cbn [fst] in NT. destruct (rc =? -1); lia. }
      exact (GzLiftSeqP.gzl_granted_ge es (ZHooksS.gs_tick (ZHooksS.gs0 d1)) (gz_blks gx) [] EVOK T0 TB' b I).
Qed.
