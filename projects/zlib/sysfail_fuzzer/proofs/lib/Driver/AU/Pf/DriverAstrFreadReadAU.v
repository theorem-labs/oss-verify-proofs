(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Cells Mem Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM DriverGzipFrames.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU LayoutA SAUSpFrame RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU SAU_s0kit AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFreadAU DriverAstrFreadDriverAU DriverAstrFreadRequestsAU DriverAstrFreadFiledAU
  DriverAstrFreadEarlyAU DriverAstrReadAU GzipReadIdleAU GzipGetcRegistrationAU DriverAstrRepAU DriverAstrScopedOperationAU GzipFreadInvokeAU GzipGetcCallerAU GzipGetcEffectSiteAU
  GzipFreadRejectInvokeAU GzipFreadRetryInvokeAU GzipGetcInvokeAU GzipReadFieldsAU GzipReadStaticCallAU GzipRuntimePinAU GzipLocaleAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation ret := (wz (AddrAUS.f_dsl_step+0x3a6c)).

Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem from_pinned D (depth:GzStackDepthsSA.GZERROR_STACK_SA<=D-64)
    (fits:D<=ARM_STACK_A-SAU_DS_FRAME) (read:forall n,0<n<=32768 -> forall g,DriverAstrReadAU.needs_read g ->
      GzipGetcInvokeAU.conditions g -> GzipReadStaticCallAU.at_handle_pinned resv (D-64) (GzipGetcRegistrationAU.read_handle g) n) :
  DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 40%N.
Proof.
  apply DriverAstrFreadAU.from_active_file.
  intros F FB R d s m c sv idx e g p ov size items a4 a5 a6 a7 rr re t0 t1 t2 t3 t4 t5 t6 fr fc
    ok top block fp len mem frame fake inv src form
    ([file [runtime eligible]] & mode & live & request) shape spills.
  destruct runtime as ((reserved & cursor & budget & run & kit) & steps & prior & cap).
  assert (deep:64<D) by (unfold GzStackDepthsSA.GZERROR_STACK_SA in depth;lia).
  assert (space:d_alloc_n d+9<2^31) by (unfold ARM_TICKS_MAX in budget;lia).
  assert (zero_retry:size*items=0 -> gz_again g<>0) by (destruct request;intuition lia).
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) mem) as [ordinary retained].
  destruct (GzipGetcCallerAU.source F FB R d s m c idx e g p ordinary inv src) as (la & lib & opened & hand).
  pose proof (GzipReadFieldsAU.have_range g (proj1 ((proj1 (proj2 (proj1 hand))) mode))) as have.
  assert (status:gz_again g=0 -> GzReadM.gz_serious g=false \/ 0<gz_have g).
  { intro idle. unfold DriverAstrFreadEarlyAU.stopped in live. destruct (GzReadM.gz_serious g);[right;intuition lia|auto]. }
  destruct (GzipGetcEffectSiteAU.environment F FB R d s m c sv g 0 len inv ltac:(lia) la lib opened steps prior cap file)
    as (bound & file_state).
  apply (DriverAstrFreadFiledAU.returned resv D F FB R d s m c sv idx e la lib p g ov size items rr re);
    try solve [eassumption|lia|nia|intros;assumption].
  destruct (GzipGetcCallerAU.ready resv F FB R d s m c la lib ret fc D GzReadPW2.GZREAD_TICKS_W ok top fp opened inv
    ltac:(lia) ltac:(unfold ARM_TICKS_MAX,GzReadPW2.GZREAD_TICKS_W in *;lia) form eq_refl reserved
    ltac:(exists m;split;[exact kit|apply ASpPresSAU.presFA_refl])) as [pre _].
  assert (buf:sbufs_cellsA m) by (unfold GzipGetcCallerAU.M.MemInvAo in opened;tauto).
  assert (env:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA R m) by (unfold GzipGetcCallerAU.M.MemInvAo in opened;tauto).
  assert (pin:GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m (wz RATP_A)).
  { apply GzipRuntimePinAU.make_pin.
    - exact (GzipLocaleAU.pin0_after (arm_ctxA F FB) (winArmSAU F FB) m m
        (ASpPresSAU.presFA_refl AInstanceFSAU.AI_SA _ _ m) (proj1 kit)).
    - exact (proj1 (SAU_s0kit.pfx_of_penv R m (proj1 env) (proj2 env))).
    - exact (proj2 kit). }
  pose proof (proj1 src) as ptr. pose proof (eligible mode) as conditions.
  assert (needed:DriverAstrReadAU.needs_read g).
  { split;[exact mode|]. unfold GzipReadIdleAU.stopped,DriverAstrFreadEarlyAU.stopped in *;tauto. }
  specialize (fun n width => read n width g needed conditions) as inner.
  unfold arm_regsSAU. destruct ov.
  - destruct shape as [-> ->]. destruct file_state as (fd & wf & errno).
    eapply (GzipFreadRejectInvokeAU.run resv D (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
      (ac_lo F) (ac_ab F) p g 4294967297 4294967296);try solve [eassumption|lia].
    intros gx dx sx Rx i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 frx fx mm lib' post keep hand'.
    unfold DriverAstrFreadFiledAU.public_post,arm_regsSAU.
    exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,frx,fx,mm,lib'.
    split;[reflexivity|]. split;[exact post|]. split;[exact keep|]. split;[exact (proj2 hand')|].
    split.
    { intro mode'. destruct ((proj1 (proj2 (proj1 hand'))) mode') as (rh & wq & ui & wb & copy).
      exact (conj (conj (proj1 (proj1 hand')) rh) (conj wq (conj ui copy))). }
    assert (empty:rw_cells psegsAUS mm AddrAUS.d_sc_io [CB 0 []]).
    { split;[split;[cbn;tauto|apply bytes_at_nil;split;apply Z.leb_le || apply Z.ltb_lt;reflexivity]|].
      unfold wr_at. split;[apply Z.leb_le;reflexivity|]. split;[apply Z.leb_le;reflexivity|].
      intros j within;cbn in within;lia. }
    split;[exact empty|]. split;[now exists []|]. split;reflexivity || lia.
  - destruct (Z.eq_dec (gz_again g) 0) as [idle|retry].
    + assert (width:0<size<=16 /\ 0<items<=4096) by (destruct request;[contradiction|nia]).
      assert (call:GzipReadStaticCallAU.at_handle_pinned resv (D-64) g (size*items)).
      { specialize (inner (size*items) ltac:(nia)). unfold GzipGetcRegistrationAU.read_handle in inner.
        now rewrite idle, Z.eqb_refl in inner. }
      eapply (GzipFreadInvokeAU.public_pinned resv F D (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
        (ac_lo F) (ac_ab F) p g size items);try solve [eassumption|apply status;assumption|lia].
      intros bs gx dx sx Rx i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 frx fx mm lib' post keep own blocks rep data ids window upper.
      unfold DriverAstrFreadFiledAU.public_post,arm_regsSAU.
      exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,frx,fx,mm,lib'.
      repeat first [reflexivity|eassumption|solve [intros _;assumption]|split].
    + assert (call:0<size*items -> GzipReadStaticCallAU.at_handle_pinned resv (D-64) (gz_error_m g 0 None None) (size*items)).
      { intro positive. specialize (inner (size*items) ltac:(lia)). unfold GzipGetcRegistrationAU.read_handle in inner.
        now rewrite (proj2 (Z.eqb_neq _ _) retry) in inner. }
      eapply (GzipFreadRetryInvokeAU.request_pinned resv F D (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
        (ac_lo F) (ac_ab F) p g size items);try solve [eassumption|lia].
      * intros Rx grew. change (fpA (arm_ctxA F FB) Rx).
        eapply AFpZoneSAU.fpA_fpk_minvc;[exact (actx_site_pushA F FB ok block)|exact ordinary|exact grew|exact fp].
      * intros bs gx dx sx Rx i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 frx fx mm lib' post keep own rep data window upper.
        unfold DriverAstrFreadFiledAU.public_post,arm_regsSAU.
        exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,frx,fx,mm,lib'.
        repeat first [reflexivity|eassumption|solve [intros _;assumption]|split].
Qed.

Theorem from_read D (depth:GzStackDepthsSA.GZERROR_STACK_SA<=D-64)
    (fits:D<=ARM_STACK_A-SAU_DS_FRAME) (child:GzipGetcInvokeAU.specification resv (D-64)) :
  DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 40%N.
Proof.
  apply (from_pinned D depth fits). intros n width g active conditions.
  exact (GzipReadStaticCallAU.from_public resv (D-64) _ n child).
Qed.
End Caller.
