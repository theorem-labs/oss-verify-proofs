(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr RunConst Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmLocalKitSA ArmFrameKitSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
Import ListNotations.
Local Open Scope Z_scope.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module RT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation zeros := [Z_to_bv 8 0;Z_to_bv 8 0].
Section OpenSlot.
Context {rc:runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Lemma keep_frame P P' F FB R R' d d' s s' m m' c c' sv j cl :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  (j=96 \/ j=100) -> cells_size cl=16%nat -> LK.arm_slotA P HP AI F FB R d s m c sv (8*j) j cl zeros ->
  fpA F R' -> MemInvAc P' HP AI (arm_ctxA F FB) R' d' s' m' c' ->
  presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' ->
  (exists lo mid,dframeA F FB lo mid sv m') ->
  LK.arm_slotA P' HP AI F FB R' d' s' m' c' sv (8*j) j cl zeros.
Proof.
  intros AOK ESP BK LSV J SZ (FPA & MC0 & (lo & mid & DF) & REST & C & SH) FP' MC PV DF1.
  assert (SLOT:LK.slot_okA (8*j) 16 j 2) by (destruct J as [->| ->];vm_compute;intuition congruence).
    destruct (ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (SITE & _ & _ & INF).
    assert (AP : FB <> ac_fr F /\ (FB + 1024 <= V_A F \/ V_A F + SAU_V_SIZE <= FB)).
    { destruct MC as (LA & LBL & errv & MO).
      eapply (ArmFrameKitSA.arm_fb_apartSA P' HP AI); [exact AOK| exact MO]. }
    destruct AP as (_ & APV).
     
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & _).
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in BK.
    pose proof BK as BK'.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in BK'.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
     
    assert (NW : forall x, FB <= x < FB + 864 -> ~ winVA (arm_ctxA F FB) x).
    { intros x Hx. unfold winVA. change (V_A (arm_ctxA F FB)) with (V_A F). lia. }
    assert (KA : forall x, FB <= x < FB + 864 -> RT.rd_keep psegsAUS m m' x).
    { intros x Hx.
      assert (CL : aclientA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) x).
      { unfold aclientA. right; right; left. exists (ds_fkblkA FB). split; [exact INF|].
        unfold ds_fkblkA.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024.
        split; [lia| exact (NW x Hx)]. }
      destruct (PV x ltac:(lia) CL) as [E WV]. apply ArmNoteRetSA.rd_keep_eqNR; assumption. }
     
    assert (KS : forall i, 0 <= i < 108 -> RT.rd_keep psegsAUS m m' (shadow_of FB + i)).
    { intros i Hj.
      assert (ESJ : shadow_of (FB + 8 * i) = shadow_of FB + i).
      { rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
      assert (CL : aclientA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) (shadow_of FB + i)).
      { unfold aclientA. right; right; right; right. exists (FB + 8 * i). split.
        - right. exists (ds_fkblkA FB). split; [exact INF|].
          unfold ds_fkblkA.
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
          change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024. lia.
        - split; [apply NW; lia| symmetry; exact ESJ]. }
      assert (R64 : 0 <= shadow_of FB + i < 2 ^ 64) by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
      destruct (PV _ R64 CL) as [E WV]. apply ArmNoteRetSA.rd_keep_eqNR; assumption. }
    split;[exact FP'|]. split;[exact MC|]. split;[exact DF1|].
    rewrite SZ in REST |- *. pose proof SLOT as (L & _ & H & KL & _ & KH). unfold SAU_DS_LOC, SAU_DS_FKN in L,H.
    split.
    { destruct REST as (HD & (l & BL) & (r & BR) & S1 & S2).
      unfold LK.dfk_rest2A. cbn [cells_size csize length Nat.add] in *.
      split;[|split;[|split;[|split]]].
      - eapply RT.rw_cells_keep;[exact HD|]. intros x HX. ArmNoteRetSA.nr_size HX. apply KA;lia.
      - exists l. eapply RT.rw_cells_keep;[exact BL|]. intros x HX. cbn [cells_size csize] in HX. unfold SAU_DS_LOC in HX. apply KA;lia.
      - exists r. eapply RT.rw_cells_keep;[exact BR|]. intros x HX. cbn [cells_size csize] in HX. unfold SAU_DS_FKN in HX. apply KA;lia.
      - eapply RT.rw_cells_keep;[exact S1|]. intros x HX. rewrite LK.cells_size_mapC1LK,length_firstn,LK.SAU_DS_SHPAT_len108 in HX.
        replace x with (shadow_of FB+(x-shadow_of FB)) by lia. apply KS;lia.
      - eapply RT.rw_cells_keep;[exact S2|]. intros x HX. rewrite LK.cells_size_mapC1LK,length_skipn,LK.SAU_DS_SHPAT_len108 in HX.
        replace x with (shadow_of FB+(x-shadow_of FB)) by lia. apply KS;lia. }
    split.
    - eapply RT.rw_cells_keep;[exact C|]. intros x HX. rewrite SZ in HX. apply KA;lia.
    - eapply RT.rw_cells_keep;[exact SH|]. intros x HX. cbn [map cells_size csize] in HX.
      replace x with (shadow_of FB+(x-shadow_of FB)) by lia. apply KS;lia.

Qed.
Lemma keep P P' F FB R R' d d' s s' m m' c c' sv j cl :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  (j=96 \/ j=100) -> cells_size cl=16%nat -> LK.arm_slotA P HP AI F FB R d s m c sv (8*j) j cl zeros ->
  fpA F R' -> MemInvAc P' HP AI (arm_ctxA F FB) R' d' s' m' c' ->
  presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' ->
  (forall a,ac_s1 F<=a<2^47 -> RT.rd_keep psegsAUS m m' a) ->
  LK.arm_slotA P' HP AI F FB R' d' s' m' c' sv (8*j) j cl zeros.
Proof.
  intros AOK ESP BK LSV J SZ slot FP' MC PV KP.
  eapply keep_frame;first [eassumption|idtac]. pose proof slot as (_ & _ & (lo & mid & DF) & _).
  pose proof AOK as (_ & floor & depth & bound & high & _). pose proof (@ATOP_lo rc).
    { exists lo,mid. unfold dframeA in *.
      do 13 (destruct sv as [|? sv];[discriminate LSV|]); destruct sv;[|discriminate LSV].
      eapply RT.rw_cells_keep;[exact DF|]. intros x Hx. ArmNoteRetSA.nr_size Hx.
      apply KP;unfold SAU_DS_FRAME in *;lia. }
Qed.
Lemma regions P F fb R d s m c sv j cl :
  (j=96 \/ j=100) -> cells_size cl=16%nat -> LK.arm_slotA P HP AI F fb R d s m c sv (8*j) j cl zeros ->
  (exists body,rw_cells psegsAUS m (fb+32) [CB 832 body]) /\
  bytes_at psegsAUS m (shadow_of fb+j) [Z_to_bv 8 0] /\ wr_at psegsAUS m (shadow_of fb) 108.
Proof.
  intros indices size (_ & _ & _ & (_ & (l & left) & (r & right) & head & tail) & local & shadow).
  cbn [length map] in tail,shadow. unfold SAU_DS_LOC,SAU_DS_FKN in left,right.
  rewrite size in right.
  set (off:=8*j) in *. set (n0:=Z.to_nat (off-32)) in *. set (n1:=Z.to_nat (864-off-Z.of_nat 16)) in *.
  assert (num:Z.of_nat n0=off-32 /\ Z.of_nat n1=864-off-16) by (unfold n0,n1,off;lia).
  assert (body:exists bs,rw_cells psegsAUS m (fb+32) [CB (n0+cells_size cl+n1) bs]).
  { eapply (LK.rw_cells_CB_join3LK m (fb+32) n0 n1 l r cl);[exact left| |].
    - replace (fb+32+Z.of_nat n0) with (fb+off) by lia;exact local.
    - rewrite size. replace (fb+32+Z.of_nat n0+Z.of_nat 16) with (fb+off+16) by lia;exact right. }
  replace (n0+cells_size cl+n1)%nat with 832%nat in body by lia;split;[exact body|]. split.
  - apply (proj1 (Startup_kit.rw_cells_app _ _ _ [_] [_])) in shadow as [one _];exact (proj2 (proj1 one)).
  - destruct indices as [->| ->].
    all: let pair := constr:([C1 (Z_to_bv 8 0);C1 (Z_to_bv 8 0)]) in
      let k := lazymatch type of shadow with rw_cells _ _ (_+?x) _=>eval vm_compute in (Z.to_nat x) end in
      pose proof (LK.rw_cells_C1v_join3LK m (shadow_of fb) SAU_DS_SHPAT k 2 pair ltac:(vm_compute;lia) eq_refl head shadow tail) as joined;
      exact (proj2 joined).
Qed.
Lemma prefix m mx a cl bs :
  rw_cells psegsAUS m a cl -> rw_cells psegsAUS mx a cl -> (length bs<=cells_size cl)%nat ->
  bytes_at psegsAUS m a bs -> bytes_at psegsAUS mx a bs.
Proof.
  intros [[wf ba] _] [[_ ba'] _] len (lo & hi & old). split;[exact lo|]. split;[exact hi|].
  intros i ix. destruct ba as (_ & _ & before),ba' as (_ & _ & after).
  rewrite after,<-before;first [exact (old i ix)|rewrite cells_bytes_length by exact wf;lia].
Qed.
Definition mode_writes F fb j iv :=
  (V_A F<=fst iv /\ snd iv<=V_A F+SAU_V_SIZE) \/
  (ac_lo F<=fst iv /\ snd iv<=ac_sp F) \/
  (fb+8*j<=fst iv /\ snd iv<=fb+8*j+16) \/
  (shadow_of fb+j<=fst iv /\ snd iv<=shadow_of fb+j+2).
Lemma from_writes P F fb R d s m mx c sv j buffer W :
  actx_okA F -> ABase.ablk fb (fb+1024) -> (j=96 \/ j=100) -> amem_rng (V_A F) SAU_V_SIZE ->
  fpA F R -> MemInvAc P HP AI (arm_ctxA F fb) R d s mx c -> (exists lo mid,dframeA F fb lo mid sv mx) ->
  dfkA fb m -> munch W m mx -> wmono psegsAUS m mx -> Forall (mode_writes F fb j) W ->
  rw_cells psegsAUS mx (fb+8*j) [CB 16 buffer] -> rw_cells psegsAUS mx (shadow_of fb+j) (map C1 zeros) ->
  LK.arm_slotA P HP AI F fb R d s mx c sv (8*j) j [CB 16 buffer] zeros.
Proof.
  intros ok fake index vm fp mc frame orig changes mono writes data red.
  assert (span:LK.slot_okA (8*j) 16 j 2) by (destruct index as [->| ->];vm_compute;intuition congruence).
  destruct (LK.dfkA_split2A fb m (8*j) 16 j 2 span orig) as ((head & (l & before) & (r & after) & sh0 & sh1) & _).
  pose proof (LK.fk_bandsLK fb fake) as bands. destruct mc as (la & lbl & er & mo).
  pose proof (proj2 (ArmFrameKitSA.arm_fb_apartSA P HP AI F fb R d s mx c la lbl er ok mo)) as other.
  pose proof (ABase.ablk_lin _ _ fake) as (_ & lo & hi & _). pose proof (@ATOP_hi rc). pose proof (@ATOP_lo rc).
  pose proof ok as (_ & floor & _).
  assert (sband : shadow_of fb+108<=V_A F \/ V_A F+SAU_V_SIZE<=shadow_of fb).
  { rewrite shadow_of_div. unfold amem_rng,SHB,HIGHMEM_LO in *;Z.div_mod_to_equations;lia. }
  assert (sl:shadow_of fb+108<=ac_lo F) by (rewrite shadow_of_div;unfold SHB in *;Z.div_mod_to_equations;lia).
  split;[exact fp|]. split;[exists la,lbl,er;exact mo|]. split;[exact frame|]. split;[|exact (conj data red)].
  change (LK.dfk_rest2A fb (8*j) 16 j 2 mx).
  unfold LK.dfk_rest2A;split;[|split;[|split;[|split]]].
  2: exists l. 3: exists r.
  all: eapply rw_cells_transport;[first [exact head|exact before|exact after|exact sh0|exact sh1]|exact changes|exact mono|];
    eapply LK.disj_of_forallLK;[exact writes|];intros [l0 h0] located;unfold mode_writes in located;cbn [fst snd] in located |- *;
    unfold SAU_DS_LOC,SAU_DS_FKN in *;cbn [cells_size csize];rewrite ?LK.cells_size_mapC1LK,?length_firstn,?length_skipn,?LK.SAU_DS_SHPAT_len108;
    destruct located as [vm_write|[stack_write|[mode_write|shadow_write]]];lia.
Qed.
End OpenSlot.
