(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Step Mem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadRunPf GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcY.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzLeafRebuildAU GzLeafKeepAU GzRepsCAU GzRepsCKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompExitAU GzipDecompUserHandleAU.
Import ListNotations. Local Open Scope Z_scope.
Module Exit := GzipDecompExitAU.
Module User := GzipDecompUserHandleAU.
Module S := GzLeafStateAU.
Module Rebuild := GzLeafRebuildAU.
Local Notation img := psegsAUS.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word->option byte).
Local Notation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr*Z*Z)%type.
Local Notation dr := GzRepsCAU.gz_defrepCA.
Local Notation ir := GzRepsCAU.gz_infrepCA.
Local Notation rep := (S.gzrepA dr ir).
Local Notation rest := (S.gzrestA dr ir).

Section Output.
Context {rc:runConstT}.
Variable p:Z.

Lemma rebuild m m' L p0 g h pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 :
  rep m L p0 g -> gz_self h=gz_self g -> (forall id,In id (gz_ownedA h)->In id (gz_ownedA g)) ->
  rest m L p0 h pa ma ia oa -> gz_ranges h -> (gz_bufs h=false -> gz_in h=None /\ gz_out h=None) ->
  (gz_mode h=GZ_READ \/ gz_mode h=GZ_WRITE) ->
  length pd1=4%nat -> length pd2=4%nat -> length zr1=12%nat -> length zr2=76%nat ->
  Frame.wmono img m m' ->
  (forall b k,In b (gz_ownedA g)->L b=Some k->0<=ab3_addr k<2^47 /\ ab3_addr k+ab3_size k<=2^47) ->
  (forall x:word, ~(p0<=bv_unsigned x<p0+76)->m' x=m x) ->
  rw_cells img m' p0 (gz_cells h pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2) ->
  rep m' L p0 h.
Proof.
  intros original self owned old ranges dormant mode l1 l2 l3 l4 mono limits outside cells.
  destruct original as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    member & original_cells & _ & _ & _ & _ & _ & _ & _ & _ & apart & aligned & shadow & zone).
  assert (apart':gz_apartA L h p0) by (intros id obj listed;apply apart,owned;exact listed).
  assert (handle_range:0<=p0 /\ p0+248<=2^47) by (unfold amem_rng,HIGHMEM_LO,SHB in zone;lia).
  assert (shadow_safe:forall a,0<=a<2^47->m' (wa (shadow_of a))=m (wa (shadow_of a))).
  { intros a interval. apply outside. rewrite Mem.wa_unsigned by (apply User.shadow_rangeYA;exact interval).
    exact (User.shadow_lowYA p0 a zone interval). }
  assert (keep:Rebuild.gz_stw_keepA L p0 h m m').
  { split;[|split].
    - intros a [handle_area|(id & obj & listed & mapping & loc)] off;apply outside.
      + rewrite Mem.wa_unsigned by lia. unfold gz_state_w in off;lia.
      + pose proof (limits id obj (owned id listed) mapping) as dims.
        rewrite Mem.wa_unsigned by lia. destruct (apart' id obj listed mapping);lia.
    - intros a [handle_area|(id & obj & listed & mapping & loc)];apply shadow_safe.
      + lia.
      + pose proof (limits id obj (owned id listed) mapping);lia.
    - intros id obj listed mapping. apply shadow_safe. exact (proj1 (limits id obj (owned id listed) mapping)). }
  exists pa,ma,ia,oa,nx,st,jk,hw,ef,rs,fn,ni,no,ao,pd1,pd2,zr1,zr2.
  split;[rewrite self;exact member|]. split;[exact cells|]. split;[exact l1|]. split;[exact l2|].
  split;[exact l3|]. split;[exact l4|]. split;[exact ranges|]. split.
  - apply (Rebuild.gzrestA_munch_fp dr ir m m' L p0 h pa ma ia oa);
      first [eassumption|apply GzLeafKeepAU.gz_defrep_frame_of_keepA,GzRepsCKeepAU.gz_defrepCA_keepA|
             apply GzLeafKeepAU.gz_infrep_frame_of_keepA,GzRepsCKeepAU.gz_infrepCA_keepA].
  - split;[exact dormant|]. split;[exact mode|]. split;[exact apart'|].
    split;[exact aligned|]. split;[|exact zone].
    apply (S.shz0_agreeA img m m' p0 248 ltac:(lia) ltac:(lia) shadow). intros;apply shadow_safe;lia.
Qed.

Section Contents.
Variable contents : Z -> list Z -> Z -> mem -> Prop.
Hypothesis prefix : forall b acc cap m, contents b acc cap m -> rw_cells img m b [CB (length acc) (zbytes acc)].

Lemma recover_output : forall (ret had b0 : Z) (acc : list Z) (g : gzst) (m m' : mem) (L : N -> option ablk3)
      (pa ma ia oa nx st' jk hw ef rs fn ni : Z) (pad1 pad2 zr1 zr2 : list byte) (bo : N) (oo : list Z) (k : ablk3),
    blk_isA L (gz_self g) p 248 ->
    rw_cells img m p (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni (b0 + Z.of_nat (length acc))
                       (had - Z.of_nat (length acc)) pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_ranges g -> rest m L p g pa ma ia oa ->
    (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) -> gz_apartA L g p ->
    (forall b k, In b (gz_ownedA g) -> L b = Some k -> 0 <= ab3_addr k < 2^47 /\ ab3_addr k + ab3_size k <= 2^47) ->
    gz_blkA m p -> gz_have g = 0 -> GzReadM.gz_rhinv g -> GzReadRun.gz_wq g -> GzReadRun.gz_ui g -> GzReadRun.gz_msgok g ->
    GzReadRun.gz_rdWB g -> gz_how g <> COPY ->
    contents b0 acc had m ->
    0 <= Z.of_nat (length acc) <= had ->
    gz_out g = Some (bo, oo) -> L bo = Some k -> ab3_addr k = b0 -> had <= Z.of_nat (length oo) ->
    Z.of_nat (length oo) = 2 * gz_size g -> 0 < gz_size g -> had < 2^31 ->
    Forall (fun c => 0 <= c < 256) acc ->
    0 <= gz_pos g + Z.of_nat (length acc) -> gz_pos g + gz_skip g + Z.of_nat (length acc) <= GZ_OFF_MAX ->
    Frame.wmono img m m' -> (forall x : word, ~ (p <= bv_unsigned x < p + 76) -> m' x = m x) ->
    rw_cells img m' p (C4 (wz (Z.of_nat (length acc))) :: CB 4 pad1 :: C8 (wz b0)
                      :: skipn 3 (gz_cells (Exit.xgA ret g) pa ma ia oa nx st' jk hw ef rs fn ni
                                    (b0 + Z.of_nat (length acc)) (had - Z.of_nat (length acc)) pad1 pad2 zr1 zr2)) ->
    rep m' L p (GzDcY.gout ret acc g) /\ GzReadM.gz_rhinv (GzDcY.gout ret acc g)
    /\ GzReadRun.gz_wq (GzDcY.gout ret acc g) /\ GzReadRun.gz_ui (GzDcY.gout ret acc g)
    /\ (gz_how (GzDcY.gout ret acc g) = COPY -> gz_avail_in (GzDcY.gout ret acc g) = 0)
    /\ GzReadRun.gz_msgok (GzDcY.gout ret acc g) /\ GzReadRun.gz_rdWB (GzDcY.gout ret acc g).
  Proof.
    intros ret had b0 acc g m m' L pa ma ia oa nx st' jk hw ef rs fn ni pad1 pad2 zr1 zr2 bo oo k BI Hc L1 L2 L3 L4 RG RS
      MD AP BND BLK HV RH WQ UI MO RW HW OB HA EO EK EA HLO LO2 S0 H31 BY PB1 PB2 WM HM Hc'.
    set (h := Z.of_nat (length acc)) in *.
    set (no := b0 + h) in *. set (ao := had - h) in *.
    set (gx := gz_set_x h 0 (gz_pos g) (gz_set_out (Some (bo, GzReadM.write_at oo 0 acc)) g)).
    assert (EG : GzDcY.gout ret acc g = if ret =? 1 then gz_set_how LOOK (gz_set_junk 0 gx) else gx)
      by (unfold GzDcY.gout; rewrite EO; reflexivity).
    rewrite EG.
    assert (RD : (gz_mode g =? GZ_READ) = true) by (destruct RH as (M & _); rewrite M; apply Z.eqb_refl).
     
    assert (BUFT : gz_bufs g = true) by (unfold gz_bufs; rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia)); reflexivity).
    pose proof RS as (RP & RC & RSHA & RM & RB & RSt).
    destruct (RB BUFT) as (HI & HO).
    rewrite EO in HO. destruct HO as ((k' & Ek' & Ea' & Hks') & _ & _ & (j1 & j2 & HWB) & BSHA).
    rewrite EK in Ek'. injection Ek' as <-. subst oa.
     
    assert (OLg : gz_out_live g = (0, 0)) by (unfold gz_out_live; rewrite RD, HV; reflexivity).
    rewrite OLg in HWB. cbn [fst snd] in HWB.
    change [CB (Z.to_nat 0) j1; CB (Z.to_nat (0 - 0)) (zbytes (gz_slice oo 0 0)); CB (length oo - Z.to_nat 0) j2]
      with ([CB (Z.to_nat 0) j1] ++ [CB (Z.to_nat (0 - 0)) (zbytes (gz_slice oo 0 0))] ++ [CB (length oo - Z.to_nat 0) j2])
      in HWB.
    apply User.rw_cells_split2YA in HWB as (HEAD1 & HWB2).
    apply User.rw_cells_split2YA in HWB2 as (_ & WHOLE).
    replace (ab3_addr k + Z.of_nat (cells_size [CB (Z.to_nat 0) j1])
             + Z.of_nat (cells_size [CB (Z.to_nat (0 - 0)) (zbytes (gz_slice oo 0 0))])) with (ab3_addr k) in WHOLE
      by (cbn; lia).
    assert (LJ2 : length j2 = length oo).
    { destruct WHOLE as [[W _] _]. cbn [cells_wf cell_wf] in W. destruct W as (W & _). rewrite W. cbn. lia. }
    assert (TAIL : rw_cells img m (ab3_addr k + h) [CB (length oo - Z.to_nat h) (skipn (length acc) j2)]).
    { assert (W2 : rw_cells img m (ab3_addr k) ([CB (length acc) (firstn (length acc) j2)]
                                               ++ [CB (length oo - Z.to_nat h) (skipn (length acc) j2)])).
      { apply (User.cells_swapYA m (ab3_addr k) _ _ WHOLE).
        - cbn [cells_wf cell_wf app]. rewrite length_firstn, length_skipn, LJ2. unfold h in *.
          split; [lia|]. split; [lia| exact I].
        - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. exact (firstn_skipn (length acc) j2).
        - cbn [cells_size csize app]. unfold h in *. lia. }
      apply User.rw_cells_split2YA in W2 as (_ & W2).
      replace (ab3_addr k + Z.of_nat (cells_size [CB (length acc) (firstn (length acc) j2)])) with (ab3_addr k + h) in W2
        by (cbn; unfold h; lia).
      exact W2. }
    pose proof (prefix b0 acc had m OB) as OB1. rewrite <- EA in OB1.
     
    assert (REP : rep m' L p (if ret =? 1 then gz_set_how LOOK (gz_set_junk 0 gx) else gx)).
    { assert (BF0 : gz_bufs g = false -> gz_in g = None /\ gz_out g = None)
        by (intros Hb; rewrite Hb in BUFT; discriminate BUFT).
      assert (Hrep : rep m L p g).
      { exists pa, ma, ia, (ab3_addr k), nx, st', jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
        split; [exact BI|]. split; [exact Hc|]. exact (conj L1 (conj L2 (conj L3 (conj L4 (conj RG (conj RS
          (conj BF0 (conj MD (conj AP BLK))))))))). }
      assert (LW : length (GzReadM.write_at oo 0 acc) = length oo) by exact (GzReadFacts.write_at_length oo 0%nat acc).
      assert (SL : gz_slice (GzReadM.write_at oo 0 acc) 0 h = acc).
      { unfold h. replace (Z.of_nat (length acc)) with (Z.of_nat (0 + length acc)) by reflexivity.
        rewrite (GzReadFacts.write_at_slice0 oo 0%nat acc ltac:(lia)). reflexivity. }
      assert (WF : Forall (fun c => 0 <= c < 256) (GzReadM.write_at oo 0 acc)).
      { apply GzReadRunPf.write_at_Forall; [| exact BY].
        destruct RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BO & _).
        destruct BO as (_ & _ & _ & BO). rewrite EO in BO. exact BO. }
      apply (rebuild m m' L p g _ pa ma ia (ab3_addr k) b0 st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep).
      - destruct (ret =? 1); reflexivity.
      - intros b Hb. assert (EOW : gz_ownedA (if ret =? 1 then gz_set_how LOOK (gz_set_junk 0 gx) else gx) = gz_ownedA g)
          by (unfold gz_owned, gz_blks, gx; destruct (ret =? 1); cbn; rewrite EO; reflexivity).
        rewrite EOW in Hb. exact Hb.
      -  
        assert (OL : gz_out_live gx = (0, h)).
        { unfold gz_out_live, gx. cbn. rewrite RD. destruct (0 <? h) eqn:E; [reflexivity|].
          apply Z.ltb_ge in E. unfold h in *. f_equal. lia. }
        assert (Hrx : rest m L p gx pa ma ia (ab3_addr k)).
        { refine (conj RP (conj RC (conj RSHA (conj RM (conj _ RSt))))).
          intros _. split; [exact HI|].
          rewrite OL. unfold gx. cbn [fst snd gz_out gz_set_x gz_set_pos gz_set_next gz_set_have gz_set_out].
          split; [exists k; split; [exact EK|]; split; [reflexivity| rewrite LW; exact Hks']|].
          split; [unfold h; lia|]. split; [rewrite LW; unfold h in *; lia|].
          split;[|rewrite LW;exact BSHA]. exists j1, (skipn (length acc) j2). rewrite SL. rewrite LW.
          change [CB (Z.to_nat 0) j1; CB (Z.to_nat (h - 0)) (zbytes acc); CB (length oo - Z.to_nat h) (skipn (length acc) j2)]
            with ([CB (Z.to_nat 0) j1] ++ [CB (Z.to_nat (h - 0)) (zbytes acc)]
                  ++ [CB (length oo - Z.to_nat h) (skipn (length acc) j2)]).
          apply Exit.rw_cells_app2XA; [exact HEAD1|].
          replace (ab3_addr k + Z.of_nat (cells_size [CB (Z.to_nat 0) j1])) with (ab3_addr k) by (cbn; lia).
          apply Exit.rw_cells_app2XA.
          - replace (Z.to_nat (h - 0)) with (length acc) by (unfold h; lia). exact OB1.
          - replace (ab3_addr k + Z.of_nat (cells_size [CB (Z.to_nat (h - 0)) (zbytes acc)])) with (ab3_addr k + h)
              by (cbn [cells_size csize]; unfold h; lia).
            exact TAIL. }
        destruct (ret =? 1); exact Hrx.
      -  
        unfold gz_ranges, gz_bytes_ok, gz_posbound in RG |- *.
        destruct RG as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17
                        & R18 & R19 & R20 & R21 & (B1 & B2 & B3 & B4) & ((P1 & P2) & P3)).
        unfold gx. unfold gz_u32, gz_s32, gz_s64, LOOK, GZ_OFF_MAX in R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12,
          R13, R14, R15, R16, R17, R18, R19, R20, R21, P3, PB2 |- *.
        destruct (ret =? 1).
        + cbn. (repeat split); first [assumption | exact WF | unfold h in *; lia].
        + cbn. (repeat split); first [assumption | exact WF | unfold h in *; lia].
      - intros Hb. exfalso. revert Hb. unfold gz_bufs, gx. destruct (ret =? 1); cbn;
          rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia)); intros E; discriminate E.
      - destruct (ret =? 1); exact MD.
      - exact L1.
      - exact L2.
      - exact L3.
      - exact L4.
      - exact WM.
      - exact BND.
      - exact HM.
      - assert (E3 : gz_cells (if ret =? 1 then gz_set_how LOOK (gz_set_junk 0 gx) else gx) pa ma ia (ab3_addr k) b0 st'
                       jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                     = C4 (wz h) :: CB 4 pad1 :: C8 (wz b0)
                       :: skipn 3 (gz_cells (Exit.xgA ret g) pa ma ia (ab3_addr k) nx st' jk hw ef rs fn ni no ao pad1 pad2
                                     zr1 zr2)).
        { unfold gx, Exit.xgA, gz_cells, gz_next_live, gz_rd, c4, c8.
          destruct (ret =? 1); cbn [gz_set_how gz_set_junk gz_set_x gz_set_pos gz_set_next gz_set_have gz_set_out
                                     gz_have gz_next gz_mode skipn];
            rewrite RD; destruct (0 <? h); rewrite ?EA, ?Z.add_0_r; reflexivity. }
        rewrite E3. exact Hc'. }
    split; [exact REP|].
    split.
    { assert (RX : GzReadM.gz_rhinv gx)
        by exact (GzReadRunPf.rhinv_out_x g bo oo acc RH S0 EO ltac:(unfold h in *; lia)).
      destruct (ret =? 1); [apply GzReadRunPf.rhinv_set_how_look; apply GzReadRunPf.rhinv_set_junk|]; exact RX. }
    split; [destruct (ret =? 1); exact WQ|].
    split; [destruct (ret =? 1); exact UI|].
    split.
    { unfold gx. destruct (ret =? 1); cbn [gz_how gz_set_how gz_set_junk gz_set_x gz_set_pos gz_set_next gz_set_have
                                              gz_set_out];
        intros E.
      - exfalso. unfold LOOK, COPY in E. lia.
      - exfalso. exact (HW E). }
    split; [destruct (ret =? 1); exact MO|].
    destruct (ret =? 1); exact RW.
  Qed.
End Contents.
Definition from_prefix := recover_output (fun b acc _ m=>rw_cells img m b [CB (length acc) (zbytes acc)])
  (fun _ _ _ _ held=>held).
Definition handle := recover_output
  (fun b acc cap m=>exists tail,rw_cells img m b [CB (length acc) (zbytes acc);CB (Z.to_nat (cap-Z.of_nat (length acc))) tail])
  (fun b acc cap m held=>match held with ex_intro _ tail proof=>
     proj1 (User.rw_cells_split2YA m b [CB (length acc) (zbytes acc)] [CB (Z.to_nat (cap-Z.of_nat (length acc))) tail] proof) end).
End Output.

Definition caller_handle :=
  User.handle dr ir (GzLeafKeepAU.gz_defrep_frame_of_keepA dr GzRepsCKeepAU.gz_defrepCA_keepA)
    (GzLeafKeepAU.gz_infrep_frame_of_keepA ir GzRepsCKeepAU.gz_infrepCA_keepA).
