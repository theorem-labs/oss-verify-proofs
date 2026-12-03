(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzSeekM GzReadM GzErrorS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzSeekPS TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostMonoA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzSeekSA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateKeepA GzEntryKitA GzDpostSeqA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateRebuildA GzStateRewinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRewindPfA GzSk64WalkLibA GzSk64WalkStmtA GzDirectPfSAK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzFreeRouteKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCloseCalleeSA GzFreeStepSA GzOpenSA GzSk64ErrInlineSA GzKeepTransA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2 GzSeekSAK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRewindPfAK.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

 
 
 
 
Lemma gzsk_refuse_runA : forall garb g offset whence (d : DSA),
  GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkRefuse ->
  GzSeekM.gzseek64_m (ZHooksS.hooksS garb) g offset whence (ZHooksS.gs0 d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((-1, g), ZHooksS.gs0 d).
Proof. intros garb g offset whence d HP. unfold GzSeekM.gzseek64_m. rewrite HP. reflexivity. Qed.

 
Lemma gzsk_tail_runA : forall garb g offset whence pos (d : DSA),
  GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkTail pos ->
  GzSeekM.gzseek64_m (ZHooksS.hooksS garb) g offset whence (ZHooksS.gs0 d)
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (GzSeekM.gz_seek_tail g pos, ZHooksS.gs0 d).
Proof. intros garb g offset whence pos d HP. unfold GzSeekM.gzseek64_m. rewrite HP. reflexivity. Qed.

 
Lemma gzsk_copy_fail_runA : forall garb g offset whence disp pos (d : DSA) e' s',
  GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkCopy disp pos ->
  SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
    SysState.SEEK_CUR = (-1, e', s') ->
  GzSeekM.gzseek64_m (ZHooksS.hooksS garb) g offset whence (ZHooksS.gs0 d) =
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((-1, g), ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' e' []).
Proof.
  intros garb g offset whence disp pos d e' s' HP HL. unfold GzSeekM.gzseek64_m. rewrite HP.
  unfold ZIface.sbind. cbn [ZHooksS.hooksS ZHooksS.gh_lseek].
  unfold ZHooksS.sys_step, ZHooksS.gs0. cbn [ZHooksS.gs_sys ZHooksS.gs_errno].
  rewrite HL. reflexivity.
Qed.

 
Lemma sk64p_word_of_signed : forall (w : word) z, bv_signed w = z -> - 2 ^ 31 <= z < 2 ^ 31 -> w = Z_to_bv 64 z.
Proof.
  intros w z H R. apply bv_eq_signed. rewrite Z_to_bv_signed, bv_swrap_small; [exact H|].
  assert (HM : bv_half_modulus 64 = 2^63) by reflexivity. rewrite HM. lia.
Qed.

 
Lemma sk64p_signed_range : forall w : bv 64, -2^63 <= bv_signed w < 2^63.
Proof.
  intros w. rewrite zb_signed. pose proof (bv_unsigned_in_range 64 w) as R. unfold bv_modulus in R.
  change (2 ^ Z.of_N 64) with (2^64) in R. destruct (Z.ltb_spec (bv_unsigned w) (2^63)); lia.
Qed.
Lemma sk64p_word_of_signed64 : forall (w : word) z, bv_signed w = z -> w = Z_to_bv 64 z.
Proof.
  intros w z H. pose proof (sk64p_signed_range w) as R. rewrite H in R.
  apply bv_eq_signed. rewrite Z_to_bv_signed, bv_swrap_small; [exact H|].
  assert (HM : bv_half_modulus 64 = 2^63) by reflexivity. rewrite HM. lia.
Qed.

 
Lemma gzsk_plan_refuse_checks : forall g offset whence,
  ~ ((gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) /\ (gz_err g = Z_OK \/ gz_err g = GzSeekM.Z_BUF_ERROR)
     /\ (whence = SysState.SEEK_SET \/ whence = SysState.SEEK_CUR)) ->
  GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkRefuse.
Proof.
  intros g offset whence H. unfold GzSeekM.gzseek64_plan.
  destruct (Z.eqb_spec (gz_mode g) GZ_READ) as [M1|M1]; destruct (Z.eqb_spec (gz_mode g) GZ_WRITE) as [M2|M2];
  destruct (Z.eqb_spec (gz_err g) Z_OK) as [E1|E1]; destruct (Z.eqb_spec (gz_err g) GzSeekM.Z_BUF_ERROR) as [E2|E2];
  destruct (Z.eqb_spec whence SysState.SEEK_SET) as [W1|W1]; destruct (Z.eqb_spec whence SysState.SEEK_CUR) as [W2|W2];
  cbn [orb negb]; try reflexivity; exfalso; apply H; tauto.
Qed.



Lemma gzsk_plan_split : forall g offset whence,
  (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) -> (gz_err g = Z_OK \/ gz_err g = GzSeekM.Z_BUF_ERROR) ->
  (whence = SysState.SEEK_SET \/ whence = SysState.SEEK_CUR) ->
  GzSeekM.gzseek64_plan g offset whence =
    if GzSk64WalkLibA.sk64_ovf_refuse (GzSk64WalkLibA.sk64_pos0 g whence) offset (gz_pos g) then GzSeekM.SkRefuse
    else
      let pos := SysState.s64 (GzSk64WalkLibA.sk64_pos0 g whence + offset) in
      if (gz_mode g =? GZ_READ) && (gz_how g =? COPY)
      then GzSeekM.SkCopy (SysState.s64 (pos - SysState.s64 (gz_pos g + gz_have g))) pos
      else if pos <? gz_pos g then (if gz_mode g =? GZ_READ then GzSeekM.SkBack pos else GzSeekM.SkRefuse)
      else GzSeekM.SkTail pos.
Proof.
  intros g offset whence HM HE HW. unfold GzSeekM.gzseek64_plan, GzSk64WalkLibA.sk64_ovf_refuse, GzSk64WalkLibA.sk64_pos0.
  assert (C1 : negb ((gz_mode g =? GZ_READ) || (gz_mode g =? GZ_WRITE)) = false).
  { destruct HM as [HM|HM]; rewrite HM; [rewrite Z.eqb_refl | rewrite Z.eqb_refl, orb_true_r]; reflexivity. }
  assert (C2 : negb ((gz_err g =? Z_OK) || (gz_err g =? GzSeekM.Z_BUF_ERROR)) = false).
  { destruct HE as [HE|HE]; rewrite HE; [rewrite Z.eqb_refl | rewrite Z.eqb_refl, orb_true_r]; reflexivity. }
  assert (C3 : negb ((whence =? SysState.SEEK_SET) || (whence =? SysState.SEEK_CUR)) = false).
  { destruct HW as [HW|HW]; rewrite HW; [rewrite Z.eqb_refl | rewrite Z.eqb_refl, orb_true_r]; reflexivity. }
  rewrite C1, C2, C3. change SysState.SEEK_SET with 0. cbv zeta.
  destruct ((0 <? (if whence =? 0 then 0 else SysState.s64 (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0))))
            && (GzSeekM.GZ_OFF_MAX - (if whence =? 0 then 0 else SysState.s64 (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)))
                <? offset)); [reflexivity|].
  cbn [orb].
  destruct (offset <? SysState.s64 (- (if whence =? 0 then 0
                                       else SysState.s64 (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)))));
    [reflexivity|].
  cbn [orb]. reflexivity.
Qed.

 
Lemma gzsk_plan_copy_facts : forall g offset whence disp pos,
  (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) -> (gz_err g = Z_OK \/ gz_err g = GzSeekM.Z_BUF_ERROR) ->
  (whence = SysState.SEEK_SET \/ whence = SysState.SEEK_CUR) ->
  GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkCopy disp pos ->
  gz_mode g = GZ_READ /\ gz_how g = COPY.
Proof.
  intros g offset whence disp pos HM HE HW HP. rewrite (gzsk_plan_split g offset whence HM HE HW) in HP.
  destruct (GzSk64WalkLibA.sk64_ovf_refuse (GzSk64WalkLibA.sk64_pos0 g whence) offset (gz_pos g)); [discriminate|].
  cbv zeta in HP.
  destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)) eqn:RC.
  - apply andb_prop in RC as [R1 R2]. apply Z.eqb_eq in R1. apply Z.eqb_eq in R2. split; assumption.
  - destruct (SysState.s64 (GzSk64WalkLibA.sk64_pos0 g whence + offset) <? gz_pos g);
      [destruct (gz_mode g =? GZ_READ)|]; discriminate.
Qed.

Lemma gzsk_plan_back_facts : forall g offset whence pos,
  (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) -> (gz_err g = Z_OK \/ gz_err g = GzSeekM.Z_BUF_ERROR) ->
  (whence = SysState.SEEK_SET \/ whence = SysState.SEEK_CUR) ->
  GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkBack pos ->
  gz_mode g = GZ_READ.
Proof.
  intros g offset whence pos HM HE HW HP. rewrite (gzsk_plan_split g offset whence HM HE HW) in HP.
  destruct (GzSk64WalkLibA.sk64_ovf_refuse (GzSk64WalkLibA.sk64_pos0 g whence) offset (gz_pos g)); [discriminate|].
  cbv zeta in HP.
  destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)); [discriminate|].
  destruct (SysState.s64 (GzSk64WalkLibA.sk64_pos0 g whence + offset) <? gz_pos g); [|discriminate].
  destruct (gz_mode g =? GZ_READ) eqn:MR; [apply Z.eqb_eq in MR; exact MR | discriminate].
Qed.



Lemma gzsk_ovf_pass : forall P0 offset xpos, -2^63 <= offset < 2^63 -> -2^63 < P0 < 2^63 ->
  GzSk64WalkLibA.sk64_ovf_refuse P0 offset xpos = false ->
  0 <= SysState.s64 (P0 + offset) < 2^63
  /\ (xpos < 0 -> SysState.s64 (P0 + offset) <= GzSeekM.GZ_OFF_MAX + xpos).
Proof.
  intros P0 offset xpos Ho HX H. unfold GzSk64WalkLibA.sk64_ovf_refuse in H.
  apply orb_false_iff in H as [H12 H3]. apply orb_false_iff in H12 as [H1 H2].
  assert (A1 : 0 < P0 -> offset <= GzSeekM.GZ_OFF_MAX - P0).
  { intros P. apply andb_false_iff in H1 as [E|E]; [apply Z.ltb_ge in E; lia| apply Z.ltb_ge in E; exact E]. }
  apply Z.ltb_ge in H2. rewrite (GzSeekM.s64_id (- P0)) in H2 by lia.
  assert (S : 0 <= P0 + offset < 2^63).
  { unfold GzSeekM.GZ_OFF_MAX in A1. destruct (Z.ltb_spec 0 P0) as [P|P]; [specialize (A1 P)|]; lia. }
  rewrite (GzSeekM.s64_id (P0 + offset)) by lia. split; [exact S|].
  intros Hx. apply andb_false_iff in H3 as [E|E].
  - apply Z.ltb_ge in E. lia.
  - apply Z.ltb_ge in E. rewrite (GzSeekM.s64_id (P0 + offset)) in E by lia. exact E.
Qed.



Lemma gzrestA_seek_copy0 : forall dr ir (m : mem) L p g pa ma ia oa pos,
  gz_mode g = GZ_READ -> GzStateA.gzrestA dr ir m L p g pa ma ia oa ->
  GzStateA.gzrestA dr ir m L p (GzSeekM.gz_seek_copy g pos) pa 0 ia oa.
Proof.
  intros dr ir m L p g pa ma ia oa pos Hm (Hpb & Hpc & Hpsh & Hmsg & Hbuf & Hst).
  split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hpsh|]. split.
  { unfold GzStateA.msg_okA. reflexivity. }
  split; [|exact Hst].
  intros Hb. destruct (Hbuf Hb) as [Hi Ho]. split.
  - replace (gz_in_live (GzSeekM.gz_seek_copy g pos)) with (0, 0)
      by (unfold gz_in_live, GzSeekM.gz_seek_copy; cbn; destruct (gz_next_in g); reflexivity).
    exact (GzStateRewinA.buf_okA_empty m L _ _ _ _ Hi).
  - replace (gz_out_live (GzSeekM.gz_seek_copy g pos)) with (0, 0)
      by (unfold gz_out_live, GzSeekM.gz_seek_copy; cbn; rewrite Hm, Z.eqb_refl; reflexivity).
    exact (GzStateRewinA.buf_okA_empty m L _ _ _ _ Ho).
Qed.

 
Lemma gzsk_pos0_range : forall g whence, -2^63 <= GzSk64WalkLibA.sk64_pos0 g whence < 2^63.
Proof.
  intros g whence. unfold GzSk64WalkLibA.sk64_pos0. destruct (whence =? 0); [lia|].
  unfold SysState.s64, SysState.m64. cbv zeta.
  pose proof (Z.mod_pos_bound (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)) (2^64) ltac:(lia)).
  destruct (Z.ltb_spec ((gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)) mod 2^64) (2^63)); lia.
Qed.

 
Lemma sk64p_c8_mod : forall v, GzStateP.c8 (v mod 2^64) = GzStateP.c8 v.
Proof. intros v. unfold GzStateP.c8. f_equal. apply GzSk64WalkLibA.sk64_Z_to_bv_cong. apply Z.mod_mod. lia. Qed.

Lemma sk64p_cells_nx_mod : forall g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  GzStateP.gz_cells g pa ma ia oa (nx mod 2^64) st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
  = GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2.
Proof.
  intros. unfold GzStateP.gz_cells. destruct (GzStateP.gz_next_live g); [reflexivity|]. rewrite sk64p_c8_mod. reflexivity.
Qed.

 
Lemma sk64p_out_in : forall g bo oo, gz_out g = Some (bo, oo) -> In bo (gz_blks g).
Proof.
  intros g bo oo E. unfold gz_blks. rewrite E. apply in_or_app. right. apply in_or_app. right.
  apply in_or_app. left. cbn [In]. left. reflexivity.
Qed.

 
Lemma sk64p_tail_read_parts : forall g pos, gz_mode g = GZ_READ -> 0 <= pos - gz_pos g < 2^63 -> 0 <= gz_have g ->
  exists n, 0 <= n /\ n <= gz_have g /\ n <= pos - gz_pos g /\ (n = pos - gz_pos g \/ n = gz_have g)
    /\ GzSeekM.gz_seek_tail g pos
       = (pos, GzSeekM.gz_seek_skip g (gz_have g - n) (gz_next g + n) (SysState.s64 (gz_pos g + n))
                 (SysState.s64 (pos - gz_pos g - n))).
Proof.
  intros g pos Hm R Hh. unfold GzSeekM.gz_seek_tail. cbv zeta.
  rewrite (GzSeekM.s64_id (pos - gz_pos g)) by lia. rewrite Hm, Z.eqb_refl.
  exists (if gz_have g >? pos - gz_pos g then pos - gz_pos g else gz_have g).
  destruct (Z.gtb_spec (gz_have g) (pos - gz_pos g)) as [Hg|Hg]; cbv beta iota.
  - split; [lia|]. split; [lia|]. split; [lia|]. split; [left; reflexivity|]. reflexivity.
  - split; [lia|]. split; [lia|]. split; [lia|]. split; [right; reflexivity|]. reflexivity.
Qed.

 
Lemma sk64p_ranges_skip : forall g n pos, gz_ranges g -> gz_pos g <= pos -> pos <= GzSeekM.GZ_OFF_MAX ->
  pos - gz_pos g <= GzSeekM.GZ_OFF_MAX -> 0 <= n <= gz_have g -> n <= pos - gz_pos g ->
  (n = pos - gz_pos g \/ n = gz_have g) ->
  gz_ranges (GzSeekM.gz_seek_skip g (gz_have g - n) (gz_next g + n) (SysState.s64 (gz_pos g + n))
               (SysState.s64 (pos - gz_pos g - n))).
Proof.
  intros g n pos H Hle Hpm Hmax Hn Hno Hnd.
  unfold gz_ranges, gz_posbound in *.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18
                 & H19 & H20 & H21 & H22 & ((S0 & S1) & S2)).
  unfold gz_u32, gz_s32, gz_s64 in *. unfold GZ_OFF_MAX, GzSeekM.GZ_OFF_MAX in *.
  rewrite (GzSeekM.s64_id (gz_pos g + n)) by lia.
  rewrite (GzSeekM.s64_id (pos - gz_pos g - n)) by lia.
  cbn [GzSeekM.gz_seek_skip gz_set_skip gz_set_pos gz_set_next gz_set_have gz_have gz_next gz_pos gz_mode gz_fd gz_size
       gz_want gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip
       gz_err gz_avail_in gz_avail_out].
  split; [lia|]. split; [lia|].
  do 15 (split; [assumption|]).
  split; [lia|].
  do 3 (split; [assumption|]).
  split; [exact H22|].
  split; [split; lia | lia].
Qed.

 
Lemma sk64p_out_win_skip : forall g n ps sk, gz_mode g = GZ_READ -> 0 <= n <= gz_have g ->
  GzStateP.gz_win_in (gz_out_live g) (gz_out_live (GzSeekM.gz_seek_skip g (gz_have g - n) (gz_next g + n) ps sk)).
Proof.
  intros g n ps sk Hm Hn. unfold gz_out_live, GzStateP.gz_win_in.
  cbn [GzSeekM.gz_seek_skip gz_set_skip gz_set_pos gz_set_next gz_set_have gz_mode gz_have gz_next].
  rewrite Hm, Z.eqb_refl.
  destruct (Z.ltb_spec 0 (gz_have g - n)) as [H1|H1].
  - destruct (Z.ltb_spec 0 (gz_have g)) as [H0|H0]; [|lia]. right. cbn [fst snd]. lia.
  - left. reflexivity.
Qed.

 
Local Lemma sk64p_lseek_fail_any_e : forall s e e2 fd off wh e' s',
  SysState.sys_lseek s e fd off wh = (-1, e', s') -> SysState.sys_lseek s e2 fd off wh = (-1, e', s').
Proof.
  intros s e e2 fd off wh e' s'. unfold SysState.sys_lseek.
  destruct (SysState.tick s SysState.K_LSEEK) as [en s1]. cbv zeta.
  destruct (SysState.desc_of s1 fd) as [dd|]; [|tauto].
  repeat match goal with
         | |- context [if ?c then _ else _] => destruct c eqn:?
         | |- context [match ?x with Some _ => _ | None => _ end] => destruct x eqn:?
         end;
  intros H; first [exact H | injection H as H1 H2 H3;
                   match goal with Hn : (_ <? 0) = false |- _ => apply Z.ltb_ge in Hn end; lia].
Qed.

Local Lemma sk64p_lseek_ok_any_e : forall s e e2 fd off wh r e' s',
  SysState.sys_lseek s e fd off wh = (r, e', s') -> r <> -1 ->
  SysState.sys_lseek s e2 fd off wh = (r, e2, s') /\ e' = e.
Proof.
  intros s e e2 fd off wh r e' s'. unfold SysState.sys_lseek.
  destruct (SysState.tick s SysState.K_LSEEK) as [en s1]. cbv zeta.
  destruct (SysState.desc_of s1 fd) as [dd|]; [| intros H; injection H as <- _ _; tauto].
  repeat match goal with
         | |- context [if ?c then _ else _] => destruct c eqn:?
         | |- context [match ?x with Some _ => _ | None => _ end] => destruct x eqn:?
         end;
  intros H; injection H as H1 H2 H3; subst; intros HN; first [exfalso; apply HN; reflexivity | split; reflexivity].
Qed.

Local Lemma sk64p_s64_nonneg_lt : forall x, (SysState.s64 x <? 0) = false -> 0 <= SysState.s64 x < 2 ^ 63.
Proof.
  intros x H. apply Z.ltb_ge in H. split; [exact H|]. revert H. unfold SysState.s64. cbv zeta.
  assert (B : 0 <= SysState.m64 x < 2 ^ 64) by (unfold SysState.m64; apply Z.mod_pos_bound; lia).
  destruct (SysState.m64 x <? 2 ^ 63) eqn:E; [apply Z.ltb_lt in E; lia| intros; lia].
Qed.
Local Lemma sk64p_lseek_ok_range : forall s e fd off wh r e' s',
  SysState.sys_lseek s e fd off wh = (r, e', s') -> r <> -1 -> 0 <= r < 2 ^ 63.
Proof.
  intros s e fd off wh r e' s'. unfold SysState.sys_lseek.
  destruct (SysState.tick s SysState.K_LSEEK) as [en s1]. cbv zeta.
  destruct (SysState.desc_of s1 fd) as [dd|]; [| intros H; injection H as <- _ _; tauto].
  repeat match goal with
         | |- context [if ?c then _ else _] => destruct c eqn:?
         | |- context [match ?x with Some _ => _ | None => _ end] => destruct x eqn:?
         end;
  intros H; injection H as H1 H2 H3; subst; intros HN; try (exfalso; apply HN; reflexivity).
  all: match goal with Hn : (SysState.s64 ?x <? 0) = false |- _ => exact (sk64p_s64_nonneg_lt x Hn) end.
Qed.



Definition sk64p_copy_rest (g : gzst) (pos : Z) : Z -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS (Z * gzst) :=
  fun r hk => if r =? -1 then ZIface.sret (-1, g)
              else ZIface.sbind (GzErrorS.gz_msg_free_h hk g) (fun _ => ZIface.sret (pos, GzSeekM.gz_seek_copy g pos)).

Lemma sk64p_copy_split : forall hk g offset whence disp pos,
  GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkCopy disp pos ->
  GzSeekM.gzseek64_m hk g offset whence
  = ZIface.sbind (ZHooksS.gh_lseek hk (gz_fd g) disp SysState.SEEK_CUR) (fun r => sk64p_copy_rest g pos r hk).
Proof. intros hk g offset whence disp pos HP. unfold GzSeekM.gzseek64_m. rewrite HP. reflexivity. Qed.

Lemma sk64p_copy_lseek_run : forall garb g disp (d : DSA) r s',
  SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
    SysState.SEEK_CUR = (r, DslZlibS.zt_errno (DState.d_t d), s') ->
  ZHooksS.gh_lseek (ZHooksS.hooksS garb) (gz_fd g) disp SysState.SEEK_CUR (ZHooksS.gs0 d)
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (r, ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s'
                   (DslZlibS.zt_errno (DState.d_t d)) []).
Proof.
  intros garb g disp d r s' HL. cbn [ZHooksS.hooksS ZHooksS.gh_lseek].
  unfold ZHooksS.sys_step, ZHooksS.gs0. cbn [ZHooksS.gs_sys ZHooksS.gs_errno].
  rewrite HL. reflexivity.
Qed.

 
Definition sk64p_msg_log (g : gzst) : list ZHooksD.zev :=
  match gz_msg_freed g with Some b => [ZHooksD.ZF b] | None => [] end.

Lemma sk64p_copy_rest_run : forall garb g pos r t sc cf s e l, r <> -1 ->
  sk64p_copy_rest g pos r (ZHooksS.hooksS garb) (ZHooksS.mkGS t sc cf s e l)
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((pos, GzSeekM.gz_seek_copy g pos), ZHooksS.mkGS t sc cf s e (sk64p_msg_log g ++ l)).
Proof.
  intros garb g pos r t sc cf s e l HR. unfold sk64p_copy_rest. cbv beta iota.
  destruct (r =? -1) eqn:E; [apply Z.eqb_eq in E; contradiction|].
  unfold GzErrorS.gz_msg_free_h, sk64p_msg_log. destruct (gz_msg_freed g) as [b|].
  - cbn [ZHooksS.hooksS ZHooksS.gh_free]. unfold ZHooksS.tramp_free. reflexivity.
  - reflexivity.
Qed.

 
Definition sk64p_back_rest (pos : Z) : Z * gzst -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS (Z * gzst) :=
  fun pr hk => let '(rr, g1) := pr in
               if rr =? -1 then ZIface.sret (-1, g1) else ZIface.sret (GzSeekM.gz_seek_tail g1 pos).

Lemma sk64p_rewind_run : forall garb g (d : DSA),
  exists (rr : Z) (g1 : gzst) (s1 : SysState.sysS) (e1 : Z) (l1 : list ZHooksD.zev),
    GzSeekM.gzrewind_m (ZHooksS.hooksS garb) g (ZHooksS.gs0 d)
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((rr, g1), ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1)
    /\ ((rr = -1 /\ g1 = g) \/ (rr = 0 /\ g1 = gz_reset_m g)).
Proof.
  intros garb g d.
  destruct (GzSeekM.gzrewind_ok g) eqn:HOK.
  2: { exists (-1), g, (DslZlibS.zt_sys (DState.d_t d)), (DslZlibS.zt_errno (DState.d_t d)), [].
       split; [exact (GzRewindPfA.gzrw_refuse_runA garb g d HOK) | left; split; reflexivity]. }
  destruct (SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g)
              (gz_start g) SysState.SEEK_SET) as [[r e'] s'] eqn:HLS.
  destruct (Z.eq_dec r (-1)) as [Er|Er].
  - subst r. exists (-1), g, s', e', [].
    split; [exact (GzRewindPfA.gzrw_lsfail_runA garb g d e' s' HOK HLS) | left; split; reflexivity].
  - destruct (sk64p_lseek_ok_any_e _ _ (DslZlibS.zt_errno (DState.d_t d)) _ _ _ _ _ _ HLS Er) as (HLS' & _).
    destruct (gz_msg_freed g) as [b|] eqn:HF.
    + exists 0, (gz_reset_m g), s', (DslZlibS.zt_errno (DState.d_t d)), [ZHooksD.ZF b].
      split; [exact (GzRewindPfA.gzrw_msg_runA garb g d r s' b HOK HLS' Er HF) | right; split; reflexivity].
    + exists 0, (gz_reset_m g), s', (DslZlibS.zt_errno (DState.d_t d)), [].
      split; [exact (GzRewindPfA.gzrw_ok_runA garb g d r s' HOK HLS' Er HF) | right; split; reflexivity].
Qed.

Lemma sk64p_back_rest_run : forall garb pos rr g1 t sc cf s e l,
  sk64p_back_rest pos (rr, g1) (ZHooksS.hooksS garb) (ZHooksS.mkGS t sc cf s e l)
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((if rr =? -1 then (-1, g1) else GzSeekM.gz_seek_tail g1 pos), ZHooksS.mkGS t sc cf s e ([] ++ l)).
Proof. intros. unfold sk64p_back_rest. cbv beta iota. destruct (rr =? -1); reflexivity. Qed.

 
Local Lemma sk64p_disjoint_from_sub : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n ->
  disjoint_from W a' n'.
Proof.
  induction W as [| [lo hi] W IH]; cbn; [auto|]. intros a n a' n' [H1 H2] Ha Hb. split; [lia | eapply IH; eauto].
Qed.
Local Lemma sk64p_cells_size_mapC4 : forall l : list Z,
  cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat.
Proof. induction l as [| v l IH]; cbn [map cells_size csize length]; [reflexivity | rewrite IH; lia]. Qed.
Local Lemma sk64p_cells_size_desc : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat.
Proof.
  induction l as [| d l IH]; cbn [map concat length]; [reflexivity |].
  rewrite cells_size_app, IH. unfold TrampSysStmt.desc_cells. cbn [cells_size csize]. lia.
Qed.
Local Lemma sk64p_cells_size_CB1 : forall n bs, cells_size [CB n bs] = n.
Proof. intros n bs. cbn [cells_size csize]. lia. Qed.
Local Lemma sk64p_Z_of_nat_1M : Z.of_nat 1048576 = 1048576.
Proof. vm_compute. reflexivity. Qed.
Local Lemma sk64p_Z_of_nat_4K : Z.of_nat 4096 = 4096.
Proof. vm_compute. reflexivity. Qed.
Local Lemma sk64p_Z_of_nat_1536 : Z.of_nat 1536 = 1536.
Proof. vm_compute. reflexivity. Qed.
Local Lemma sk64p_sys_cells_munch : forall segs B W m m' s,
  TrampSysStmt.sys_cells segs B m s -> munch W m m' -> wmono segs m m' ->
  disjoint_from W (TrampSysStmt.PLAN_TAB B) (TrampSysStmt.SYS_END B - TrampSysStmt.PLAN_TAB B) ->
  TrampSysStmt.sys_cells segs B m' s.
Proof.
  intros segs B W m m' s SC MU WM D. unfold TrampSysStmt.sys_cells in *.
  destruct SC as (C1 & C2 & C3 & C4 & (j & C5) & WF).
  pose proof WF as (L0 & _ & L2 & L3 & _ & L4 & L5 & L6 & _).
  unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
  split; [| split; [| split; [| split; [| split]]]].
  - eapply rw_cells_transport; [exact C1 | exact MU | exact WM |]. eapply sk64p_disjoint_from_sub; [exact D | |]; cbn; lia.
  - eapply rw_cells_transport; [exact C2 | exact MU | exact WM |]. eapply sk64p_disjoint_from_sub; [exact D | |];
      rewrite ?cells_size_app; cbn [cells_size csize]; rewrite ?cells_size_app, ?sk64p_cells_size_mapC4, ?sk64p_cells_size_desc;
      rewrite ?L4, ?L5, ?L6, ?L2; unfold SysState.NFD; cbn; lia.
  - eapply rw_cells_transport; [exact C3 | exact MU | exact WM |]. eapply sk64p_disjoint_from_sub; [exact D | lia |].
    rewrite sk64p_cells_size_CB1, sk64p_Z_of_nat_1536. lia.
  - eapply rw_cells_transport; [exact C4 | exact MU | exact WM |]. eapply sk64p_disjoint_from_sub; [exact D | lia |].
    rewrite sk64p_cells_size_CB1, sk64p_Z_of_nat_1M. lia.
  - exists j. eapply rw_cells_transport; [exact C5 | exact MU | exact WM |]. eapply sk64p_disjoint_from_sub; [exact D | lia |].
    rewrite sk64p_cells_size_CB1, sk64p_Z_of_nat_4K. lia.
  - exact WF.
Qed.

 
 
 
Local Ltac sk64red :=
  cbn [fst snd GzSeekM.gz_seek_copy gz_set_pos gz_set_avail_in gz_set_errmsg gz_set_skip gz_set_past gz_set_eof
       gz_set_have gz_set_next gz_set_msg gz_set_err
       gz_self gz_have gz_next gz_pos gz_mode gz_fd gz_path_blk gz_path gz_size gz_want gz_in gz_out gz_direct gz_junk
       gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_msg gz_next_in
       gz_avail_in gz_next_out gz_avail_out gz_strm].
Local Ltac sk64p_lits :=
  repeat match goal with |- context [Z.of_nat ?k] =>
    let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v end.

 
Lemma sk64p_msg_free_run : forall garb g (d : DSA),
  exists u, GzErrorS.gz_msg_free_h (ZHooksS.hooksS garb) g (ZHooksS.gs0 d)
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (u, ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
                      (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (sk64p_msg_log g)).
Proof.
  intros garb g d. unfold GzErrorS.gz_msg_free_h, sk64p_msg_log. destruct (gz_msg_freed g) as [b|].
  - cbn [ZHooksS.hooksS ZHooksS.gh_free]. unfold ZHooksS.tramp_free, ZHooksS.gs0. eexists. reflexivity.
  - unfold ZHooksS.gs0. eexists. reflexivity.
Qed.

 
Lemma sk64p_copy_same_blocks : forall g pos, GzStateRebuildP.gz_same_blocks g (GzSeekM.gz_seek_copy g pos).
Proof.
  intros g pos. unfold GzStateRebuildP.gz_same_blocks. sk64red.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. right. reflexivity.
Qed.

Lemma sk64p_copy_blks : forall g pos, gz_blks (GzSeekM.gz_seek_copy g pos) = gz_blks (gz_reset_m g).
Proof. intros g pos. reflexivity. Qed.

Lemma sk64p_ranges_copy : forall g pos, gz_ranges g -> 0 <= pos <= GzSeekM.GZ_OFF_MAX ->
  gz_ranges (GzSeekM.gz_seek_copy g pos).
Proof.
  intros g pos H Hp.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18
                 & H19 & H20 & H21 & (B1 & B2 & B3 & B4) & ((S0 & S1) & S2)).
  unfold gz_ranges, gz_posbound, gz_bytes_ok. sk64red.
  unfold gz_u32, gz_s32, gz_s64 in *. unfold Z_OK. unfold GZ_OFF_MAX, GzSeekM.GZ_OFF_MAX in *.
  split; [lia|]. split; [lia|].
  do 9 (split; [assumption|]).
  split; [lia|]. split; [lia|].
  do 4 (split; [assumption|]).
  split; [lia|]. split; [lia|]. split; [lia|]. split; [assumption|].
  split; [split; [exact B1|]; split; [exact I | split; [exact B3 | exact B4]]|].
  split; [split; lia | lia].
Qed.

 
Local Lemma sk64p_rw_app : forall segs (m : mem) A A' cs1 cs2, A' = A + Z.of_nat (cells_size cs1) ->
  (rw_cells segs m A (cs1 ++ cs2) <-> rw_cells segs m A cs1 /\ rw_cells segs m A' cs2).
Proof. intros segs m A A' cs1 cs2 ->. apply Startup_kit.rw_cells_app. Qed.

Lemma sk64p_c1_parts : forall segs (m : mem) p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells segs m p (GzSk64WalkLibA.sk64_c1_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells segs m p (firstn 23 (GzSk64WalkLibA.sk64_c1_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
  /\ rw_cells segs m (p + 120) [GzStateP.c4 (gz_err g)] /\ rw_cells segs m (p + 124) [CB 4 pad2]
  /\ rw_cells segs m (p + 128) [GzStateP.c8 ma]
  /\ rw_cells segs m (p + 136) (skipn 26 (GzSk64WalkLibA.sk64_c1_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
                                            zr1 zr2)).
Proof.
  intros segs m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 H.
  set (c := GzSk64WalkLibA.sk64_c1_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in *.
  assert (E : c = firstn 23 c ++ [GzStateP.c4 (gz_err g)] ++ [CB 4 pad2] ++ [GzStateP.c8 ma] ++ skipn 26 c)
    by reflexivity.
  rewrite E in H.
  apply (proj1 (sk64p_rw_app segs m p (p + 120) (firstn 23 c) _ ltac:(reflexivity))) in H. destruct H as [HA H].
  apply (proj1 (sk64p_rw_app segs m (p + 120) (p + 124) [GzStateP.c4 (gz_err g)] _
                  ltac:(cbn [cells_size csize GzStateP.c4 Nat.add]; sk64p_lits; lia))) in H. destruct H as [HB H].
  apply (proj1 (sk64p_rw_app segs m (p + 124) (p + 128) [CB 4 pad2] _
                  ltac:(cbn [cells_size csize Nat.add]; sk64p_lits; lia))) in H. destruct H as [HC H].
  apply (proj1 (sk64p_rw_app segs m (p + 128) (p + 136) [GzStateP.c8 ma] _
                  ltac:(cbn [cells_size csize GzStateP.c8 Nat.add]; sk64p_lits; lia))) in H. destruct H as [HD HE].
  split; [exact HA|]. split; [exact HB|]. split; [exact HC|]. split; [exact HD | exact HE].
Qed.

Lemma sk64p_c2_of_parts : forall segs (m : mem) p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells segs m p (firstn 23 (GzSk64WalkLibA.sk64_c1_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) ->
  rw_cells segs m (p + 120) [GzStateP.c4 0] -> rw_cells segs m (p + 124) [CB 4 pad2] ->
  rw_cells segs m (p + 128) [GzStateP.c8 0] ->
  rw_cells segs m (p + 136) (skipn 26 (GzSk64WalkLibA.sk64_c1_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
                                         zr1 zr2)) ->
  rw_cells segs m p (GzSk64WalkLibA.sk64_c2_cells g pa ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
Proof.
  intros segs m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HA HB HC HD HE.
  set (c := GzSk64WalkLibA.sk64_c1_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in *.
  assert (E : GzSk64WalkLibA.sk64_c2_cells g pa ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              = firstn 23 c ++ [GzStateP.c4 0] ++ [CB 4 pad2] ++ [GzStateP.c8 0] ++ skipn 26 c) by reflexivity.
  rewrite E.
  apply (proj2 (sk64p_rw_app segs m p (p + 120) (firstn 23 c) _ ltac:(reflexivity))). split; [exact HA|].
  apply (proj2 (sk64p_rw_app segs m (p + 120) (p + 124) [GzStateP.c4 0] _
                  ltac:(cbn [cells_size csize GzStateP.c4 Nat.add]; sk64p_lits; lia))). split; [exact HB|].
  apply (proj2 (sk64p_rw_app segs m (p + 124) (p + 128) [CB 4 pad2] _
                  ltac:(cbn [cells_size csize Nat.add]; sk64p_lits; lia))). split; [exact HC|].
  apply (proj2 (sk64p_rw_app segs m (p + 128) (p + 136) [GzStateP.c8 0] _
                  ltac:(cbn [cells_size csize GzStateP.c8 Nat.add]; sk64p_lits; lia))). split; [exact HD | exact HE].
Qed.

Section GzSk64PfA.
  Local Ltac clear_disj := repeat match goal with H : _ \/ _ |- _ => clear H end.
  Local Ltac flia := first [ (clear_disj; lia) | lia ].
  Local Ltac clear_disj_but K := repeat match goal with H : _ \/ _ |- _ => tryif constr_eq H K then fail else clear H end.
  Local Ltac flia_k K := first [ (clear_disj; lia) | (clear_disj_but K; lia) | lia ].
  Local Ltac is_zarith := lazymatch goal with
    | |- Z.le _ _ => idtac | |- Z.lt _ _ => idtac | |- Z.ge _ _ => idtac | |- Z.gt _ _ => idtac
    | |- le _ _ => idtac | |- lt _ _ => idtac | |- @eq Z _ _ => idtac | |- @eq nat _ _ => idtac
    | |- _ /\ _ => idtac | |- ~ _ => idtac end.
  Local Tactic Notation "dv" string(n) := fail 1 "SK64PFAIL" n.
  Context {rc : runConstT}.
   
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_fpA : Z -> Prop.
  #[local] Abbreviation sys_preA := (TrampSysStmt.sys_pre psegsAS AddrAS.d_fabsent).
  #[local] Abbreviation errno_preA := (TrampSysStmt.errno_pre psegsAS AddrAS.d_fabsent).
  #[local] Abbreviation sys_cellsA := (TrampSysStmt.sys_cells psegsAS AddrAS.d_fabsent).
  #[local] Abbreviation errno_addrA := (fun tp : word => errno_addr tp).
  #[local] Abbreviation RATPA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  #[local] Abbreviation call_preA :=
    (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallA.gz_call_postA rc psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation sk64p_repA := (GzStateA.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation seek_preA :=
    (@GzSeekSA.gz_seek_preA rc AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS
       atraces_okS aresv_okS gz_defrep gz_infrep).
  #[local] Abbreviation seek_postA :=
    (@GzSeekSAK.gz_seek_postAK rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS
       glob_shzS gz_defrep gz_infrep).

  

  Definition GZSEEK64_STACK_SA : Z :=
    80 + Z.max (Z.max TrampSysStmt.LSEEK_DEPTH ABase.AFREE_STACK) GzRewindPfA.GZREWIND_STACK_SA.
  #[local] Abbreviation DSTK := GZSEEK64_STACK_SA.
  #[local] Abbreviation TICKS := GzSeekPS.GZSEEK_TICKS.

  Lemma dstk64_ge : 96 <= DSTK.
  Proof. unfold GZSEEK64_STACK_SA, TrampSysStmt.LSEEK_DEPTH. lia. Qed.

   
  Hypothesis HPF : @GzCallA.GZA_PRE_FRAME rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L3 : @GzCallA.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallA.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallA.GZA_APRES_STK rc psegsAS apresS.
  Hypothesis L6 : GzCallA.GZA_RT_SHBASE psegsAS rt_cellsS.
  Hypothesis FDK : GzStateKeepA.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Hypothesis FIK : GzStateKeepA.GZA_INFREP_HEAP_KEEP gz_infrep.
  Lemma FDH64 : GzStateA.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Proof. exact (GzStateKeepA.gz_defrep_frame_of_keepA gz_defrep FDK). Qed.
  Lemma FIH64 : GzStateA.GZA_INFREP_HEAP_FRAME gz_infrep.
  Proof. exact (GzStateKeepA.gz_infrep_frame_of_keepA gz_infrep FIK). Qed.
  Lemma L1_64 : GzCallA.GZA_SYS_PRE psegsAS sys_preA sys_cellsA.
  Proof. unfold GzCallA.GZA_SYS_PRE. intros D m s sp tp lo (H1 & H2 & H3 & _). exact (conj H1 (conj H2 H3)). Qed.
  Lemma L2_64 : GzCallA.GZA_ERRNO_CELL psegsAS errno_preA errno_addrA.
  Proof. unfold GzCallA.GZA_ERRNO_CELL. intros D m sp tp errv (H1 & _). exact H1. Qed.
   
  Hypothesis LSEEK : TrampSysStmtSA.tramp_sys_lseekSA_stmt.
   
  Hypothesis WK_refuse_checks : GzSk64WalkStmtA.gzsk_refuse_checksA_stmt.
  Hypothesis WK_epi_ref : GzSk64WalkStmtA.gzsk_epi_refA_stmt.
  Hypothesis WK_checks_ok : GzSk64WalkStmtA.gzsk_checks_okA_stmt.
  Hypothesis WK_plan : GzSk64WalkStmtA.gzsk_planA_stmt.
  Hypothesis WK_dispatch : GzSk64WalkStmtA.gzsk_dispatchA_stmt.
  Hypothesis WK_tail_write : GzSk64WalkStmtA.gzsk_tail_writeA_stmt.
  Hypothesis WK_tail_read : GzSk64WalkStmtA.gzsk_tail_readA_stmt.
  Hypothesis WK_copy_call : GzSk64WalkStmtA.gzsk_copy_callA_stmt.
  Hypothesis WK_copy_ret : GzSk64WalkStmtA.gzsk_copy_retA_stmt.
  Hypothesis WK_copy_end : GzSk64WalkStmtA.gzsk_copy_endA_stmt.
  Hypothesis WK_back_ret : GzSk64WalkStmtA.gzsk_back_retA_stmt.
  Hypothesis ERRI : @GzSk64ErrInlineSA.gzsk_err_inlineA_stmt rc AHEAPS apresS sched_rep sched_fp
    rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
    aresv_okS RESV ABase.AFREE_STACK GzSeekPS.GZSEEK_TICKS.
  Hypothesis H_SYS_POST : forall (D T : Z) (L : alayout) (RNG : footprint) (m m' : mem) (st : PStateA) (d d' : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop)
      (W : list (Z * Z)) (s' : SysState.sysS) (e' : Z),
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    munch W m m' -> wmono psegsAS m m' ->
    Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp)
                      \/ ((exists k : ablk3, In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK)
                              /\ LibBlkMapA.ab3_addr k <= fst iv
                              /\ snd iv <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
                          /\ (forall a, fst iv <= a < snd iv -> X a))
                      \/ (fst iv < snd iv /\ forall a, fst iv <= a < snd iv -> sys_fpA a)
                      \/ (errno_addrA tp <= fst iv /\ snd iv <= errno_addrA tp + 4)) W ->
    mem_inv psegsAS m' -> stk psegsAS m' lo (bv_unsigned sp) ->
    sys_cellsA m' s' -> rw_cells psegsAS m' (errno_addrA tp) [C4 (Z_to_bv 64 e')] ->
    DslZlibS.zt_sys (DState.d_t d') = s' -> DslZlibS.zt_errno (DState.d_t d') = e' ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_blocks d' = DState.d_blocks d ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    call_postA D sp tp L RNG LB LBL FK X lo m st d' m' LBL fc B RNG.
  Hypothesis H_SYS_FP : forall a : Z,
    TrampSysStmt.PLAN_TAB AddrAS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAS.d_fabsent -> sys_fpA a.
  Hypothesis H_XSYS : forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (b : ablock)
      (a : Z),
    AHEAPS L RNG s LBs m -> In b LBs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b ->
    ~ (sys_fpA a \/ errno_addr (Z_to_bv 64 RATPA) <= a < errno_addr (Z_to_bv 64 RATPA) + 4).
  Hypothesis H_ERRNO_AMEM : amem_rng (errno_addr (Z_to_bv 64 RATPA)) 4.
  

  Variable LOCPS : Z.
  Hypothesis N_SYS : GzCallA.GZA_SYS_NEXT psegsAS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallA.GZA_ERRNO_NEXT psegsAS errno_preA errno_addrA.
  Hypothesis P_APRES : GzCallA.GZA_LOCPIN_APRES psegsAS apresS RATPA LOCPS.
  Hypothesis P_XSYS : GzCallA.GZA_LOCPIN_XSYS sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis Z_ERRNO : @GzCallA.GZA_ERRNO_ZAPART rc errno_addrA RATPA.
  Hypothesis A_LIST : GzCallA.GZA_APRES_LIST apresS.
  Hypothesis W_AHEAP : @GzCallA.GZA_AHEAP_WR rc psegsAS AHEAPS.
  Hypothesis W_RAUXV : @GzCallA.GZA_RAUXV_WR rc psegsAS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallA.GZA_SCHED_WR rc psegsAS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallA.GZA_SYS_WR rc psegsAS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallA.GZA_ERRNO_WR rc psegsAS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallA.GZA_RT_WR rc psegsAS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallA.GZA_GLOB_WR rc psegsAS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallA.GZA_STKSH_WR rc psegsAS AHEAPS.
  Hypothesis W_APRES : @GzCallA.GZA_APRES_WR rc psegsAS apresS.
  Hypothesis K_RAUXV : GzCallA.GZA_RAUXV_KEEP apresS rauxv_okA.
  Hypothesis K_SCHED : GzCallA.GZA_SCHED_KEEP apresS sched_rep.
  Hypothesis K_SYS : GzCallA.GZA_SYS_KEEP apresS sys_cellsA.
  Hypothesis K_ERRNO : GzCallA.GZA_ERRNO_KEEP psegsAS apresS errno_addrA RATPA.
  Hypothesis K_RT : GzCallA.GZA_RT_HEAP AHEAPS apresS rt_cellsS.
  Hypothesis K_GLOB : GzCallA.GZA_GLOB_KEEP apresS glob_shzS.
  Hypothesis K_STKSH : @GzCallA.GZA_STKSH_KEEP rc psegsAS apresS.
  Hypothesis A_TRANS : GzCallA.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallA.GZA_APRES_MONO apresS.
  Hypothesis A_DROP : GzCallA.GZA_APRES_DROP AHEAPS apresS.
  Hypothesis A_BRIDGE : forall LBs sp (X : Z -> Prop) (m m' : mem),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aheap_pres (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) LBs sp m m' -> apresS LBs sp X m m'.
  Hypothesis S_BLOCKS : GzCallA.GZA_SCHED_BLOCKS sched_rep.
  Hypothesis H_ROW : forall L : alayout, atraces_okS L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gzrewind + 472] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L).
   
  Hypothesis A_POS : GzCallA.GZA_AHEAP_POS AHEAPS.
  

  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Hypothesis P_SYS : GzCallA.GZA_SYS_PUSH psegsAS sys_preA.
  Hypothesis P_ERRNO : GzCallA.GZA_ERRNO_PUSH errno_preA.
  Hypothesis C_APRES : GzCallA.GZA_APRES_CLIENT psegsAS apresS aclientS.
  Hypothesis A_SHIFT : GzCallA.GZA_APRES_SHIFT apresS.
  Hypothesis C_STKSH : GzCallA.GZA_ACLIENT_STKSH aclientS.
  Hypothesis X_STKSH : GzCallA.GZA_XSYS_OFF_STKSH sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis W_LOCALE : @GzCallA.GZA_LOCALE_WR rc psegsAS AHEAPS RATPA.
  Hypothesis P_FRAME : @GzCallA.GZA_LOCPIN_FRAME rc psegsAS RATPA LOCPS.
  Hypothesis A_OFFSH : GzCallA.GZA_AHEAP_OFF_SHADOW AHEAPS.
  Hypothesis C_ABOVE : GzCallA.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis X_BELOW : @GzCallA.GZA_XSYS_BELOW rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis C_HEAP : GzCallA.GZA_ACLIENT_HEAP aclientS.
  Hypothesis X_OFFH : GzCallA.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
   
  Lemma H_BLKSH : forall (L L' : alayout) (RNG RNG' : footprint) (s s' : astateA) (LBs LBs' : list ablock)
      (m m' : mem) (k : ablk3) (x : Z),
    AHEAPS L RNG s LBs m -> AHEAPS L' RNG' s' LBs' m' ->
    In (GzCallA.to_ablockS k) LBs -> In (GzCallA.to_ablockS k) LBs' ->
    LibBlkMapA.ab3_addr k <= x < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
    m' (Mem.wa (shadow_of x)) = m (Mem.wa (shadow_of x)).
  Proof.
    exact (fun L L' RNG RNG' s s' LBs LBs' m m' k x HA HA' IN IN' Hx =>
             GzFreeStepSA.gz_blk_shadow_sameA AI L RNG s LBs m L' RNG' s' LBs' m' (fst (fst k))
               (LibBlkMapA.ab3_addr k) (LibBlkMapA.ab3_size k) x HA HA' IN IN' Hx).
  Qed.
   
  Lemma H_BLKEQ : GzCallA.GZA_AHEAP_BLK_EQ AHEAPS.
  Proof. exact (GzCallInstSA.gzc_aheap_blk_eqA AI). Qed.

   
  Lemma gzsk_rewind_specA :
    @GzSeekSAK.gzrewind_spec_sAK_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA LOCPS rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep
      GzRewindPfA.GZREWIND_STACK_SA.
  Proof. eapply GzRewindPfAK.gzrewind_spec_sAK; eassumption. Qed.

  

  Lemma gzsk_out_nextA : forall (L : alayout) (RNG : footprint) (s : astateA) (m : mem) (Lm : N -> option ablk3)
      (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (pa ma ia oa : Z),
    AHEAPS L RNG s (GzCallA.gz_blocksA LB LBL FK) m ->
    GzStateBlkA.gz_in_heapA Lm g LBL ->
    (forall k, In k (LB ++ LBL) ->
       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    GzReadM.gz_rhinv g -> 0 < gz_have g ->
    GzStateA.gzrestA gz_defrep gz_infrep m Lm p g pa ma ia oa ->
    0 < oa + gz_next g /\ oa + gz_next g + gz_have g < 2 ^ 63.
  Proof.
    intros L RNG s m Lm LB LBL FK p g pa ma ia oa AH INH HB RHI HP (_ & _ & _ & _ & HBUF & _).
    pose proof RHI as (_ & _ & SZ & _ & HNX & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZM & _).
    destruct (HNX HP) as (NX0 & NX1).
    destruct SZ as [(S0 & _ & _)| (SP0 & bi & ii & bo & oo & _ & _ & EO & LO)]; [exfalso; clear - S0 NX0 NX1 HP; lia|].
    assert (BF : GzStateP.gz_bufs g = true).
    { unfold GzStateP.gz_bufs. replace (gz_size g =? 0) with false by (symmetry; apply Z.eqb_neq; clear - SP0; lia).
      reflexivity. }
    destruct (HBUF BF) as (_ & BO). rewrite EO in BO. destruct BO as ((k & Lk & Ak & Sk) & _).
    destruct INH as (_ & HIN & _). destruct (HIN bo (sk64p_out_in g bo oo EO)) as (k' & Lk' & Ik').
    rewrite Lk in Lk'. injection Lk' as <-.
    assert (INB : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK))
      by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact Ik').
    pose proof (A_POS L RNG s _ m _ AH INB) as KP.
    destruct (HB k ltac:(apply in_or_app; right; exact Ik')) as (K0 & K1 & K2).
    pose proof (@ATOP_hi rc) as AH2.
    destruct k as [[kb ka] kn].
    cbn [GzCallA.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in KP, K0, K1, K2,
      Ak, Sk.
    clear - KP K2 Ak Sk LO NX0 NX1 HP AH2. lia.
  Qed.

   
   
   
  Lemma gzsk_refuse_postA : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m m' : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (lo B : Z),
    sk64p_repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g) ->
    (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ GzCallA.gz_whinvA psegsAS m (bmapA (DState.d_blocks d) LBL) p g) ->
    call_preA DSTK TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    (forall k, In k (LB ++ LBL) ->
       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    ATOP <= lo -> lo + 80 <= bv_unsigned sp -> lo <= bv_unsigned sp - DSTK ->
    munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    stk psegsAS m' lo (bv_unsigned sp) ->
    seek_postA DSTK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B ((-1, g), d) st RNG
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (ret_pc ra) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsAS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m m' st d LB LBL FK p g lo B Hrep HIH Hrd Hwr Hpre HB LOA LO80 LD MU WM MI' ST'.
    pose proof L1_64 as HL1. pose proof L2_64 as HL2.
    pose proof dstk64_ge as DG.
    assert (CHG : GzCallA.gz_stk_chgA psegsAS lo (bv_unsigned sp) m m')
      by (apply (GzEntryKitA.gz_chg_of_munchA m m' lo (bv_unsigned sp) 80); [lia | lia | exact MU | exact WM]).
    unfold GzSeekSAK.gz_seek_postAK. cbv beta iota.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity|].
    split; [eapply GzDpostSeqA.gz_call_post_frameA; eassumption|].
    split.
    { destruct CHG as (WM0 & EQ).
      exact (GzStateA.gzrepA_stk_chg gz_defrep gz_infrep m m' _ p g (LB ++ LBL) lo (bv_unsigned sp) FDH64 FIH64 Hrep
               (GzEntryKitA.gz_in_heap_appA _ g LB LBL HIH) HB LOA WM0 EQ). }
    split; [exact HIH|]. split; [exact Hrd|]. split.
    {
    intros HWm. destruct (Hwr HWm) as (HV & HW1 & HW2). split; [exact HV|]. split; [exact HW1|].
    intros Hsz. destruct (HW2 Hsz) as (b & sb & k & E1 & E2 & C). exists b, sb, k.
    split; [exact E1|]. split; [exact E2|].
    eapply rw_cells_transport; [exact C | exact MU | exact WM |].
     
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & _).
    destruct Hs as (k0 & Hk0 & Hka & Hks).
    assert (INk : In k0 (LB ++ LBL)).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k1 & Hk1 & Hin1).
      rewrite Hk0 in Hk1. injection Hk1 as <-. apply in_or_app; right; exact Hin1. }
    destruct (HB k0 INk) as (K0 & K1 & K2).
    unfold GzStateP.c8. cbn [disjoint_from cells_size csize].
    try split; try exact I; lia.
    }
    split.
    { unfold GzCallA.gz_lkeepA. intros x e k _ _ Hk. apply (LibBlkMapA.bmapA_In (DState.d_blocks d) _ x). exact Hk. }
    unfold GzReadSAW2.blk_mkeepA. intros b0 _ _. reflexivity.
  Qed.

   
   
   
  Lemma gzseek64_refuse_checks_routeA : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (offset whence lo B : Z),
    bv_signed a2 = whence -> gz_s32 whence ->
    ~ ((gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) /\ (gz_err g = Z_OK \/ gz_err g = GzSeekM.Z_BUF_ERROR)
       /\ (whence = SysState.SEEK_SET \/ whence = SysState.SEEK_CUR)) ->
    seek_preA DSTK TICKS a0 ra L RNG m st d LB LBL FK p g sp tp fc lo B ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
         (fun hk => GzSeekM.gzseek64_m hk g offset whence) d) st
      (seek_postA DSTK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gzseek64) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsAS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g offset whence lo B Ha2 HW32 Hbad PRE.
    destruct PRE as (Ha0 & Hp & Hrep & HIH & Hrd & Hwr & Hpre).
    pose proof L1_64 as HL1. pose proof L2_64 as HL2.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (-1, g) d st);
      [exact (gzsk_refuse_runA ZHooksD.G0 g offset whence d (gzsk_plan_refuse_checks g offset whence Hbad))|].
    pose proof dstk64_ge as DG. pose proof (@ATOP_hi rc) as AHI.
    assert (EN : mem_inv psegsAS m /\ stk psegsAS m lo (bv_unsigned sp)
                 /\ lo + 80 <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - DSTK
                 /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)
                 /\ shbase_ok psegsAS m /\ gz_fpA RNG p
                 /\ (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p)
                 /\ (0 <= p /\ p + 248 <= ATOP)
                 /\ (forall k, In k (LB ++ LBL) ->
                       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                       /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP)).
    { eapply GzEntryKitA.gz_entryA with (D := DSTK) (K := 80); try eassumption; lia. }
    destruct EN as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & _ & _ & _ & _ & Hrg & _ & _ & _ & _ & BLK).
    assert (MS32 : - 2 ^ 31 <= gz_mode g < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg; tauto).
    assert (ES32 : - 2 ^ 31 <= gz_err g < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg; tauto).
    assert (A0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (HWR : - 2 ^ 31 <= whence < 2 ^ 31) by (unfold gz_s32 in HW32; lia).
    assert (A2 : a2 = Z_to_bv 64 whence) by (apply sk64p_word_of_signed; [exact Ha2 | exact HWR]).
    eapply (WK_refuse_checks RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
              s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p whence g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1
              zr2 A0 Hp ltac:(lia) A2 HWR MS32 ES32).
    { unfold GZ_READ, GZ_WRITE, Z_OK, GzSeekM.Z_BUF_ERROR, SysState.SEEK_SET, SysState.SEEK_CUR in *. exact Hbad. }
    all: try eassumption.
    intros a1' a2' a3' a4' a5' a6' a7' m' MU WM MI' ST'. apply ExecF.evtF_done.
    assert (CHG : GzCallA.gz_stk_chgA psegsAS lo (bv_unsigned sp) m m')
      by (apply (GzEntryKitA.gz_chg_of_munchA m m' lo (bv_unsigned sp) 80); [lia | lia | exact MU | exact WM]).
    unfold GzSeekSAK.gz_seek_postAK. cbv beta iota.
    exists t0, t1, t2, a1', a2', a3', a4', a5', a6', a7', t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity|].
    split; [eapply GzDpostSeqA.gz_call_post_frameA; eassumption|].
    split.
    { destruct CHG as (WM0 & EQ).
      exact (GzStateA.gzrepA_stk_chg gz_defrep gz_infrep m m' _ p g (LB ++ LBL) lo (bv_unsigned sp) FDH64 FIH64 Hrep
               (GzEntryKitA.gz_in_heap_appA _ g LB LBL HIH) HB LOA WM0 EQ). }
    split; [exact HIH|]. split; [exact Hrd|]. split.
    {
    intros HWm. destruct (Hwr HWm) as (HV & HW1 & HW2). split; [exact HV|]. split; [exact HW1|].
    intros Hsz. destruct (HW2 Hsz) as (b & sb & k & E1 & E2 & C). exists b, sb, k.
    split; [exact E1|]. split; [exact E2|].
    eapply rw_cells_transport; [exact C | exact MU | exact WM |].
    unfold GzStateP.c8. cbn [disjoint_from cells_size csize]. lia.
    }
    split.
    { unfold GzCallA.gz_lkeepA. intros x e k _ _ Hk. apply (LibBlkMapA.bmapA_In (DState.d_blocks d) _ x). exact Hk. }
    unfold GzReadSAW2.blk_mkeepA. intros b0 _ _. reflexivity.
  Qed.

   
  

   
  Lemma gzsk_keep_frameA : forall (m m1 m' : mem) (Lm : N -> option ablk3) (p : Z) (g : gzst) (LBs : list ablk3)
      (lo : Z) (sp : word),
    munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m1 -> munch [(p, p + 120)] m1 m' ->
    ATOP <= lo -> lo <= bv_unsigned sp - 80 ->
    GzStateBlkA.gz_in_heapA Lm g LBs ->
    (forall k, In k LBs ->
       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    GzStateBlkA.gz_apartA Lm g p -> amem_rng p 248 -> 0 <= p -> p + 248 <= ATOP ->
    GzStateRebuildA.gz_stw_keepA Lm p g m m'.
  Proof.
    intros m m1 m' Lm p g LBs lo sp MU MU' LOA LD HIH HB Hap RV HP0 HPB.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (OWN : forall b k a, In b (GzStateBlkA.gz_ownedA g) -> Lm b = Some k ->
              LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
              0 <= a < ATOP /\ (a < p \/ p + 248 <= a)).
    { intros b k a Hb Hk Hr.
      assert (Hbb : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
      destruct HIH as (_ & HIN & _). destruct (HIN b Hbb) as (k' & Hk' & Hin'). rewrite Hk in Hk'. injection Hk' as <-.
      destruct (HB k Hin') as (K0 & K1 & K2). pose proof (Hap b k Hb Hk). lia. }
    assert (OWN0 : forall b k, In b (GzStateBlkA.gz_ownedA g) -> Lm b = Some k ->
              0 <= LibBlkMapA.ab3_addr k <= ATOP).
    { intros b k Hb Hk.
      assert (Hbb : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
      destruct HIH as (_ & HIN & _). destruct (HIN b Hbb) as (k' & Hk' & Hin'). rewrite Hk in Hk'. injection Hk' as <-.
      destruct (HB k Hin') as (K0 & K1 & K2). lia. }
     
    assert (BY : forall a, 0 <= a < ATOP -> m1 (wa a) = m (wa a)).
    { intros a Ha. apply MU. rewrite wa_unsigned by lia. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; lia. }
    assert (SH : forall a, 0 <= a <= ATOP -> m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros a Ha. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (R : 0 <= a / 8 + SHB < 2 ^ 64) by (unfold SHB; Z.div_mod_to_equations; lia).
      unfold amem_rng, SHB, HIGHMEM_LO in RV.
      transitivity (m1 (wa (a / 8 + SHB))).
      - apply MU'. rewrite wa_unsigned by exact R. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. unfold SHB.
        repeat split; try exact I; Z.div_mod_to_equations; lia.
      - apply MU. rewrite wa_unsigned by exact R. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. unfold SHB.
        repeat split; try exact I; Z.div_mod_to_equations; lia. }
    split; [| split].
    - intros a [Hpa|(b & k & Hb & Hk & Hr)] Hw.
      + transitivity (m1 (wa a)).
        * apply MU'. rewrite wa_unsigned by lia. unfold GzStateP.gz_state_w in Hw.
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; lia.
        * apply BY. lia.
      + destruct (OWN b k a Hb Hk Hr) as (R1 & R2).
        transitivity (m1 (wa a)).
        * apply MU'. rewrite wa_unsigned by lia. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; lia.
        * apply BY. lia.
    - intros a [Hpa|(b & k & Hb & Hk & Hr)]; apply SH; [lia|].
      destruct (OWN b k a Hb Hk Hr) as (R1 & R2). lia.
    - intros b k Hb Hk. apply SH. exact (OWN0 b k Hb Hk).
  Qed.

   
  

   
  Lemma gzseek64_refuse_late_routeA : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (offset whence lo B : Z),
    bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
    (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) -> (gz_err g = Z_OK \/ gz_err g = GzSeekM.Z_BUF_ERROR) ->
    (whence = SysState.SEEK_SET \/ whence = SysState.SEEK_CUR) ->
    GzBoundS.gz_bndU g ->
    GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkRefuse ->
    seek_preA DSTK TICKS a0 ra L RNG m st d LB LBL FK p g sp tp fc lo B ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
         (fun hk => GzSeekM.gzseek64_m hk g offset whence) d) st
      (seek_postA DSTK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gzseek64) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsAS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g offset whence lo B Ha1 Ha2 HW32 HM HE HW HBND HPL PRE.
    destruct PRE as (Ha0 & Hp & Hrep & HIH & Hrd & Hwr & Hpre).
    pose proof L1_64 as HL1. pose proof L2_64 as HL2.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (-1, g) d st);
      [exact (gzsk_refuse_runA ZHooksD.G0 g offset whence d HPL)|].
    pose proof dstk64_ge as DG. pose proof (@ATOP_hi rc) as AHI.
    assert (EN : mem_inv psegsAS m /\ stk psegsAS m lo (bv_unsigned sp)
                 /\ lo + 80 <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - DSTK
                 /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)
                 /\ shbase_ok psegsAS m /\ gz_fpA RNG p
                 /\ (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p)
                 /\ (0 <= p /\ p + 248 <= ATOP)
                 /\ (forall k, In k (LB ++ LBL) ->
                       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                       /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP)).
    { eapply GzEntryKitA.gz_entryA with (D := DSTK) (K := 80); try eassumption; lia. }
    destruct EN as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof ST as (LO0 & SPH & _).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & _ & _ & _ & _ & Hrg & _ & _ & _ & _ & BLK).
    assert (SPHI : bv_unsigned sp <= 2 ^ 47).
    { pose proof Hpre as Hpre0.
      destruct Hpre0 as [(_ & _ & _ & _ & P5 & _) (_ & _ & _ & _ & X5 & _)]. clear - P5 X5. lia. }
    pose proof BLK as (AL & SZ0 & RV).
    unfold gz_ranges, gz_u32, gz_s32, gz_s64 in Hrg.
    destruct Hrg as (Rhv & Rps & Rmd & Rfd & Rsz & Rwt & Rdr & Rjk & Rhw & Rag & Rst & Ref & Rpa & Rlv & Rsg & Rrs & Rfn
                     & Rsk & Rer & Rai & Rao & _ & _).
    unfold GzBoundS.gz_bndU, GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_BND in HBND.
    destruct HBND as ((Hsk0 & Hph) & Hsum3).
    assert (A0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (A1 : a1 = Z_to_bv 64 offset) by (apply sk64p_word_of_signed64; exact Ha1).
    assert (Ho : - 2 ^ 63 <= offset < 2 ^ 63) by (rewrite <- Ha1; apply sk64p_signed_range).
    assert (HWR : - 2 ^ 31 <= whence < 2 ^ 31) by (unfold gz_s32 in HW32; lia).
    assert (A2 : a2 = Z_to_bv 64 whence) by (apply sk64p_word_of_signed; [exact Ha2 | exact HWR]).
    assert (HE' : gz_err g = 0 \/ gz_err g = -5) by (unfold Z_OK, GzSeekM.Z_BUF_ERROR in HE; exact HE).
    assert (HW' : whence = 0 \/ whence = 1) by (unfold SysState.SEEK_SET, SysState.SEEK_CUR in HW; exact HW).
     
    eapply (WK_checks_ok RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
              s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              A0 Hp ltac:(clear - HPB; pose proof (@ATOP_hi rc); lia) HM HE' Hc MI ST LO80 LOA FSTK FIMG SB BLK FPA SEP).
    intros s1' a4' a5' a6' s3' s5' s7' m1 Es1 Ea5 Es3 Es5 Es7 MU1 WM1 MI1 ST1 FR1 Hc1 SZ1.
     
    eapply (WK_plan RNG _ ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1' (Z_to_bv 64 p)
              a1 a2 (Z_to_bv 64 (-1)) a5' a4' a6' a7 (Z_to_bv 64 (p + 24)) s3' s4 s5 s5' s7' s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 p offset
              whence g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              eq_refl eq_refl A1 A2 eq_refl Es3 Es7 Hp ltac:(clear - HPB; pose proof (@ATOP_hi rc); lia) HW' Ho Rpa
              ltac:(clear - Hsk0 Hph Hsum3 Rps Rsk Rpa Rhv; lia) ltac:(clear - Hsk0 Hph Hsum3 Rps Rsk Rpa Rhv; lia) ltac:(clear - Hsk0 Hph Hsum3 Rps Rsk Rpa Rhv; lia)
              Hc1 MI1 AL SZ1 RV FPA).
    -  
      intros HRF x8 x11 x12 x14 x16 x20 x22.
      eapply (WK_epi_ref RNG _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [exact MI1 | exact ST1 | exact FR1 | lia | exact LOA | lia | exact FSTK | exact FIMG |].
      intros ST'. apply ExecF.evtF_done.
      eapply gzsk_refuse_postA; eassumption.
    -  
      intros HGO a1'' a4'' a6''.
      pose proof (gzsk_pos0_range g whence) as P0R.
      assert (P0S : -2^63 < GzSk64WalkLibA.sk64_pos0 g whence).
      { clear - Hph Hsk0 Hsum3 Rps Rsk Rhv. unfold GzSk64WalkLibA.sk64_pos0. destruct (whence =? 0); [lia|].
        rewrite (GzSeekM.s64_id (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)))
          by (destruct (gz_past g =? 0); lia).
        destruct (gz_past g =? 0); lia. }
      destruct (gzsk_ovf_pass (GzSk64WalkLibA.sk64_pos0 g whence) offset (gz_pos g) Ho ltac:(clear - P0S; pose proof (gzsk_pos0_range g whence); lia) HGO) as (PR & P3).
      pose proof (gzsk_plan_split g offset whence HM HE HW) as PS. rewrite HPL, HGO in PS. cbv zeta in PS.
      destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)) eqn:RC; [discriminate|].
      destruct (SysState.s64 (GzSk64WalkLibA.sk64_pos0 g whence + offset) <? gz_pos g) eqn:LT; [|discriminate].
      destruct (gz_mode g =? GZ_READ) eqn:MR; [discriminate|].
      apply Z.ltb_lt in LT. apply Z.eqb_neq in MR.
      assert (MW : gz_mode g = GZ_WRITE) by (destruct HM as [HM|HM]; [contradiction | exact HM]).
      eapply (WK_dispatch RNG _ ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2
                (Z_to_bv 64 (p + 16)) s1' (Z_to_bv 64 p) a1 a1'' (Z_to_bv 64 (-1)) a5' (Z_to_bv 64 (gz_pos g)) a4''
                a6'' (Z_to_bv 64 (p + 24)) s3' (Z_to_bv 64 (SysState.s64 (GzSk64WalkLibA.sk64_pos0 g whence + offset)))
                (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) s5' s7' s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 p
                (SysState.s64 (GzSk64WalkLibA.sk64_pos0 g whence + offset)) g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2 eq_refl eq_refl eq_refl eq_refl eq_refl Ea5 Es3 eq_refl eq_refl Es7 Hp ltac:(lia) HM PR
                ltac:(lia) Rhw Hc1 MI1 AL SZ1 RV FPA).
      +  
        intros _ _ x11.
        eapply (WK_epi_ref RNG _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
          [exact MI1 | exact ST1 | exact FR1 | lia | exact LOA | lia | exact FSTK | exact FIMG |].
        intros ST'. apply ExecF.evtF_done.
        eapply gzsk_refuse_postA; eassumption.
      + intros _ HGE. exfalso. lia.
      + intros HR2. exfalso. rewrite MW in HR2. unfold GZ_READ, GZ_WRITE in HR2. lia.
      + intros HR2. exfalso. rewrite MW in HR2. unfold GZ_READ, GZ_WRITE in HR2. lia.
  Qed.

   
   
   
  Lemma gzseek64_tail_write_routeA : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (offset whence pos lo B : Z),
    bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
    gz_mode g = GZ_WRITE -> (gz_err g = Z_OK \/ gz_err g = GzSeekM.Z_BUF_ERROR) ->
    (whence = SysState.SEEK_SET \/ whence = SysState.SEEK_CUR) ->
    GzBoundS.gz_bndU g ->
    GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkTail pos ->
    seek_preA DSTK TICKS a0 ra L RNG m st d LB LBL FK p g sp tp fc lo B ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
         (fun hk => GzSeekM.gzseek64_m hk g offset whence) d) st
      (seek_postA DSTK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gzseek64) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsAS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g offset whence pos lo B Ha1 Ha2 HW32 HMW HE HW HBND HPL PRE.
    destruct PRE as (Ha0 & Hp & Hrep & HIH & Hrd & Hwr & Hpre).
    pose proof L1_64 as HL1. pose proof L2_64 as HL2.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _
             (GzSeekM.gz_seek_tail g pos) d st);
      [exact (gzsk_tail_runA ZHooksD.G0 g offset whence pos d HPL)|].
    pose proof dstk64_ge as DG. pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    assert (EN : mem_inv psegsAS m /\ stk psegsAS m lo (bv_unsigned sp)
                 /\ lo + 80 <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - DSTK
                 /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)
                 /\ shbase_ok psegsAS m /\ gz_fpA RNG p
                 /\ (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p)
                 /\ (0 <= p /\ p + 248 <= ATOP)
                 /\ (forall k, In k (LB ++ LBL) ->
                       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                       /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP)).
    { eapply GzEntryKitA.gz_entryA with (D := DSTK) (K := 80); try eassumption; flia. }
    destruct EN as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof ST as (LO0 & SPH & _).
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & _)].
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & LL1 & LL2 & LL3 & LL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
    pose proof BLK as (AL & SZ0 & RV).
    pose proof Hrg as Hrg0.
    unfold gz_ranges, gz_u32, gz_s32, gz_s64 in Hrg.
    destruct Hrg as (Rhv & Rps & Rmd & Rfd & Rsz & Rwt & Rdr & Rjk & Rhw & Rag & Rst & Ref & Rpa & Rlv & Rsg & Rrs & Rfn
                     & Rsk & Rer & Rai & Rao & _ & _).
    pose proof HBND as HBND0.
    unfold GzBoundS.gz_bndU, GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_BND in HBND.
    destruct HBND as ((Hsk0 & Hph) & Hsum3).
    destruct (Hwr HMW) as (HV0 & HWI).
    assert (A0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (A1 : a1 = Z_to_bv 64 offset) by (apply sk64p_word_of_signed64; exact Ha1).
    assert (Ho : - 2 ^ 63 <= offset < 2 ^ 63) by (rewrite <- Ha1; apply sk64p_signed_range).
    assert (HWR : - 2 ^ 31 <= whence < 2 ^ 31) by (unfold gz_s32 in HW32; flia).
    assert (A2 : a2 = Z_to_bv 64 whence) by (apply sk64p_word_of_signed; [exact Ha2 | exact HWR]).
    assert (HM : gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) by (right; exact HMW).
    assert (HE' : gz_err g = 0 \/ gz_err g = -5) by (unfold Z_OK, GzSeekM.Z_BUF_ERROR in HE; exact HE).
    assert (HW' : whence = 0 \/ whence = 1) by (unfold SysState.SEEK_SET, SysState.SEEK_CUR in HW; exact HW).
    assert (SPHI : bv_unsigned sp <= 2 ^ 47) by (clear - P5 X5; lia).
     
    destruct Hs as (k0 & Hk0 & Hka & Hks).
    assert (INk : In k0 (LB ++ LBL)).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k1 & Hk1 & Hin1).
      rewrite Hk0 in Hk1. injection Hk1 as <-. apply in_or_app; right; exact Hin1. }
    assert (INB0 : In (GzCallA.to_ablockS k0) (GzCallA.gz_blocksA LB LBL FK))
      by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; exact INk).
     
    eapply (WK_checks_ok RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
              s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              A0 Hp ltac:(clear - HPB; pose proof (@ATOP_hi rc); lia) HM HE' Hc MI ST LO80 LOA FSTK FIMG SB BLK FPA SEP).
    intros s1' a4' a5' a6' s3' s5' s7' m1 Es1 Ea5 Es3 Es5 Es7 MU1 WM1 MI1 ST1 FR1 Hc1 SZ1.
    pose proof (gzsk_plan_split g offset whence HM HE HW) as PS. rewrite HPL in PS.
    eapply (WK_plan RNG _ ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1' (Z_to_bv 64 p)
              a1 a2 (Z_to_bv 64 (-1)) a5' a4' a6' a7 (Z_to_bv 64 (p + 24)) s3' s4 s5 s5' s7' s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 p offset
              whence g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              eq_refl eq_refl A1 A2 eq_refl Es3 Es7 Hp ltac:(clear - HPB; pose proof (@ATOP_hi rc); lia) HW' Ho Rpa
              ltac:(clear - Hsk0 Hph Hsum3 Rps Rsk Rpa Rhv; lia) ltac:(clear - Hsk0 Hph Hsum3 Rps Rsk Rpa Rhv; lia) ltac:(clear - Hsk0 Hph Hsum3 Rps Rsk Rpa Rhv; lia)
              Hc1 MI1 AL SZ1 RV FPA).
    -  
      intros HRF. exfalso. rewrite HRF in PS. discriminate.
    - intros HGO a1'' a4'' a6''.
      assert (P0S : -2^63 < GzSk64WalkLibA.sk64_pos0 g whence).
      { clear - Hph Hsk0 Hsum3 Rps Rsk Rhv. unfold GzSk64WalkLibA.sk64_pos0. destruct (whence =? 0); [lia|].
        rewrite (GzSeekM.s64_id (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)))
          by (destruct (gz_past g =? 0); flia).
        destruct (gz_past g =? 0); flia. }
      destruct (gzsk_ovf_pass (GzSk64WalkLibA.sk64_pos0 g whence) offset (gz_pos g) Ho ltac:(clear - P0S; pose proof (gzsk_pos0_range g whence); lia) HGO) as (PR & P3x).
      rewrite HGO in PS. cbv zeta in PS.
      assert (RC : (gz_mode g =? GZ_READ) && (gz_how g =? COPY) = false) by (rewrite HMW; reflexivity).
      rewrite RC in PS.
      assert (MRf : (gz_mode g =? GZ_READ) = false) by (rewrite HMW; reflexivity).
      rewrite MRf in PS.
      destruct (SysState.s64 (GzSk64WalkLibA.sk64_pos0 g whence + offset) <? gz_pos g) eqn:LT; [discriminate|].
      injection PS as EP. apply Z.ltb_ge in LT.
      rewrite <- EP in PR, P3x, LT |- *.
       
      eapply (WK_dispatch RNG _ ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2
                (Z_to_bv 64 (p + 16)) s1' (Z_to_bv 64 p) a1 a1'' (Z_to_bv 64 (-1)) a5' (Z_to_bv 64 (gz_pos g)) a4''
                a6'' (Z_to_bv 64 (p + 24)) s3' (Z_to_bv 64 pos) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) s5' s7' s8 s9 s10 s11 t3 t4 t5 t6 F fc
                m1 p pos g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                eq_refl eq_refl eq_refl eq_refl eq_refl Ea5 Es3 eq_refl eq_refl Es7 Hp ltac:(clear - HPB; pose proof (@ATOP_hi rc); lia) HM
                PR ltac:(clear - Rps; lia) Rhw Hc1 MI1 AL SZ1 RV FPA).
      + intros _ HLT. exfalso. flia.
      + intros _ HGE a1''' a3'''.
        assert (HD : pos - gz_pos g <= GzSeekM.GZ_OFF_MAX).
        { first [ (clear - PR P3x Rps; unfold GzSeekM.GZ_OFF_MAX in *; destruct (Z.ltb_spec (gz_pos g) 0) as [N|N]; [specialize (P3x N)|]; lia) | dv "HD" ]. }
        eapply (WK_tail_write RNG _ ra sp gp tp t0 t1 t2 (Z_to_bv 64 (p + 16)) s1' (Z_to_bv 64 p)
                  a1''' a3''' (Z_to_bv 64 (-1)) a5' (Z_to_bv 64 (gz_pos g)) a4'' a6'' (Z_to_bv 64 (p + 24)) s3' (Z_to_bv 64 pos)
                  (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) s5' s7' s8 s9 s10 s11 t3 t4 t5 t6 s0 s1 s2 s3 s4 s5 s6 s7 ra F fc m1
                  lo p pos g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                  eq_refl eq_refl eq_refl Es3 eq_refl eq_refl Es7 Hp ltac:(flia) HMW
                  ltac:(unfold GzSeekM.GZ_OFF_MAX; flia) ltac:(flia) HD Hc1 MI1 AL SZ1 RV FPA FR1 ST1 LO80 LOA SPHI
                  FSTK FIMG SEP).
        intros m' t0' a1x a2x a3x a4x a5x a6x a7x nx' MU2 WM2 MI2 ST2 Hc2 SZ2. apply ExecF.evtF_done.
        rewrite (GzSk64WalkLibA.sk64_seek_tail_write_eq g pos HMW) in Hc2 |- *. cbn [snd] in Hc2.
        set (g' := gz_set_skip (SysState.s64 (pos - gz_pos g)) g) in *.
        assert (WMt : wmono psegsAS m m') by (eapply wmono_trans; [exact WM1 | exact WM2]).
        assert (MUW : munch [(bv_unsigned sp - 80, bv_unsigned sp); (p, p + 120)] m m').
        { intros x HO. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in HO. destruct HO as (O1 & O2 & _).
          rewrite (MU2 x) by (cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]; split; [exact O2 | exact I]).
          apply MU1. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [exact O1 | exact I]. }
        assert (KP : GzStateRebuildA.gz_stw_keepA (bmapA (DState.d_blocks d) LBL) p g m m')
          by (apply (gzsk_keep_frameA m m1 m' _ p g (LB ++ LBL) lo sp MU1 MU2 LOA ltac:(flia)
                       (GzEntryKitA.gz_in_heap_appA _ g LB LBL HIH) HB Hap RV HP0 HPB)).
        assert (SKR : 0 <= pos - gz_pos g < 2 ^ 63) by (unfold GzSeekM.GZ_OFF_MAX in HD; flia).
        assert (ES : SysState.s64 (pos - gz_pos g) = pos - gz_pos g) by (apply GzSeekM.s64_id; flia).
        unfold GzSeekSAK.gz_seek_postAK. cbv beta iota.
        exists t0', t1, t2, a1x, a2x, a3x, a4x, a5x, a6x, a7x, t3, t4, t5, t6, F, fc, m', LBL.
        split; [reflexivity|].
        split.
        { eapply GzDpostSeqA.gz_call_post_wrA with (spk := bv_unsigned sp - 80)
            (W := [(bv_unsigned sp - 80, bv_unsigned sp); (p, p + 120)]).
          all: try eassumption.
          all: try (clear_disj; lia).
          constructor; [left; cbn [fst snd]; flia|].
          constructor; [right; cbn [fst snd]; split | constructor].
          - exists k0. split; [exact INB0 | first [ (rewrite Hka; clear - Hks; lia) | flia ]].
          - intros a Ha. left. flia. }
        split.
        { apply (GzStateRebuildA.gzrepA_rebuild gz_defrep gz_infrep m m' _ p g g' pa ma ia oa nx' st0 jk hw ef rs fn ni
                   no ao pad1 pad2 zr1 zr2 FDH64 FIH64 Hrep).
          - unfold GzStateRebuildP.gz_same_blocks, g'. cbn. repeat split; left; reflexivity.
          - exact Hrest.
          - unfold g'. unfold gz_ranges, gz_bytes_ok, gz_posbound in Hrg0 |- *. cbn. rewrite ES.
            unfold gz_u32, gz_s32, gz_s64, GZ_OFF_MAX in *.
            first [ (clear - Hrg0 SKR PR HV0; intuition lia) | (clear_disj; intuition lia) ].
          - exact Hbf.
          - right. exact HMW.
          - exact LL1. - exact LL2. - exact LL3. - exact LL4.
          - exact WMt.
          - exact KP.
          - exact Hc2. }
        split; [exact HIH|].
        split; [intros HR; exfalso; unfold g' in HR; cbn in HR; rewrite HMW in HR; unfold GZ_READ, GZ_WRITE in HR; flia|]. split.
        {
        intros _. split; [exact HV0|].
        destruct HWI as (HWK & HW2). split.
        { pose proof (GzSeekM.gz_wokw_seek_tail g pos HMW HWK ltac:(flia) HD) as WK.
          rewrite (GzSk64WalkLibA.sk64_seek_tail_write_eq g pos HMW) in WK. exact WK. }
        intros Hsz. destruct (HW2 Hsz) as (b & sb & k & E1 & E2 & C). exists b, sb, k.
        split; [exact E1|]. split; [exact E2|].
        eapply rw_cells_transport; [exact C | exact MUW | exact WMt |].
        unfold GzStateP.c8. cbn [disjoint_from cells_size csize]. flia.
        }
        split.
        { unfold GzCallA.gz_lkeepA. intros x e k _ _ Hk. apply (LibBlkMapA.bmapA_In (DState.d_blocks d) _ x). exact Hk. }
        unfold GzReadSAW2.blk_mkeepA. intros b0 _ _. reflexivity.
      + intros HR2. exfalso. rewrite HMW in HR2. unfold GZ_READ, GZ_WRITE in HR2. flia.
      + intros HR2. exfalso. rewrite HMW in HR2. unfold GZ_READ, GZ_WRITE in HR2. flia.
  Qed.

   
  

   
  Lemma gzseek64_tail_read_routeA : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (offset whence pos lo B : Z),
    bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
    gz_mode g = GZ_READ -> (gz_err g = Z_OK \/ gz_err g = GzSeekM.Z_BUF_ERROR) ->
    (whence = SysState.SEEK_SET \/ whence = SysState.SEEK_CUR) ->
    GzBoundS.gz_bndU g ->
    GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkTail pos ->
    seek_preA DSTK TICKS a0 ra L RNG m st d LB LBL FK p g sp tp fc lo B ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
         (fun hk => GzSeekM.gzseek64_m hk g offset whence) d) st
      (seek_postA DSTK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gzseek64) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsAS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g offset whence pos lo B Ha1 Ha2 HW32 HMR HE HW HBND HPL PRE.
    destruct PRE as (Ha0 & Hp & Hrep & HIH & Hrd & Hwr & Hpre).
    pose proof L1_64 as HL1. pose proof L2_64 as HL2.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _
             (GzSeekM.gz_seek_tail g pos) d st);
      [exact (gzsk_tail_runA ZHooksD.G0 g offset whence pos d HPL)|].
    pose proof dstk64_ge as DG. pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    assert (EN : mem_inv psegsAS m /\ stk psegsAS m lo (bv_unsigned sp)
                 /\ lo + 80 <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - DSTK
                 /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)
                 /\ shbase_ok psegsAS m /\ gz_fpA RNG p
                 /\ (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p)
                 /\ (0 <= p /\ p + 248 <= ATOP)
                 /\ (forall k, In k (LB ++ LBL) ->
                       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                       /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP)).
    { eapply GzEntryKitA.gz_entryA with (D := DSTK) (K := 80); try eassumption; flia. }
    destruct EN as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof ST as (LO0 & SPH & _).
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & _)].
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & LL1 & LL2 & LL3 & LL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
    pose proof BLK as (AL & SZ0 & RV).
    pose proof Hrg as Hrg0.
    unfold gz_ranges, gz_u32, gz_s32, gz_s64 in Hrg.
    destruct Hrg as (Rhv & Rps & Rmd & Rfd & Rsz & Rwt & Rdr & Rjk & Rhw & Rag & Rst & Ref & Rpa & Rlv & Rsg & Rrs & Rfn
                     & Rsk & Rer & Rai & Rao & _ & _).
    pose proof HBND as HBND0.
    unfold GzBoundS.gz_bndU, GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_BND in HBND.
    destruct HBND as ((Hsk0 & Hph) & Hsum3).
    pose proof (Hrd HMR) as RHI.
    assert (A0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (A1 : a1 = Z_to_bv 64 offset) by (apply sk64p_word_of_signed64; exact Ha1).
    assert (Ho : - 2 ^ 63 <= offset < 2 ^ 63) by (rewrite <- Ha1; apply sk64p_signed_range).
    assert (HWR : - 2 ^ 31 <= whence < 2 ^ 31) by (unfold gz_s32 in HW32; flia).
    assert (A2 : a2 = Z_to_bv 64 whence) by (apply sk64p_word_of_signed; [exact Ha2 | exact HWR]).
    assert (HM : gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) by (left; exact HMR).
    assert (HE' : gz_err g = 0 \/ gz_err g = -5) by (unfold Z_OK, GzSeekM.Z_BUF_ERROR in HE; exact HE).
    assert (HW' : whence = 0 \/ whence = 1) by (unfold SysState.SEEK_SET, SysState.SEEK_CUR in HW; exact HW).
    assert (SPHI : bv_unsigned sp <= 2 ^ 47) by (clear - P5 X5; lia).
     
    destruct Hs as (k0 & Hk0 & Hka & Hks).
    assert (INk : In k0 (LB ++ LBL)).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k1 & Hk1 & Hin1).
      rewrite Hk0 in Hk1. injection Hk1 as <-. apply in_or_app; right; exact Hin1. }
    assert (INB0 : In (GzCallA.to_ablockS k0) (GzCallA.gz_blocksA LB LBL FK))
      by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; exact INk).
    

    assert (NLV : GzStateP.gz_next_live g = (0 <? gz_have g))
      by (unfold GzStateP.gz_next_live, GzStateP.gz_rd; rewrite HMR, Z.eqb_refl; reflexivity).
    assert (PNX : 0 < gz_have g ->
                  0 < (if GzStateP.gz_next_live g then oa + gz_next g else nx mod 2^64)
                  /\ (if GzStateP.gz_next_live g then oa + gz_next g else nx mod 2^64) + gz_have g < 2^64).
    { intros H0. rewrite NLV. replace (0 <? gz_have g) with true by (symmetry; apply Z.ltb_lt; exact H0).
      destruct (gzsk_out_nextA L RNG _ m _ LB LBL FK p g pa ma ia oa P1 HIH HB RHI H0 Hrest) as [O1 O2].
      clear - O1 O2 H0. split; lia. }
    assert (PNR : 0 <= (if GzStateP.gz_next_live g then oa + gz_next g else nx mod 2^64) < 2^64).
    { destruct (Z.ltb_spec 0 (gz_have g)) as [H0|H0].
      - destruct (PNX H0) as [O1 O2]. clear - O1 O2 H0. lia.
      - rewrite NLV. replace (0 <? gz_have g) with false by (symmetry; apply Z.ltb_ge; exact H0).
        apply Z.mod_pos_bound. flia. }
    assert (PXN : gz_pos g + gz_have g < 2^63) by (clear - Hsk0 Hsum3; lia).
     
    eapply (WK_checks_ok RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
              s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              A0 Hp ltac:(clear - HPB; pose proof (@ATOP_hi rc); lia) HM HE' Hc MI ST LO80 LOA FSTK FIMG SB BLK FPA SEP).
    intros s1' a4' a5' a6' s3' s5' s7' m1 Es1 Ea5 Es3 Es5 Es7 MU1 WM1 MI1 ST1 FR1 Hc1 SZ1.
    pose proof (gzsk_plan_split g offset whence HM HE HW) as PS. rewrite HPL in PS.
    eapply (WK_plan RNG _ ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1' (Z_to_bv 64 p)
              a1 a2 (Z_to_bv 64 (-1)) a5' a4' a6' a7 (Z_to_bv 64 (p + 24)) s3' s4 s5 s5' s7' s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 p offset
              whence g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              eq_refl eq_refl A1 A2 eq_refl Es3 Es7 Hp ltac:(clear - HPB; pose proof (@ATOP_hi rc); lia) HW' Ho Rpa
              ltac:(clear - Hsk0 Hph Hsum3 Rps Rsk Rpa Rhv; lia) ltac:(clear - Hsk0 Hph Hsum3 Rps Rsk Rpa Rhv; lia) ltac:(clear - Hsk0 Hph Hsum3 Rps Rsk Rpa Rhv; lia)
              Hc1 MI1 AL SZ1 RV FPA).
    -  
      intros HRF. exfalso. rewrite HRF in PS. discriminate.
    - intros HGO a1'' a4'' a6''.
      assert (P0S : -2^63 < GzSk64WalkLibA.sk64_pos0 g whence).
      { clear - Hph Hsk0 Hsum3 Rps Rsk Rhv. unfold GzSk64WalkLibA.sk64_pos0. destruct (whence =? 0); [lia|].
        rewrite (GzSeekM.s64_id (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)))
          by (destruct (gz_past g =? 0); flia).
        destruct (gz_past g =? 0); flia. }
      destruct (gzsk_ovf_pass (GzSk64WalkLibA.sk64_pos0 g whence) offset (gz_pos g) Ho ltac:(clear - P0S; pose proof (gzsk_pos0_range g whence); lia) HGO) as (PR & P3x).
      rewrite HGO in PS. cbv zeta in PS.
      destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)) eqn:RC; [discriminate|].
      assert (HHC : gz_how g <> COPY).
      { rewrite HMR, Z.eqb_refl in RC. cbn [andb] in RC. apply Z.eqb_neq in RC. exact RC. }
      destruct (SysState.s64 (GzSk64WalkLibA.sk64_pos0 g whence + offset) <? gz_pos g) eqn:LT;
        [destruct (gz_mode g =? GZ_READ); discriminate|].
      injection PS as EP. apply Z.ltb_ge in LT.
      rewrite <- EP in PR, P3x, LT |- *.
       
      eapply (WK_dispatch RNG _ ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2
                (Z_to_bv 64 (p + 16)) s1' (Z_to_bv 64 p) a1 a1'' (Z_to_bv 64 (-1)) a5' (Z_to_bv 64 (gz_pos g)) a4''
                a6'' (Z_to_bv 64 (p + 24)) s3' (Z_to_bv 64 pos) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) s5' s7' s8 s9 s10 s11 t3 t4 t5 t6 F fc
                m1 p pos g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                eq_refl eq_refl eq_refl eq_refl eq_refl Ea5 Es3 eq_refl eq_refl Es7 Hp ltac:(clear - HPB; pose proof (@ATOP_hi rc); lia) HM
                PR ltac:(clear - Rps; lia) Rhw Hc1 MI1 AL SZ1 RV FPA).
      + intros HWm. exfalso. rewrite HMR in HWm. unfold GZ_READ, GZ_WRITE in HWm. flia.
      + intros _ HGE a1''' a3'''.
        assert (HD : pos - gz_pos g <= GzSeekM.GZ_OFF_MAX).
        { first [ (clear - PR P3x Rps; unfold GzSeekM.GZ_OFF_MAX in *; destruct (Z.ltb_spec (gz_pos g) 0) as [N|N]; [specialize (P3x N)|]; lia) | dv "HD" ]. }
        assert (Hc1' : rw_cells psegsAS m1 p (GzStateP.gz_cells g pa ma ia oa (nx mod 2^64) st0 jk hw ef rs fn ni no ao
                                                 pad1 pad2 zr1 zr2))
          by (rewrite sk64p_cells_nx_mod; exact Hc1).
        eapply (WK_tail_read RNG _ ra sp gp tp t0 t1 t2 (Z_to_bv 64 (p + 16)) s1' (Z_to_bv 64 p)
                  a1''' a3''' (Z_to_bv 64 (-1)) a5' (Z_to_bv 64 (gz_pos g)) a4'' a6'' (Z_to_bv 64 (p + 24)) s3' (Z_to_bv 64 pos)
                  (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) s5' s7' s8 s9 s10 s11 t3 t4 t5 t6 s0 s1 s2 s3 s4 s5 s6 s7 ra F fc m1
                  lo p pos g pa ma ia oa (nx mod 2^64) st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                  eq_refl eq_refl eq_refl Es3 eq_refl eq_refl Es7 Hp ltac:(flia) HMR
                  ltac:(unfold GzSeekM.GZ_OFF_MAX; flia) ltac:(flia) HD ltac:(flia) PNX PNR PXN Hc1' MI1 AL SZ1 RV FPA
                  FR1 ST1 LO80 LOA SPHI FSTK FIMG SEP).
        intros m' t0' a1x a2x a3x a4x a5x a6x a7x nx' MU2 WM2 MI2 ST2 Hc2 SZ2. apply ExecF.evtF_done.
        destruct (sk64p_tail_read_parts g pos HMR ltac:(unfold GzSeekM.GZ_OFF_MAX in HD; flia) ltac:(flia))
          as (n & N0 & N1 & N2 & N3 & ET).
        pose proof (GzSeekM.gz_rhinv_seek_tail g pos RHI LT HD) as RH'.
        rewrite ET in Hc2, RH' |- *. cbn [snd] in Hc2, RH'.
        assert (WMt : wmono psegsAS m m') by (eapply wmono_trans; [exact WM1 | exact WM2]).
        assert (MUW : munch [(bv_unsigned sp - 80, bv_unsigned sp); (p, p + 120)] m m').
        { intros x HO. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in HO. destruct HO as (O1 & O2 & _).
          rewrite (MU2 x) by (cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]; split; [exact O2 | exact I]).
          apply MU1. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [exact O1 | exact I]. }
        assert (KP : GzStateRebuildA.gz_stw_keepA (bmapA (DState.d_blocks d) LBL) p g m m')
          by (apply (gzsk_keep_frameA m m1 m' _ p g (LB ++ LBL) lo sp MU1 MU2 LOA ltac:(flia)
                       (GzEntryKitA.gz_in_heap_appA _ g LB LBL HIH) HB Hap RV HP0 HPB)).
        unfold GzSeekSAK.gz_seek_postAK. cbv beta iota.
        exists t0', t1, t2, a1x, a2x, a3x, a4x, a5x, a6x, a7x, t3, t4, t5, t6, F, fc, m', LBL.
        split; [reflexivity|].
        split.
        { eapply GzDpostSeqA.gz_call_post_wrA with (spk := bv_unsigned sp - 80)
            (W := [(bv_unsigned sp - 80, bv_unsigned sp); (p, p + 120)]).
          all: try eassumption.
          all: try (clear_disj; lia).
          constructor; [left; cbn [fst snd]; flia|].
          constructor; [right; cbn [fst snd]; split | constructor].
          - exists k0. split; [exact INB0 | first [ (rewrite Hka; clear - Hks; lia) | flia ]].
          - intros a Ha. left. flia. }
        split.
        { apply (GzStateRebuildA.gzrepA_rebuild gz_defrep gz_infrep m m' _ p g
                   (GzSeekM.gz_seek_skip g (gz_have g - n) (gz_next g + n) (SysState.s64 (gz_pos g + n))
                      (SysState.s64 (pos - gz_pos g - n)))
                   pa ma ia oa nx' st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 FDH64 FIH64 Hrep).
          - unfold GzStateRebuildP.gz_same_blocks. repeat split; left; reflexivity.
          - apply (GzStateRewinA.gzrestA_rewin_out gz_defrep gz_infrep m _ p g _ pa ma ia oa Hrest);
              try reflexivity.
            apply sk64p_out_win_skip; [exact HMR | flia].
          - apply sk64p_ranges_skip; [exact Hrg0 | flia | unfold GzSeekM.GZ_OFF_MAX; flia | exact HD | flia | flia | exact N3].
          - exact Hbf.
          - left. exact HMR.
          - exact LL1. - exact LL2. - exact LL3. - exact LL4.
          - exact WMt.
          - exact KP.
          - exact Hc2. }
        split; [exact HIH|].
        split; [intros _; exact RH'|]. split.
        {
        intros HWm. exfalso. change (gz_mode g = GZ_WRITE) in HWm. rewrite HMR in HWm.
        unfold GZ_READ, GZ_WRITE in HWm. flia.
        }
        split.
        { unfold GzCallA.gz_lkeepA. intros x e k _ _ Hk. apply (LibBlkMapA.bmapA_In (DState.d_blocks d) _ x). exact Hk. }
        unfold GzReadSAW2.blk_mkeepA. intros b0 _ _. reflexivity.
      + intros _ _ HLT. exfalso. flia.
      + intros _ HC. exfalso. exact (HHC HC).
  Qed.

   
   
   
  Lemma gzsk_copy_fail_implA : forall RNG (g : gzst) offset whence disp pos (d : DSA) (st : PStateA)
      (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state) e' s',
    GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkCopy disp pos ->
    SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
      SysState.SEEK_CUR = (-1, e', s') ->
    ExecF.evtF psegsAS RNG
      (Q ((-1, g), ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' e' []) d) st RNG) ms ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
         (fun hk => GzSeekM.gzseek64_m hk g offset whence) d) st Q ms.
  Proof.
    intros RNG g offset whence disp pos d st Q ms e' s' HP HL HE.
    apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_unfoldA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0
                    (fun hk => GzSeekM.gzseek64_m hk g offset whence) d (-1, g) _ st Q ms
                    (gzsk_copy_fail_runA ZHooksD.G0 g offset whence disp pos d e' s' HP HL))).
    cbn [ZHooksS.gs_log ZHooksS.gs_with rev ZHooksD.replayD].
    apply ZliftSKitF.implMF_modify_l. exact HE.
  Qed.

  

  Lemma sk64p_sys_kept96 : forall (m m2 : mem) (lo : Z) (sp tp : word) (a : Z),
    munch [(bv_unsigned sp - 96, bv_unsigned sp);
           (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent, TrampSysStmt.SYS_END AddrAS.d_fabsent);
           (errno_addr tp, errno_addr tp + 4)] m m2 ->
    tp = Z_to_bv 64 RATPA -> ATOP <= lo -> lo <= bv_unsigned sp - 96 -> 0 <= a <= ATOP ->
    (a < ATOP -> ~ (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAS.d_fabsent) ->
     ~ (errno_addr tp <= a < errno_addr tp + 4) -> m2 (wa a) = m (wa a))
    /\ m2 (wa (shadow_of a)) = m (wa (shadow_of a)).
  Proof.
    intros m m2 lo sp tp a MU TPE LO LD Ha.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof H_ERRNO_AMEM as EA. rewrite <- TPE in EA.
    split.
    - intros Hlt N1 N2. apply MU. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite wa_unsigned by flia. repeat split; try exact I; flia.
    - apply MU. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. unfold shadow_of.
      assert (R : 0 <= Z.shiftr a 3 + SHB < 2 ^ 64)
        by (unfold SHB; rewrite Z.shiftr_div_pow2 by flia; change (2 ^ 3) with 8; Z.div_mod_to_equations; flia).
      rewrite wa_unsigned by exact R.
      unfold amem_rng, SHB, HIGHMEM_LO, TrampSysStmt.SYS_END, TrampSysStmt.PLAN_TAB in *.
      rewrite Z.shiftr_div_pow2 in * by flia. change (2 ^ 3) with 8 in *.
      repeat split; try exact I; Z.div_mod_to_equations; flia.
  Qed.

  Lemma gzseek64_copy_fail_routeA : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (offset whence disp pos lo B e' : Z) (s' : SysState.sysS),
    bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
    gz_mode g = GZ_READ -> gz_how g = COPY -> (gz_err g = Z_OK \/ gz_err g = GzSeekM.Z_BUF_ERROR) ->
    (whence = SysState.SEEK_SET \/ whence = SysState.SEEK_CUR) ->
    GzBoundS.gz_bndU g ->
    GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkCopy disp pos ->
    SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
      SysState.SEEK_CUR = (-1, e', s') ->
    seek_preA DSTK TICKS a0 ra L RNG m st d LB LBL FK p g sp tp fc lo B ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
         (fun hk => GzSeekM.gzseek64_m hk g offset whence) d) st
      (seek_postA DSTK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gzseek64) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsAS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g offset whence disp pos lo B e' s' Ha1 Ha2 HW32 HMR HHC HE HW HBND HPL HLS PRE.
    destruct PRE as (Ha0 & Hp & Hrep & HIH & Hrd & Hwr & Hpre).
    pose proof L1_64 as HL1. pose proof L2_64 as HL2.
    apply (gzsk_copy_fail_implA RNG g offset whence disp pos d st _ _ e' s' HPL HLS).
    pose proof dstk64_ge as DG. pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    assert (EN : mem_inv psegsAS m /\ stk psegsAS m lo (bv_unsigned sp)
                 /\ lo + 80 <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - DSTK
                 /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)
                 /\ shbase_ok psegsAS m /\ gz_fpA RNG p
                 /\ (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p)
                 /\ (0 <= p /\ p + 248 <= ATOP)
                 /\ (forall k, In k (LB ++ LBL) ->
                       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                       /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP)).
    { eapply GzEntryKitA.gz_entryA with (D := DSTK) (K := 80); try eassumption; flia. }
    destruct EN as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & _)].
    destruct P6 as (SC & _ & _ & _ & S2 & TP). destruct P7 as (ER & S1 & S3).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & LL1 & LL2 & LL3 & LL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
    pose proof BLK as (AL & SZ0 & RV).
    unfold gz_ranges, gz_u32, gz_s32, gz_s64 in Hrg.
    destruct Hrg as (Rhv & Rps & Rmd & Rfd & Rsz & Rwt & Rdr & Rjk & Rhw & Rag & Rst & Ref & Rpa & Rlv & Rsg & Rrs & Rfn
                     & Rsk & Rer & Rai & Rao & _ & _).
    unfold GzBoundS.gz_bndU, GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_BND in HBND.
    destruct HBND as ((Hsk0 & Hph) & Hsum3).
    assert (A0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (A1 : a1 = Z_to_bv 64 offset) by (apply sk64p_word_of_signed64; exact Ha1).
    assert (Ho : - 2 ^ 63 <= offset < 2 ^ 63) by (rewrite <- Ha1; apply sk64p_signed_range).
    assert (HWR : - 2 ^ 31 <= whence < 2 ^ 31) by (unfold gz_s32 in HW32; flia).
    assert (A2 : a2 = Z_to_bv 64 whence) by (apply sk64p_word_of_signed; [exact Ha2 | exact HWR]).
    assert (HM : gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) by (left; exact HMR).
    assert (HE' : gz_err g = 0 \/ gz_err g = -5) by (unfold Z_OK, GzSeekM.Z_BUF_ERROR in HE; exact HE).
    assert (HW' : whence = 0 \/ whence = 1) by (unfold SysState.SEEK_SET, SysState.SEEK_CUR in HW; exact HW).
    assert (SPHI : bv_unsigned sp <= 2 ^ 47) by (clear - P5 X5; lia).
    assert (P2x : p + 248 <= 2 ^ 64) by (clear - HPB AHI; lia).
    assert (LD96 : lo <= bv_unsigned sp - 96) by (clear - LD DG; lia).
    assert (SEP96 : p + 248 <= bv_unsigned sp - 96 \/ bv_unsigned sp <= p) by (left; clear - HPB LOA LD96; lia).
    assert (S1' : errno_addr tp + 4 <= bv_unsigned sp - 96 \/ bv_unsigned sp <= errno_addr tp)
      by (clear - S1 DG; lia).
    assert (S2' : TrampSysStmt.SYS_END AddrAS.d_fabsent <= bv_unsigned sp - 96
                  \/ bv_unsigned sp <= TrampSysStmt.PLAN_TAB AddrAS.d_fabsent) by (clear - S2 DG; lia).
     
    pose proof H_XSYS as HX. rewrite <- X1 in HX.
    pose proof H_ERRNO_AMEM as RERR. rewrite <- X1 in RERR.
    assert (XSk : forall k a, In k (LB ++ LBL) ->
              LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
              ~ (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAS.d_fabsent)
              /\ ~ (errno_addr tp <= a < errno_addr tp + 4)).
    { intros k a Hin Hr.
      assert (INB : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK))
        by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
      pose proof (HX _ _ _ _ _ _ a P1 INB Hr) as N.
      split; intros C; apply N; [left; apply H_SYS_FP; exact C | right; exact C]. }
    destruct Hs as (k0 & Hk0 & Hka & Hks).
    assert (INk : In k0 (LB ++ LBL)).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k1 & Hk1 & Hin1).
      rewrite Hk0 in Hk1. injection Hk1 as <-. apply in_or_app; right; exact Hin1. }
    assert (XSp : forall a, p <= a < p + 248 ->
              ~ (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAS.d_fabsent)
              /\ ~ (errno_addr tp <= a < errno_addr tp + 4))
      by (intros a Ha; apply (XSk k0 a INk); clear - Ha Hka Hks; lia).
    assert (PS0 : TrampSysStmt.PLAN_TAB AddrAS.d_fabsent < TrampSysStmt.SYS_END AddrAS.d_fabsent)
      by (unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; flia).
    assert (S4b : p + 248 <= TrampSysStmt.PLAN_TAB AddrAS.d_fabsent \/ TrampSysStmt.SYS_END AddrAS.d_fabsent <= p).
    { destruct (Z_le_gt_dec (p + 248) (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent)) as [C|C]; [left; exact C|].
      destruct (Z_le_gt_dec (TrampSysStmt.SYS_END AddrAS.d_fabsent) p) as [C2|C2]; [right; exact C2|].
      exfalso.
      apply (proj1 (XSp (Z.max p (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent)) ltac:(clear - C C2 PS0; lia))).
      clear - C C2 PS0. lia. }
    assert (S4c : p + 248 <= errno_addr tp \/ errno_addr tp + 4 <= p).
    { destruct (Z_le_gt_dec (p + 248) (errno_addr tp)) as [C|C]; [left; exact C|].
      destruct (Z_le_gt_dec (errno_addr tp + 4) p) as [C2|C2]; [right; exact C2|].
      exfalso. apply (proj2 (XSp (Z.max p (errno_addr tp)) ltac:(clear - C C2; lia))). clear - C C2. lia. }
     
    eapply (WK_checks_ok RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
              s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              A0 Hp ltac:(clear - HPB; pose proof (@ATOP_hi rc); lia) HM HE' Hc MI ST LO80 LOA FSTK FIMG SB BLK FPA SEP).
    intros s1' a4' a5' a6' s3' s5' s7' m1 Es1 Ea5 Es3 Es5 Es7 MU1 WM1 MI1 ST1 FR1 Hc1 SZ1.
     
    assert (SC1 : TrampSysStmt.sys_cells psegsAS AddrAS.d_fabsent m1 (DslZlibS.zt_sys (DState.d_t d))).
    { eapply sk64p_sys_cells_munch; [exact SC | exact MU1 | exact WM1 |].
      cbn [disjoint_from]. split; [clear - S2'; lia | exact I]. }
    assert (ER1 : rw_cells psegsAS m1 (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))]).
    { eapply rw_cells_transport; [exact ER | exact MU1 | exact WM1 |].
      cbn [disjoint_from cells_size csize]. split; [clear - S1'; lia | exact I]. }
    pose proof (gzsk_plan_split g offset whence HM HE HW) as PS. rewrite HPL in PS.
    eapply (WK_plan RNG _ ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1' (Z_to_bv 64 p)
              a1 a2 (Z_to_bv 64 (-1)) a5' a4' a6' a7 (Z_to_bv 64 (p + 24)) s3' s4 s5 s5' s7' s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 p offset
              whence g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              eq_refl eq_refl A1 A2 eq_refl Es3 Es7 Hp ltac:(clear - HPB; pose proof (@ATOP_hi rc); lia) HW' Ho Rpa
              ltac:(clear - Hsk0 Hph Hsum3 Rps Rsk Rpa Rhv; lia) ltac:(clear - Hsk0 Hph Hsum3 Rps Rsk Rpa Rhv; lia) ltac:(clear - Hsk0 Hph Hsum3 Rps Rsk Rpa Rhv; lia)
              Hc1 MI1 AL SZ1 RV FPA).
    -  
      intros HRF. exfalso. rewrite HRF in PS. discriminate.
    - intros HGO a1'' a4'' a6''.
      assert (P0S : -2^63 < GzSk64WalkLibA.sk64_pos0 g whence).
      { clear - Hph Hsk0 Hsum3 Rps Rsk Rhv. unfold GzSk64WalkLibA.sk64_pos0. destruct (whence =? 0); [lia|].
        rewrite (GzSeekM.s64_id (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)))
          by (destruct (gz_past g =? 0); flia).
        destruct (gz_past g =? 0); flia. }
      destruct (gzsk_ovf_pass (GzSk64WalkLibA.sk64_pos0 g whence) offset (gz_pos g) Ho ltac:(clear - P0S; pose proof (gzsk_pos0_range g whence); lia) HGO) as (PR & P3x).
      rewrite HGO in PS. cbv zeta in PS.
      assert (RC : (gz_mode g =? GZ_READ) && (gz_how g =? COPY) = true)
        by (rewrite HMR, HHC, !Z.eqb_refl; reflexivity).
      rewrite RC in PS. injection PS as ED EP.
      rewrite <- EP in PR, P3x, ED |- *.
      assert (HD2 : - 2 ^ 63 <= pos - gz_pos g < 2 ^ 63).
      { first [ (clear - PR P3x Rps; unfold GzSeekM.GZ_OFF_MAX in *; destruct (Z.ltb_spec (gz_pos g) 0) as [N|N]; [specialize (P3x N)|]; lia) | dv "HD" ]. }
      assert (HDH : - 2 ^ 63 <= pos - gz_pos g - gz_have g) by flia.
      assert (EDISP : disp = pos - gz_pos g - gz_have g).
      { rewrite ED. rewrite (GzSeekM.s64_id (gz_pos g + gz_have g)) by flia.
        rewrite (GzSeekM.s64_id (pos - (gz_pos g + gz_have g))) by flia. flia. }
      rewrite EDISP in HLS.
       
      eapply (WK_dispatch RNG _ ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2
                (Z_to_bv 64 (p + 16)) s1' (Z_to_bv 64 p) a1 a1'' (Z_to_bv 64 (-1)) a5' (Z_to_bv 64 (gz_pos g)) a4''
                a6'' (Z_to_bv 64 (p + 24)) s3' (Z_to_bv 64 pos) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) s5' s7' s8 s9 s10 s11 t3 t4 t5 t6 F fc
                m1 p pos g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                eq_refl eq_refl eq_refl eq_refl eq_refl Ea5 Es3 eq_refl eq_refl Es7 Hp ltac:(clear - HPB; pose proof (@ATOP_hi rc); lia) HM
                PR ltac:(clear - Rps; lia) Rhw Hc1 MI1 AL SZ1 RV FPA).
      + intros HWm. exfalso. rewrite HMR in HWm. unfold GZ_READ, GZ_WRITE in HWm. flia.
      + intros HT _ a1x a3x. exfalso. destruct HT as [HWm | (_ & HC)].
        * rewrite HMR in HWm. unfold GZ_READ, GZ_WRITE in HWm. flia.
        * exact (HC HHC).
      + intros _ HC. exfalso. exact (HC HHC).
      + intros _ _ a1''' a3'''.
         
        eapply (WK_copy_call LSEEK RNG _ ra sp gp tp t0 t1 t2 (Z_to_bv 64 (p + 16)) s1' (Z_to_bv 64 p)
                  a1''' a3''' (Z_to_bv 64 (-1)) a5' (Z_to_bv 64 (gz_pos g)) a4'' a6'' (Z_to_bv 64 (p + 24)) s3' (Z_to_bv 64 pos)
                  (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) s5' s7' s8 s9 s10 s11 t3 t4 t5 t6 s0 s1 s2 s3 s4 s5 s6 s7 ra F fc m1
                  lo p pos g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                  (DslZlibS.zt_sys (DState.d_t d)) (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))
                  eq_refl eq_refl eq_refl Es3 eq_refl eq_refl Es5 Hp P2x HMR PR Rps HD2 Rhv HDH Rfd Hc1 MI1 AL SZ1 RV FPA
                  FR1 ST1 LD96 LOA SPHI FSTK FIMG SC1 ER1 P16 RERR TP S1' S2' S3 SEP96 S4b S4c).
        intros m2 r e0 s0' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 LS MU2 WM2 MI2 ST2 FR2 Hc2 SZ2 SC2 ER2.
         
        rewrite (sk64p_lseek_fail_any_e _ _ (bv_unsigned (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))) _ _ _ _ _ HLS)
          in LS.
        injection LS as <- <- <-.
         
        eapply (WK_copy_ret RNG _ _ sp gp tp y5 y6 y7 (Z_to_bv 64 (p + 16))
                  s1' (Z_to_bv 64 (-1)) y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (Z.shiftr p 3 + SHB))
                  (Z_to_bv 64 SHB) (Z_to_bv 64 pos) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15))
                  (Z_to_bv 64 p) s8 s9 s10 s11 y28 y29 y30 y31 s0 s1 s2 s3 s4 s5 s6 s7 ra F fc m2
                  lo p pos (-1) g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Es1 eq_refl Hp P2x HMR HHC ltac:(flia)
                  Hc2 MI2 AL SZ2 RV FPA FR2 ST2 LO80 LOA SPHI FSTK FIMG SEP).
        2: { intros HN. exfalso. exact (HN eq_refl). }
        intros _.
        eapply (WK_epi_ref RNG _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
          [exact MI2 | exact ST2 | exact FR2 | flia | exact LOA | flia | exact FSTK | exact FIMG |].
        intros ST'. apply ExecF.evtF_done.
        unfold GzSeekSAK.gz_seek_postAK. cbv beta iota.
        destruct (GzRewindPfA.gzrw_lsfail_dA d e' s') as (D1 & D2 & D3 & D4 & D5 & D6).
        set (d' := ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' e' []) d) in *.
        assert (WMt : wmono psegsAS m m2) by (eapply wmono_trans; [exact WM1 | exact WM2]).
        assert (MUC : munch [(bv_unsigned sp - 96, bv_unsigned sp);
                             (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent, TrampSysStmt.SYS_END AddrAS.d_fabsent);
                             (errno_addr tp, errno_addr tp + 4)] m m2).
        { intros x HO. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in HO. destruct HO as (O1 & O2 & O3 & _).
          rewrite (MU2 x) by (cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]; split; [flia | split; [exact O2 | split; [exact O3 | exact I]]]).
          apply MU1. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [flia | exact I]. }
        exists y5, y6, y7, y11, y12, (Z_to_bv 64 (-1)), y14, y15, y16, y17, y28, y29, y30, y31, F, fc, m2, LBL.
        split; [reflexivity|].
        split.
        { apply (H_SYS_POST DSTK TICKS L RNG m m2 st d d' LB LBL FK ra sp tp fc lo B _ _ s' e' Hpre MUC WMt);
            try assumption.
          constructor; [left; cbn [fst snd]; clear - LD96; lia|].
          constructor; [right; right; left; cbn [fst snd]; split; [exact PS0 | intros a Ha; apply H_SYS_FP; exact Ha]|].
          constructor; [right; right; right; cbn [fst snd]; clear; flia | constructor]. }
        split.
        { rewrite D4.
          apply (GzStateA.gzrepA_agree gz_defrep gz_infrep m m2 _ _ p g FDH64 FIH64 Hrep WMt); [intros b _; reflexivity|].
          split.
          - intros a Hfp.
            assert (RA : exists k, In k (LB ++ LBL)
                         /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
            { destruct Hfp as [Hpa|(b & k & Hb & _ & Hk & Hr)].
              - exists k0. split; [exact INk | clear - Hpa Hka Hks; lia].
              - exists k. split; [| exact Hr]. apply in_or_app; right.
                eapply GzStateA.gz_in_heapA_blk; [exact HIH | exact Hb | exact Hk]. }
            destruct RA as (k & Hin & Hr). destruct (HB k Hin) as (K0 & K1 & K2).
            destruct (XSk k a Hin Hr) as (N1 & N2).
            assert (RA2 : 0 <= a <= ATOP) by (clear - K0 K1 K2 Hr; lia).
            destruct (sk64p_sys_kept96 m m2 lo sp tp a MUC X1 LOA LD96 RA2) as (KA & KS).
            split; [apply KA; [clear - K2 Hr; lia | exact N1 | exact N2] | exact KS].
          - intros b k Hb Hk.
            assert (Hin : In k (LB ++ LBL))
              by (apply in_or_app; right; eapply GzStateA.gz_in_heapA_blk; [exact HIH | exact Hb | exact Hk]).
            destruct (HB k Hin) as (K0 & K1 & K2).
            assert (RA3 : 0 <= LibBlkMapA.ab3_addr k <= ATOP) by (clear - K0 K1 K2; lia).
            exact (proj2 (sk64p_sys_kept96 m m2 lo sp tp (LibBlkMapA.ab3_addr k) MUC X1 LOA LD96 RA3)). }
        split; [rewrite D4; exact HIH|]. split; [exact Hrd|]. split.
        {
        intros HWm. exfalso. rewrite HMR in HWm. unfold GZ_READ, GZ_WRITE in HWm. flia.
        }
        split.
        { unfold GzCallA.gz_lkeepA. intros x e k _ _ Hk. apply (LibBlkMapA.bmapA_In (DState.d_blocks d) _ x). exact Hk. }
        unfold GzReadSAW2.blk_mkeepA. intros b0 _ _. rewrite D4. reflexivity.
  Qed.

   
  

   
  Lemma gzseek64_back_routeA : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (offset whence pos lo B : Z),
    bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
    gz_mode g = GZ_READ -> (gz_err g = Z_OK \/ gz_err g = GzSeekM.Z_BUF_ERROR) ->
    (whence = SysState.SEEK_SET \/ whence = SysState.SEEK_CUR) ->
    GzBoundS.gz_bndU g ->
    GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkBack pos ->
    GzCallA.gz_locale_pinA psegsAS LOCPS m tp ->
    seek_preA DSTK TICKS a0 ra L RNG m st d LB LBL FK p g sp tp fc lo B ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
         (fun hk => GzSeekM.gzseek64_m hk g offset whence) d) st
      (seek_postA DSTK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gzseek64) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsAS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g offset whence pos lo B Ha1 Ha2 HW32 HMR HE HW HBND HPL PIN PRE.
    destruct PRE as (Ha0 & Hp & Hrep & HIH & Hrd & Hwr & Hpre).
    pose proof L1_64 as HL1. pose proof L2_64 as HL2.
    pose proof dstk64_ge as DG. pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    assert (EN : mem_inv psegsAS m /\ stk psegsAS m lo (bv_unsigned sp)
                 /\ lo + 80 <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - DSTK
                 /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)
                 /\ shbase_ok psegsAS m /\ gz_fpA RNG p
                 /\ (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p)
                 /\ (0 <= p /\ p + 248 <= ATOP)
                 /\ (forall k, In k (LB ++ LBL) ->
                       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                       /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP)).
    { eapply GzEntryKitA.gz_entryA with (D := DSTK) (K := 80); try eassumption; flia. }
    destruct EN as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & _)].
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & LL1 & LL2 & LL3 & LL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
    pose proof BLK as (AL & SZ0 & RV).
    unfold gz_ranges, gz_u32, gz_s32, gz_s64 in Hrg.
    destruct Hrg as (Rhv & Rps & Rmd & Rfd & Rsz & Rwt & Rdr & Rjk & Rhw & Rag & Rst & Ref & Rpa & Rlv & Rsg & Rrs & Rfn
                     & Rsk & Rer & Rai & Rao & _ & _).
    unfold GzBoundS.gz_bndU, GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_BND in HBND.
    destruct HBND as ((Hsk0 & Hph) & Hsum3).
    assert (A0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (A1 : a1 = Z_to_bv 64 offset) by (apply sk64p_word_of_signed64; exact Ha1).
    assert (Ho : - 2 ^ 63 <= offset < 2 ^ 63) by (rewrite <- Ha1; apply sk64p_signed_range).
    assert (HWR : - 2 ^ 31 <= whence < 2 ^ 31) by (unfold gz_s32 in HW32; flia).
    assert (A2 : a2 = Z_to_bv 64 whence) by (apply sk64p_word_of_signed; [exact Ha2 | exact HWR]).
    assert (HM : gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) by (left; exact HMR).
    assert (HE' : gz_err g = 0 \/ gz_err g = -5) by (unfold Z_OK, GzSeekM.Z_BUF_ERROR in HE; exact HE).
    assert (HW' : whence = 0 \/ whence = 1) by (unfold SysState.SEEK_SET, SysState.SEEK_CUR in HW; exact HW).
    assert (SPHI : bv_unsigned sp <= 2 ^ 47) by (clear - P5 X5; lia).
    assert (P2x : p + 248 <= 2 ^ 64) by (clear - HPB AHI; lia).
    assert (RAV : 0 <= AddrAS.f_gzseek64 + 676 < 2 ^ 47) by (vm_compute; split; [discriminate | reflexivity]).
    assert (GR0 : 0 < GzRewindPfA.GZREWIND_STACK_SA) by (vm_compute; reflexivity).
    assert (GR8 : GzRewindPfA.GZREWIND_STACK_SA mod 8 = 0) by (vm_compute; reflexivity).
    assert (GRD : 80 + GzRewindPfA.GZREWIND_STACK_SA <= DSTK) by (clear; unfold GZSEEK64_STACK_SA; flia).
    assert (IMG1 : AddrAS.img_lo <= AddrAS.img_hi) by (vm_compute; discriminate).
    assert (IMG2 : AddrAS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate).
     
    destruct Hs as (k0 & Hk0 & Hka & Hks).
    assert (INk : In k0 (LB ++ LBL)).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k1 & Hk1 & Hin1).
      rewrite Hk0 in Hk1. injection Hk1 as <-. apply in_or_app; right; exact Hin1. }
    assert (INB0 : In (GzCallA.to_ablockS k0) (GzCallA.gz_blocksA LB LBL FK))
      by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; exact INk).
     
    assert (OFFX : forall a, 0 <= a < 2 ^ 47 ->
              ~ GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g (shadow_of a)).
    { intros a Ha HX. unfold GzStateBlkA.gzfpA in HX. destruct HX as [HX | (b & kb & Hb & _ & Hkb & HX)].
      - apply (A_OFFSH L RNG _ _ m k0 a P1 INB0 Ha). rewrite Hka. clear - HX Hks. lia.
      - assert (INb : In (GzCallA.to_ablockS kb) (GzCallA.gz_blocksA LB LBL FK))
          by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
              exact (GzStateA.gz_in_heapA_blk _ g LBL b kb HIH Hb Hkb)).
        exact (A_OFFSH L RNG _ _ m kb a P1 INb Ha HX). }
     
    apply GzFreeRouteKitA.implMDA_prefixA.
    eapply (WK_checks_ok RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
              s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              A0 Hp ltac:(clear - HPB; pose proof (@ATOP_hi rc); lia) HM HE' Hc MI ST LO80 LOA FSTK FIMG SB BLK FPA SEP).
    intros s1' a4' a5' a6' s3' s5' s7' m1 Es1 Ea5 Es3 Es5 Es7 MU1 WM1 MI1 ST1 FR1 Hc1 SZ1.
    pose proof (gzsk_plan_split g offset whence HM HE HW) as PS. rewrite HPL in PS.
    eapply (WK_plan RNG _ ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1' (Z_to_bv 64 p)
              a1 a2 (Z_to_bv 64 (-1)) a5' a4' a6' a7 (Z_to_bv 64 (p + 24)) s3' s4 s5 s5' s7' s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 p offset
              whence g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              eq_refl eq_refl A1 A2 eq_refl Es3 Es7 Hp ltac:(clear - HPB; pose proof (@ATOP_hi rc); lia) HW' Ho Rpa
              ltac:(clear - Hsk0 Hph Hsum3 Rps Rsk Rpa Rhv; lia) ltac:(clear - Hsk0 Hph Hsum3 Rps Rsk Rpa Rhv; lia) ltac:(clear - Hsk0 Hph Hsum3 Rps Rsk Rpa Rhv; lia)
              Hc1 MI1 AL SZ1 RV FPA).
    - intros HRF. exfalso. rewrite HRF in PS. discriminate.
    - intros HGO a1'' a4'' a6''.
      assert (P0S : -2^63 < GzSk64WalkLibA.sk64_pos0 g whence).
      { clear - Hph Hsk0 Hsum3 Rps Rsk Rhv. unfold GzSk64WalkLibA.sk64_pos0. destruct (whence =? 0); [lia|].
        rewrite (GzSeekM.s64_id (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)))
          by (destruct (gz_past g =? 0); flia).
        destruct (gz_past g =? 0); flia. }
      destruct (gzsk_ovf_pass (GzSk64WalkLibA.sk64_pos0 g whence) offset (gz_pos g) Ho ltac:(clear - P0S; pose proof (gzsk_pos0_range g whence); lia) HGO) as (PR & P3x).
      rewrite HGO in PS. cbv zeta in PS.
      destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)) eqn:RC; [discriminate|].
      assert (HHC : gz_how g <> COPY).
      { rewrite HMR, Z.eqb_refl in RC. cbn [andb] in RC. apply Z.eqb_neq in RC. exact RC. }
      destruct (SysState.s64 (GzSk64WalkLibA.sk64_pos0 g whence + offset) <? gz_pos g) eqn:LT; [|discriminate].
      rewrite HMR, Z.eqb_refl in PS. cbv beta iota in PS.
      injection PS as EP. apply Z.ltb_lt in LT.
      rewrite <- EP in PR, P3x, LT |- *.
      eapply (WK_dispatch RNG _ ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2
                (Z_to_bv 64 (p + 16)) s1' (Z_to_bv 64 p) a1 a1'' (Z_to_bv 64 (-1)) a5' (Z_to_bv 64 (gz_pos g)) a4''
                a6'' (Z_to_bv 64 (p + 24)) s3' (Z_to_bv 64 pos) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) s5' s7' s8 s9 s10 s11 t3 t4 t5 t6 F fc
                m1 p pos g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                eq_refl eq_refl eq_refl eq_refl eq_refl Ea5 Es3 eq_refl eq_refl Es7 Hp ltac:(clear - HPB; pose proof (@ATOP_hi rc); lia) HM
                PR ltac:(clear - Rps; lia) Rhw Hc1 MI1 AL SZ1 RV FPA).
      + intros HWm. exfalso. rewrite HMR in HWm. unfold GZ_READ, GZ_WRITE in HWm. flia.
      + intros _ HGE. exfalso. flia.
      + intros _ _ HLT a1''' a3'''.
        apply ExecF.evtF_done.
         
        assert (CHG : GzCallA.gz_stk_chgA psegsAS lo (bv_unsigned sp) m m1)
          by (apply (GzEntryKitA.gz_chg_of_munchA m m1 lo (bv_unsigned sp) 80); [flia | flia | exact MU1 | exact WM1]).
        assert (CHGq : GzCallA.gz_stk_chgA psegsAS (bv_unsigned sp + -80) (bv_unsigned sp) m m1)
          by (apply (GzEntryKitA.gz_chg_of_munchA m m1 (bv_unsigned sp + -80) (bv_unsigned sp) 80);
              [flia | flia | exact MU1 | exact WM1]).
        assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp + -80)
          by (apply unsigned_lit; flia).
        assert (PRE1 : call_preA GzRewindPfA.GZREWIND_STACK_SA TICKS L RNG m1 st d LB LBL FK
                         (Z_to_bv 64 (AddrAS.f_gzseek64 + 676)) (Z_to_bv 64 (bv_unsigned sp + -80)) tp fc lo B).
        { eapply (GzDpostSeqA.gz_call_pre_pushA psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
                    errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1_64 P_SYS
                    P_ERRNO DSTK TICKS GzRewindPfA.GZREWIND_STACK_SA TICKS L RNG m m1 st d LB LBL FK ra _ sp
                    tp fc (bv_unsigned sp + -80) lo B Hpre).
          - exact GR0.
          - flia.
          - flia.
          - flia.
          - replace (bv_unsigned sp - (bv_unsigned sp + -80)) with 80 by flia. reflexivity.
          - flia.
          - vm_compute. reflexivity.
          - exact CHGq.
          - exact MI1.
          - exact ST1. }
        assert (REP1 : sk64p_repA m1 (bmapA (DState.d_blocks d) LBL) p g).
        { destruct CHG as (WM0 & EQ).
          exact (GzStateA.gzrepA_stk_chg gz_defrep gz_infrep m m1 _ p g (LB ++ LBL) lo (bv_unsigned sp) FDH64 FIH64
                   Hrep (GzEntryKitA.gz_in_heap_appA _ g LB LBL HIH) HB LOA WM0 EQ). }
        assert (PIN1 : GzCallA.gz_locale_pinA psegsAS LOCPS m1 tp)
          by (rewrite X1 in PIN |- *; exact (P_FRAME m m1 lo (bv_unsigned sp) PIN LOA CHG)).
        assert (PRE1' : seek_preA GzRewindPfA.GZREWIND_STACK_SA TICKS (Z_to_bv 64 p)
                          (Z_to_bv 64 (AddrAS.f_gzseek64 + 676)) L RNG m1 st d LB LBL FK p g
                          (Z_to_bv 64 (bv_unsigned sp + -80)) tp fc lo B).
        { unfold GzSeekSA.gz_seek_preA.
          split; [apply unsigned_lit; flia|]. split; [exact Hp|]. split; [exact REP1|]. split; [exact HIH|].
          split; [exact Hrd|].
          split; [intros HW0; exfalso; rewrite HMR in HW0; unfold GZ_READ, GZ_WRITE in HW0; flia|].
          exact PRE1. }
        assert (EV684 : ret_pc (Z_to_bv 64 (AddrAS.f_gzseek64 + 676)) = Z_to_bv 64 (AddrAS.f_gzseek64 + 676))
          by exact (ret_pc_even (AddrAS.f_gzseek64 + 676) ltac:(clear - RAV; lia) ltac:(vm_compute; reflexivity)).
         
        assert (SH1 : GzDpostSeqA.shok psegsAS m1 (bv_unsigned sp - DSTK)
                        (DSTK - 80 - GzRewindPfA.GZREWIND_STACK_SA)
                      \/ DSTK - 80 = GzRewindPfA.GZREWIND_STACK_SA).
        { destruct (Z.eq_dec (DSTK - 80) GzRewindPfA.GZREWIND_STACK_SA) as [EQ|NE]; [right; exact EQ | left].
          assert (SH0 : GzDpostSeqA.shok psegsAS m (bv_unsigned sp - DSTK) DSTK) by exact (conj P13 P14).
          pose proof GzDpostSeqA.atop_hmA as HMA.
          unfold GzCallA.GZA_PAGE in P9.
          apply (GzDpostSeqA.shok_chgA psegsAS (bv_unsigned sp + -80) (bv_unsigned sp) m m1 (bv_unsigned sp - DSTK)
                   (DSTK - 80 - GzRewindPfA.GZREWIND_STACK_SA) CHGq).
          - unfold HIGHMEM_LO in *. flia.
          - flia.
          - unfold HIGHMEM_LO in *. flia.
          - flia.
          - flia.
          - apply (GzDpostSeqA.shok_sub psegsAS m (bv_unsigned sp - DSTK) DSTK); [exact SH0 | flia | flia | flia | flia]. }
         
        unfold GzSeekM.gzseek64_m. rewrite HPL.
        destruct (sk64p_rewind_run ZHooksD.G0 g d) as (rr & g1 & sr & er & lr & RUN & [(-> & ->) | (-> & ->)]).
        *  
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG _ _ ZHooksD.G0
                    (fun hk => GzSeekM.gzrewind_m hk g) (sk64p_back_rest pos) d (-1, g) (DState.d_alloc_n d) sr er lr
                    (-1, g) (DState.d_alloc_n d) sr er [] st _ _ _ RUN).
          -- intros l. exact (sk64p_back_rest_run ZHooksD.G0 pos (-1) g (DState.d_alloc_n d) (DState.d_sched32 d)
                                 (DState.d_cfg d) sr er l).
          -- pose proof gzsk_rewind_specA as RW.
             unfold GzSeekSAK.gzrewind_spec_sAK_stmt, GzSeekSA.gzrewind_zA in RW.
             eapply RW; [exact PIN1 | exact PRE1'].
          -- intros d1 st1 RNG1 ms2 POSTR.
             unfold GzSeekSAK.gz_seek_postAK in POSTR. cbv beta iota in POSTR.
             destruct POSTR as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & LBL2
                                & EMS & CP2 & REP2 & HIH2 & HRD2 & HWR2 & LK2 & MK2).
             subst ms2.
             apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ ZHooksD.G0 _ (-1, g) d1 st1);
               [reflexivity|].
             rewrite EV684.
             pose proof CP2 as ((FPK2 & MI2 & ST2 & _) & _).
             rewrite USP in ST2.
             assert (FSTK1 : rng RNG1 lo (bv_unsigned sp - lo))
               by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk L RNG RNG1 _ _ FPK2 FSTK); apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart_atop; exact LOA).
             assert (FIMG1 : rng RNG1 AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo))
               by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk L RNG RNG1 _ _ FPK2 FIMG); apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart_img; flia).
              
             assert (FR2 : rw_cells psegsAS m2 (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)))
                             [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
             { eapply GzDirectPfSAK.gzd_frame_backA.
               all: try eassumption.
               all: try (is_zarith; rewrite USP; cbn [cells_size csize];
                         first [ (clear - LO80 LOA LD SPHI ALO AHI DG GR0 GRD; lia) | (clear_disj; lia) ]).
               all: try (rewrite USP; exact FR1).
               intros a Ha HX. rewrite USP in Ha. cbn [cells_size csize] in Ha.
               pose proof (GzDirectPfSAK.gzd_gzfp_belowA _ (LB ++ LBL) p g a
                             (GzEntryKitA.gz_in_heap_appA _ g LB LBL HIH) HB HP0 HPB HX) as BL.
               flia. }
             rewrite USP in FR2.
             eapply (WK_back_ret RNG1 _ (Z_to_bv 64 (AddrAS.f_gzseek64 + 676))
                       (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp u0 u1 u2 (Z_to_bv 64 (p + 16)) (Z_to_bv 64 p) v1 v2 v3 v4 v5 v6 v7
                       (Z_to_bv 64 (p + 24)) s3' (Z_to_bv 64 pos) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) s5' s7' s8 s9 s10 s11
                       u3 u4 u5 u6 F2 fc2 m2 (-1)); [flia | | intros HN; exfalso; exact (HN eq_refl)].
             intros _.
             eapply (WK_epi_ref RNG1 _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
               [exact MI2 | exact ST2 | exact FR2 | flia | exact LOA | flia | exact FSTK1 | exact FIMG1 |].
             intros ST'. apply ExecF.evtF_done.
             unfold GzSeekSAK.gz_seek_postAK. cbv beta iota.
             exists u0, u1, u2, (Z_to_bv 64 (-1)), v2, (Z_to_bv 64 (-1)), v4, v5, v6, v7, u3, u4, u5, u6, F2, fc2, m2, LBL2.
             split; [reflexivity|].
             split.
             {  
               assert (CPD : call_postA (DSTK - 80) (Z_to_bv 64 (bv_unsigned sp + -80)) tp L RNG LB LBL FK
                               (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) lo m1 st1 d1 m2 LBL2 fc2 B RNG1).
               { apply (GzDpostSeqA.gz_call_post_depthA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                          errno_addrA sys_fpA RATPA rt_cellsS glob_shzS aclientS C_APRES C_STKSH X_STKSH
                          (DSTK - 80) GzRewindPfA.GZREWIND_STACK_SA (Z_to_bv 64 (bv_unsigned sp + -80)) tp L RNG RNG1
                          LB LBL LBL2 FK (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) lo B m1 m2 st1 d1 fc2).
                 - exact GR0.
                 - flia.
                 - rewrite USP. Z.div_mod_to_equations. flia.
                 - rewrite USP. unfold GzCallA.GZA_PAGE in P9.
                   first [ (clear - P9 LD LOA LO80 SPHI ALO AHI DG GRD; lia) | flia ].
                 - rewrite USP. flia.
                 - exact X1.
                 - intros LT2. rewrite USP.
                   replace (bv_unsigned sp + -80 - (DSTK - 80)) with (bv_unsigned sp - DSTK) by flia.
                   destruct SH1 as [SH1 | EQ]; [exact SH1 | flia].
                 - exact CP2.
                 - intros a Ha. rewrite USP in Ha. apply OFFX. first [ (clear - Ha LOA LO80 LD SPHI ALO DG GR0 GRD; lia) | flia ]. }
               apply (GzDpostSeqA.gz_call_post_seq_wfA psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS apresS sched_rep
                        sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS
                        atraces_okS aresv_okS aclientS W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH L1_64 W_SYS
                        W_ERRNO A_TRANS A_SHIFT C_APRES C_STKSH X_STKSH DSTK (DSTK - 80) TICKS L RNG m st d LB LBL FK ra
                        sp (Z_to_bv 64 (bv_unsigned sp + -80)) tp fc fc2 lo B m1 m2 m2
                        (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g)
                        (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) st1 d1 LBL2 RNG1
                        [(bv_unsigned sp - 80, bv_unsigned sp)] [] Hpre).
               - rewrite USP. flia.
               - rewrite USP. flia.
               - flia.
               - rewrite USP. Z.div_mod_to_equations. flia.
               - exact MU1.
               - exact WM1.
               - constructor; [left; cbn [fst snd]; rewrite USP; flia | constructor].
               - exact CPD.
               - exact (munch_refl [] m2).
               - exact (wmono_refl psegsAS m2).
               - constructor.
               - exact MI2.
               - destruct (stk_split psegsAS m2 lo (bv_unsigned sp + -80) (bv_unsigned sp) ST' ltac:(flia)) as [_ S2].
                 rewrite USP. exact S2.
               - intros a XA. left. exact XA.
               - intros a Ha. rewrite USP in Ha. apply OFFX. first [ (clear - Ha LOA LO80 LD SPHI ALO DG GR0 GRD; lia) | flia ]. }
             split; [exact REP2|]. split; [exact HIH2|]. split; [exact HRD2|]. split; [exact HWR2|]. split; [exact LK2 | exact MK2].
        *  
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG _ _ ZHooksD.G0
                    (fun hk => GzSeekM.gzrewind_m hk g) (sk64p_back_rest pos) d (0, gz_reset_m g) (DState.d_alloc_n d)
                    sr er lr (GzSeekM.gz_seek_tail (gz_reset_m g) pos) (DState.d_alloc_n d) sr er [] st _ _ _ RUN).
          -- intros l. exact (sk64p_back_rest_run ZHooksD.G0 pos 0 (gz_reset_m g) (DState.d_alloc_n d)
                                 (DState.d_sched32 d) (DState.d_cfg d) sr er l).
          -- pose proof gzsk_rewind_specA as RW.
             unfold GzSeekSAK.gzrewind_spec_sAK_stmt, GzSeekSA.gzrewind_zA in RW.
             eapply RW; [exact PIN1 | exact PRE1'].
          -- intros d1 st1 RNG1 ms2 POSTR.
             unfold GzSeekSAK.gz_seek_postAK in POSTR. cbv beta iota in POSTR.
             destruct POSTR as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & LBL2
                                & EMS & CP2 & REP2 & HIH2 & HRD2 & HWR2 & LK2 & MK2).
             subst ms2.
             apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ ZHooksD.G0 _
                      (GzSeekM.gz_seek_tail (gz_reset_m g) pos) d1 st1); [reflexivity|].
             rewrite EV684.
             pose proof CP2 as ((FPK2 & MI2 & ST2 & RX2 & AH2 & _) & _).
             rewrite USP in ST2.
             assert (FSTK1 : rng RNG1 lo (bv_unsigned sp - lo))
               by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk L RNG RNG1 _ _ FPK2 FSTK); apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart_atop; exact LOA).
             assert (FIMG1 : rng RNG1 AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo))
               by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk L RNG RNG1 _ _ FPK2 FIMG); apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart_img; flia).
             assert (FR2 : rw_cells psegsAS m2 (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)))
                             [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
             { eapply GzDirectPfSAK.gzd_frame_backA.
               all: try eassumption.
               all: try (is_zarith; rewrite USP; cbn [cells_size csize];
                         first [ (clear - LO80 LOA LD SPHI ALO AHI DG GR0 GRD; lia) | (clear_disj; lia) ]).
               all: try (rewrite USP; exact FR1).
               intros a Ha HX. rewrite USP in Ha. cbn [cells_size csize] in Ha.
               pose proof (GzDirectPfSAK.gzd_gzfp_belowA _ (LB ++ LBL) p g a
                             (GzEntryKitA.gz_in_heap_appA _ g LB LBL HIH) HB HP0 HPB HX) as BL.
               flia. }
             rewrite USP in FR2.
              
             assert (MR1 : gz_mode (gz_reset_m g) = GZ_READ) by exact HMR.
             pose proof (HRD2 MR1) as RH1.
             pose proof REP2 as REP2'.
             destruct REP2' as (pa2 & ma2 & ia2 & oa2 & nx2 & st2 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2
                                & q1 & q2 & q3 & q4 & Hs2 & Hc2 & M1 & M2 & M3 & M4 & Hrg2 & Hrest2 & Hbf2 & Hmd2 & Hap2
                                & BLK2).
             pose proof BLK2 as (AL2 & SZb2 & RV2).
             assert (SZ2 : u8ro psegsAS m2 (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31)).
             { pose proof SZb2 as SZc. unfold shz0 in SZc.
               rewrite (nshz_248 p ltac:(flia) AL2) in SZc. unfold shadow_of in SZc. exact SZc. }
             destruct Hs2 as (k2 & Hk2 & Hka2 & Hks2).
             assert (INB2 : In (GzCallA.to_ablockS k2) (GzCallA.gz_blocksA LB LBL2 FK))
               by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
                   exact (LibBlkMapA.bmapA_In _ _ _ _ Hk2)).
             assert (FPA2 : gz_fpA RNG1 p).
             { destruct (L4 _ _ _ _ _ k2 AH2 INB2) as (R1 & R2). rewrite Hka2 in R1, R2.
               assert (NL : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p (LibBlkMapA.ab3_size k2))).
               { first [ (clear - Hks2; unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)
                       | (unfold nshz; rewrite !Z.shiftr_div_pow2 by flia; change (2 ^ 3) with 8; Z.div_mod_to_equations; flia) ]. }
               split.
               - exact (ExecF.rng_sub RNG1 p (LibBlkMapA.ab3_size k2) p 248 R1 (Z.le_refl p) ltac:(flia)).
               - exact (ExecF.rng_sub RNG1 (shadow_of p) (Z.of_nat (nshz p (LibBlkMapA.ab3_size k2))) (shadow_of p)
                          (Z.of_nat (nshz p 248)) R2 (Z.le_refl _) ltac:(flia)). }
             assert (HB2 : forall k, In k (LB ++ LBL2) ->
                       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                       /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
             { intros k Hin. apply (L3 _ _ _ _ _ (GzCallA.to_ablockS k) AH2).
               unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. exact Hin. }
             assert (NL1 : GzStateP.gz_next_live (gz_reset_m g) = false).
             { unfold GzStateP.gz_next_live, GzStateP.gz_rd. change (gz_mode (gz_reset_m g)) with (gz_mode g).
               rewrite HMR, Z.eqb_refl. reflexivity. }
             assert (Hc2' : rw_cells psegsAS m2 p (GzStateP.gz_cells (gz_reset_m g) pa2 ma2 ia2 oa2 (nx2 mod 2^64) st2 jk2
                                                     hw2 ef2 rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4))
               by (rewrite sk64p_cells_nx_mod; exact Hc2).
             eapply (WK_back_ret RNG1 _ (Z_to_bv 64 (AddrAS.f_gzseek64 + 676))
                       (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp u0 u1 u2 (Z_to_bv 64 (p + 16)) (Z_to_bv 64 p) v1 v2 v3 v4 v5 v6 v7
                       (Z_to_bv 64 (p + 24)) s3' (Z_to_bv 64 pos) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) s5' s7' s8 s9 s10 s11
                       u3 u4 u5 u6 F2 fc2 m2 0); [flia | intros HN; exfalso; flia |].
             intros _.
             eapply (WK_tail_read RNG1 _ (Z_to_bv 64 (AddrAS.f_gzseek64 + 676)) sp gp tp u0 u1 u2
                       (Z_to_bv 64 (p + 16)) (Z_to_bv 64 p) (Z_to_bv 64 p) (Z_to_bv 64 0) v2 (Z_to_bv 64 (-1)) v4 v5 v6 v7
                       (Z_to_bv 64 (p + 24)) s3' (Z_to_bv 64 pos) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) s5' s7' s8 s9 s10 s11
                       u3 u4 u5 u6 s0 s1 s2 s3 s4 s5 s6 s7 ra F2 fc2 m2 lo p pos (gz_reset_m g) pa2 ma2 ia2 oa2
                       (nx2 mod 2^64) st2 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4
                       eq_refl eq_refl eq_refl Es3 eq_refl eq_refl Es7 Hp P2x MR1
                       ltac:(unfold GzSeekM.GZ_OFF_MAX; flia)
                       ltac:(change (gz_pos (gz_reset_m g)) with 0; flia)
                       ltac:(change (gz_pos (gz_reset_m g)) with 0; unfold GzSeekM.GZ_OFF_MAX; flia)
                       ltac:(change (gz_have (gz_reset_m g)) with 0; flia)
                       ltac:(intros H0; exfalso; change (gz_have (gz_reset_m g)) with 0 in H0; flia)
                       ltac:(rewrite NL1; apply Z.mod_pos_bound; flia)
                       ltac:(change (gz_pos (gz_reset_m g) + gz_have (gz_reset_m g)) with (0 + 0); flia)
                       Hc2' MI2 AL2 SZ2 RV2 FPA2 FR2 ST2 LO80 LOA SPHI FSTK1 FIMG1 SEP).
             intros m3 t0' a1x a2x a3x a4x a5x a6x a7x nx3 MU3 WM3 MI3 ST3 Hc3 SZ3. apply ExecF.evtF_done.
              
             destruct (sk64p_tail_read_parts (gz_reset_m g) pos MR1
                         ltac:(change (gz_pos (gz_reset_m g)) with 0; flia)
                         ltac:(change (gz_have (gz_reset_m g)) with 0; flia)) as (n & N0 & N1 & N2 & N3 & ET).
             pose proof (GzSeekM.gz_rhinv_seek_tail (gz_reset_m g) pos RH1
                           ltac:(change (gz_pos (gz_reset_m g)) with 0; flia)
                           ltac:(change (gz_pos (gz_reset_m g)) with 0; unfold GzSeekM.GZ_OFF_MAX; flia)) as RH'.
             rewrite ET in Hc3, RH' |- *. cbn [snd] in Hc3, RH'.
             assert (KP : GzStateRebuildA.gz_stw_keepA (bmapA (DState.d_blocks d1) LBL2) p (gz_reset_m g) m2 m3).
             { eapply (GzFreeRouteKitA.gz_stw_keep_munchA m2 m3 _ p (gz_reset_m g) (LB ++ LBL2) lo (bv_unsigned sp)
                         [(p, p + 120)]);
                 [ exact MU3
                 | constructor; [right; cbn [fst snd]; intros a Ha; unfold GzStateP.gz_state_w; clear - Ha; lia
                                | constructor]
                 | exact (GzEntryKitA.gz_in_heap_appA _ (gz_reset_m g) LB LBL2 HIH2)
                 | exact HB2 | exact Hap2 | exact RV2 | exact HP0 | exact HPB | exact LOA ]. }
             unfold GzSeekSAK.gz_seek_postAK. cbv beta iota.
             exists t0', u1, u2, a1x, a2x, a3x, a4x, a5x, a6x, a7x, u3, u4, u5, u6, F2, fc2, m3, LBL2.
             split; [reflexivity|].
             split.
             { assert (CPD : call_postA (DSTK - 80) (Z_to_bv 64 (bv_unsigned sp + -80)) tp L RNG LB LBL FK
                               (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) lo m1 st1 d1 m2 LBL2 fc2 B RNG1).
               { apply (GzDpostSeqA.gz_call_post_depthA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                          errno_addrA sys_fpA RATPA rt_cellsS glob_shzS aclientS C_APRES C_STKSH X_STKSH
                          (DSTK - 80) GzRewindPfA.GZREWIND_STACK_SA (Z_to_bv 64 (bv_unsigned sp + -80)) tp L RNG RNG1
                          LB LBL LBL2 FK (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) lo B m1 m2 st1 d1 fc2).
                 - exact GR0.
                 - flia.
                 - rewrite USP. Z.div_mod_to_equations. flia.
                 - rewrite USP. unfold GzCallA.GZA_PAGE in P9.
                   first [ (clear - P9 LD LOA LO80 SPHI ALO AHI DG GRD; lia) | flia ].
                 - rewrite USP. flia.
                 - exact X1.
                 - intros LT2. rewrite USP.
                   replace (bv_unsigned sp + -80 - (DSTK - 80)) with (bv_unsigned sp - DSTK) by flia.
                   destruct SH1 as [SH1 | EQ]; [exact SH1 | flia].
                 - exact CP2.
                 - intros a Ha. rewrite USP in Ha. apply OFFX. first [ (clear - Ha LOA LO80 LD SPHI ALO DG GR0 GRD; lia) | flia ]. }
               apply (GzDpostSeqA.gz_call_post_seq_wfA psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS apresS sched_rep
                        sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS
                        atraces_okS aresv_okS aclientS W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH L1_64 W_SYS
                        W_ERRNO A_TRANS A_SHIFT C_APRES C_STKSH X_STKSH DSTK (DSTK - 80) TICKS L RNG m st d LB LBL FK ra
                        sp (Z_to_bv 64 (bv_unsigned sp + -80)) tp fc fc2 lo B m1 m2 m3
                        (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g)
                        (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) st1 d1 LBL2 RNG1
                        [(bv_unsigned sp - 80, bv_unsigned sp)] [(p, p + 120)] Hpre).
               - rewrite USP. flia.
               - rewrite USP. flia.
               - flia.
               - rewrite USP. Z.div_mod_to_equations. flia.
               - exact MU1.
               - exact WM1.
               - constructor; [left; cbn [fst snd]; rewrite USP; flia | constructor].
               - exact CPD.
               - exact MU3.
               - exact WM3.
               - constructor; [| constructor].
                 right. cbn [fst snd]. split.
                 + exists k2. split; [exact INB2 | rewrite Hka2; flia].
                 + intros a Ha. unfold GzStateBlkA.gzfpA. left. flia.
               - exact MI3.
               - destruct (stk_split psegsAS m3 lo (bv_unsigned sp + -80) (bv_unsigned sp) ST3 ltac:(flia)) as [_ S2].
                 rewrite USP. exact S2.
               - intros a XA. left. exact XA.
               - intros a Ha. rewrite USP in Ha. apply OFFX. first [ (clear - Ha LOA LO80 LD SPHI ALO DG GR0 GRD; lia) | flia ]. }
             split.
             { apply (GzStateRebuildA.gzrepA_rebuild gz_defrep gz_infrep m2 m3 _ p (gz_reset_m g)
                        (GzSeekM.gz_seek_skip (gz_reset_m g) (gz_have (gz_reset_m g) - n) (gz_next (gz_reset_m g) + n)
                           (SysState.s64 (gz_pos (gz_reset_m g) + n))
                           (SysState.s64 (pos - gz_pos (gz_reset_m g) - n)))
                        pa2 ma2 ia2 oa2 nx3 st2 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4 FDH64 FIH64 REP2).
               - unfold GzStateRebuildP.gz_same_blocks. repeat split; left; reflexivity.
               - apply (GzStateRewinA.gzrestA_rewin_out gz_defrep gz_infrep m2 _ p (gz_reset_m g) _ pa2 ma2 ia2 oa2
                          Hrest2); try reflexivity.
                 apply sk64p_out_win_skip; [exact MR1 | flia].
               - apply sk64p_ranges_skip; [exact Hrg2 | change (gz_pos (gz_reset_m g)) with 0; flia
                                          | unfold GzSeekM.GZ_OFF_MAX; flia
                                          | change (gz_pos (gz_reset_m g)) with 0; unfold GzSeekM.GZ_OFF_MAX; flia
                                          | flia | flia | exact N3].
               - exact Hbf2.
               - left. exact MR1.
               - exact M1. - exact M2. - exact M3. - exact M4.
               - exact WM3.
               - exact KP.
               - exact Hc3. }
             split; [exact HIH2|].
             split; [intros _; exact RH'|]. split.
             {
             intros HWm. exfalso. change (gz_mode g = GZ_WRITE) in HWm. rewrite HMR in HWm.
             unfold GZ_READ, GZ_WRITE in HWm. flia.
             }
             split; [exact LK2 | exact MK2].
      + intros _ HC. exfalso. exact (HHC HC).
  Qed.

   
  

   
  Definition gzsk_copy_ok_route : Prop :=
    forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (offset whence disp pos lo B r : Z) (s' : SysState.sysS),
    bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
    gz_mode g = GZ_READ -> gz_how g = COPY -> (gz_err g = Z_OK \/ gz_err g = GzSeekM.Z_BUF_ERROR) ->
    (whence = SysState.SEEK_SET \/ whence = SysState.SEEK_CUR) ->
    GzBoundS.gz_bndU g ->
    GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkCopy disp pos ->
    SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
      SysState.SEEK_CUR = (r, DslZlibS.zt_errno (DState.d_t d), s') -> r <> -1 ->
    GzCallA.gz_locale_pinA psegsAS LOCPS m tp ->
    seek_preA DSTK TICKS a0 ra L RNG m st d LB LBL FK p g sp tp fc lo B ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
         (fun hk => GzSeekM.gzseek64_m hk g offset whence) d) st
      (seek_postA DSTK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gzseek64) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsAS)).

  Lemma gzseek64_cases_sA : gzsk_copy_ok_route ->
    @GzSeekSAK.gzseek64_spec_sAK_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA LOCPS rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep
      GZSEEK64_STACK_SA.
  Proof.
    intros COK. unfold GzSeekSAK.gzseek64_spec_sAK_stmt, GzSeekSA.gzseek64_zA.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g offset whence lo B Ha1 Ha2 HW32 PIN PRE HBND.
    destruct (Z.eq_dec (gz_mode g) GZ_READ) as [MR|MR];
      [|destruct (Z.eq_dec (gz_mode g) GZ_WRITE) as [MW|MW]].
    3: { exact (gzseek64_refuse_checks_routeA L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                  s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g offset whence lo B Ha2 HW32
                  ltac:(intros (HM & _ & _); destruct HM as [HM|HM]; contradiction) PRE). }
    all: assert (HM : gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) by (first [left; exact MR | right; exact MW]).
    all: destruct (Z.eq_dec (gz_err g) Z_OK) as [E1|E1];
           [|destruct (Z.eq_dec (gz_err g) GzSeekM.Z_BUF_ERROR) as [E2|E2]].
    all: try (exact (gzseek64_refuse_checks_routeA L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                       s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g offset whence lo B Ha2 HW32
                       ltac:(intros (_ & HE & _); destruct HE as [HE|HE]; contradiction) PRE)).
    all: assert (HE : gz_err g = Z_OK \/ gz_err g = GzSeekM.Z_BUF_ERROR) by (first [left; assumption | right; assumption]).
    all: destruct (Z.eq_dec whence SysState.SEEK_SET) as [W1|W1];
           [|destruct (Z.eq_dec whence SysState.SEEK_CUR) as [W2|W2]].
    all: try (exact (gzseek64_refuse_checks_routeA L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                       s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g offset whence lo B Ha2 HW32
                       ltac:(intros (_ & _ & HW); destruct HW as [HW|HW]; contradiction) PRE)).
    all: assert (HW : whence = SysState.SEEK_SET \/ whence = SysState.SEEK_CUR)
           by (first [left; assumption | right; assumption]).
    all: destruct (GzSeekM.gzseek64_plan g offset whence) as [| disp pos | pos | pos] eqn:HPL.
     
    all: try (exact (gzseek64_refuse_late_routeA L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                       s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g offset whence lo B Ha1 Ha2 HW32 HM HE HW
                       HBND HPL PRE)).
     
    all: try (destruct (gzsk_plan_copy_facts g offset whence disp pos HM HE HW HPL) as (HMR & HHC);
              destruct (SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g)
                          disp SysState.SEEK_CUR) as [[r e'] s'] eqn:HLS;
              destruct (Z.eq_dec r (-1)) as [Er|Er];
              [ subst r;
                exact (gzseek64_copy_fail_routeA L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                         s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g offset whence disp pos lo B e' s'
                         Ha1 Ha2 HW32 HMR HHC HE HW HBND HPL HLS PRE)
              | destruct (sk64p_lseek_ok_any_e _ _ (DslZlibS.zt_errno (DState.d_t d)) _ _ _ _ _ _ HLS Er) as (HLS' & _);
                exact (COK L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                         t3 t4 t5 t6 F fc m st d LB LBL FK p g offset whence disp pos lo B r s'
                         Ha1 Ha2 HW32 HMR HHC HE HW HBND HPL HLS' Er PIN PRE) ]).
     
    all: try (exact (gzseek64_back_routeA L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                       s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g offset whence pos lo B Ha1 Ha2 HW32
                       (gzsk_plan_back_facts g offset whence pos HM HE HW HPL) HE HW HBND HPL PIN PRE)).
     
    all: destruct HM as [HMR | HMW].
    all: first
      [ exact (gzseek64_tail_read_routeA L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g offset whence pos lo B Ha1 Ha2 HW32 HMR HE HW HBND
                 HPL PRE)
      | exact (gzseek64_tail_write_routeA L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g offset whence pos lo B Ha1 Ha2 HW32 HMW HE HW HBND
                 HPL PRE) ].
  Qed.
   
  

   

   
  Lemma sk64p_kept_w3 : forall (m m3 : mem) (lo : Z) (sp tp : word) (p a : Z),
    munch [(bv_unsigned sp - 96, bv_unsigned sp);
           (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent, TrampSysStmt.SYS_END AddrAS.d_fabsent);
           (errno_addr tp, errno_addr tp + 4); (p, p + 120)] m m3 ->
    tp = Z_to_bv 64 RATPA -> ATOP <= lo -> lo <= bv_unsigned sp - 96 -> 0 <= a <= ATOP -> amem_rng p 248 ->
    (a < ATOP -> ~ (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAS.d_fabsent) ->
     ~ (errno_addr tp <= a < errno_addr tp + 4) -> ~ (p <= a < p + 120) -> m3 (wa a) = m (wa a))
    /\ m3 (wa (shadow_of a)) = m (wa (shadow_of a)).
  Proof.
    intros m m3 lo sp tp p a MU TPE LO LD Ha RVp.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof H_ERRNO_AMEM as EA. rewrite <- TPE in EA.
    split.
    - intros Hlt N1 N2 N3. apply MU. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite wa_unsigned by flia. repeat split; try exact I; flia.
    - apply MU. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. unfold shadow_of.
      assert (R : 0 <= Z.shiftr a 3 + SHB < 2 ^ 64)
        by (unfold SHB; rewrite Z.shiftr_div_pow2 by flia; change (2 ^ 3) with 8; Z.div_mod_to_equations; flia).
      rewrite wa_unsigned by exact R.
      unfold amem_rng, SHB, HIGHMEM_LO, TrampSysStmt.SYS_END, TrampSysStmt.PLAN_TAB in *.
      rewrite Z.shiftr_div_pow2 in * by flia. change (2 ^ 3) with 8 in *.
      repeat split; try exact I; Z.div_mod_to_equations; flia.
  Qed.

   
  Lemma sk64p_msg_ok_keep : forall (m m' : mem) (Lm : N -> option ablk3) g ma,
    GzStateA.msg_okA m Lm g ma ->
    (forall b s k a, gz_msg g = GzMsg b s -> Lm b = Some k ->
       LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
       m' (wa a) = m (wa a) /\ m' (wa (shadow_of a)) = m (wa (shadow_of a))) ->
    wmono psegsAS m m' ->
    GzStateA.msg_okA m' Lm g ma.
  Proof.
    intros m m' Lm g ma Hmsg AW WM. unfold GzStateA.msg_okA in *. destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|].
    destruct Hmsg as (He & (k & Hk & HA & Hn) & Hc & Hsh2).
    pose proof (rw_cells_bound psegsAS _ _ _ Hc) as [MB0 MB1]. cbn [cells_size csize] in MB1.
    split; [exact He|]. split; [exists k; split; [exact Hk | split; [exact HA | exact Hn]]|]. split.
    - apply (GzStateKeepA.rw_cells_agree_wkA m m' ma _ Hc).
      + apply GzStateKeepA.gz_wkeepA_of_wmono. exact WM.
      + intros a Hr. cbn [cells_size csize] in Hr. apply (proj1 (AW b s k a eq_refl Hk ltac:(flia))).
    - apply (GzStateA.blk_shA_agree m m' ma _ MB0 Hsh2).
      + exact (proj2 (AW b s k ma eq_refl Hk ltac:(flia))).
      + intros x Hx. exact (proj2 (AW b s k x eq_refl Hk ltac:(flia))).
  Qed.

   
  Lemma sk64p_msg_in_blks : forall g b s, gz_msg g = GzMsg b s -> In b (gz_blks g).
  Proof.
    intros g b s E. unfold gz_blks. rewrite E.
    right. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. left.
    reflexivity.
  Qed.
  Lemma sk64p_freed_msg : forall g b, gz_msg_freed g = Some b -> exists s, gz_msg g = GzMsg b s.
  Proof.
    intros g b E. unfold gz_msg_freed in E. destruct (gz_msg g) as [|b1 s1] eqn:Em; [discriminate|].
    destruct (gz_err g =? Z_MEM_ERROR); [discriminate|]. injection E as <-. exists s1. reflexivity.
  Qed.

   
  Lemma sk64p_cells_keep : forall (m m' : mem) A cs, rw_cells psegsAS m A cs ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    rw_cells psegsAS m' A cs.
  Proof.
    intros m m' A cs H K. apply (GzStateKeepA.rw_cells_agree_wkA m m' A cs H).
    - intros a Ha Hw. exact (proj2 (K a Ha) Hw).
    - intros a Ha. exact (proj1 (K a Ha)).
  Qed.

   
  Lemma sk64p_c1_size23 : forall g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
    Z.of_nat (cells_size (firstn 23 (GzSk64WalkLibA.sk64_c1_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
                                       zr1 zr2))) = 120.
  Proof. intros. reflexivity. Qed.
  Lemma sk64p_c1_size26 : forall g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
    Z.of_nat (cells_size (skipn 26 (GzSk64WalkLibA.sk64_c1_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
                                      zr1 zr2))) = 112.
  Proof. intros. reflexivity. Qed.

   
  Lemma sk64p_shadow_out : forall p a, amem_rng p 248 -> 0 <= a <= ATOP ->
    0 <= shadow_of a < 2 ^ 64 /\ (shadow_of a < p \/ p + 248 <= shadow_of a).
  Proof.
    intros p a RVp Ha. pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    unfold shadow_of. rewrite Z.shiftr_div_pow2 by flia. change (2 ^ 3) with 8.
    unfold amem_rng, SHB, HIGHMEM_LO in *. split; Z.div_mod_to_equations; flia.
  Qed.

  Lemma gzsk_copy_ok_routeA : gzsk_copy_ok_route.
  Proof.
    unfold gzsk_copy_ok_route.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g offset whence disp pos lo B r s' Ha1 Ha2 HW32 HMR HHC HE HW HBND HPL HLS Er PIN PRE.
    pose proof (sk64p_lseek_ok_range _ _ _ _ _ _ _ _ HLS Er) as RR.
    assert (ED0 : 0 < ABase.AFREE_STACK) by reflexivity.
    assert (ED8 : ABase.AFREE_STACK mod 8 = 0) by reflexivity.
     
    unfold GzSeekM.gzseek64_m. rewrite HPL.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG _ _ ZHooksD.G0
              (fun hk => ZHooksS.gh_lseek hk (gz_fd g) disp SysState.SEEK_CUR) (fun rr hk => sk64p_copy_rest g pos rr hk) d
              r (DState.d_alloc_n d) s' (DslZlibS.zt_errno (DState.d_t d)) []
              (pos, GzSeekM.gz_seek_copy g pos) (DState.d_alloc_n d) s' (DslZlibS.zt_errno (DState.d_t d)) (sk64p_msg_log g)
              st (fun res st1 RNG1 ms1 => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG1
                     (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
                        (fun hk => sk64p_copy_rest g pos (fst res) hk) (snd res)) st1
                     (seek_postA DSTK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B) ms1)
              _ _ (sk64p_copy_lseek_run ZHooksD.G0 g disp d r s' HLS)).
    3: { intros d1' st1' RNG1 ms1 H. exact H. }
    1: { intros l. exact (sk64p_copy_rest_run ZHooksD.G0 g pos r (DState.d_alloc_n d) (DState.d_sched32 d)
                            (DState.d_cfg d) s' (DslZlibS.zt_errno (DState.d_t d)) l Er). }
    apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_unfoldA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0
                    (fun hk => ZHooksS.gh_lseek hk (gz_fd g) disp SysState.SEEK_CUR) d r _ st _ _
                    (sk64p_copy_lseek_run ZHooksD.G0 g disp d r s' HLS))).
    cbn [ZHooksS.gs_log rev ZHooksD.replayD].
    apply ZliftSKitF.implMF_modify_l.
    set (d1 := ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s'
                                   (DslZlibS.zt_errno (DState.d_t d)) []) d).
    assert (DF : DslZlibS.zt_sys (DState.d_t d1) = s' /\ DslZlibS.zt_errno (DState.d_t d1) = DslZlibS.zt_errno (DState.d_t d)
                 /\ DState.d_alloc_n d1 = DState.d_alloc_n d /\ DState.d_blocks d1 = DState.d_blocks d
                 /\ DState.d_sched32 d1 = DState.d_sched32 d /\ DState.d_cfg d1 = DState.d_cfg d).
    { first [ exact (GzRewindPfA.gzrw_lsfail_dA d (DslZlibS.zt_errno (DState.d_t d)) s')
            | solve [unfold d1; repeat split] | dv "DF" ]. }
    destruct DF as (D1 & D2 & D3 & D4 & D5 & D6).
     
    destruct PRE as (Ha0 & Hp & Hrep & HIH & Hrd & Hwr & Hpre).
    pose proof L1_64 as HL1. pose proof L2_64 as HL2.
    pose proof dstk64_ge as DG. pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    assert (DEB : 80 + ABase.AFREE_STACK <= DSTK) by (clear; unfold GZSEEK64_STACK_SA; flia).
    assert (EN : mem_inv psegsAS m /\ stk psegsAS m lo (bv_unsigned sp)
                 /\ lo + 80 <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - DSTK
                 /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)
                 /\ shbase_ok psegsAS m /\ gz_fpA RNG p
                 /\ (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p)
                 /\ (0 <= p /\ p + 248 <= ATOP)
                 /\ (forall k, In k (LB ++ LBL) ->
                       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                       /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP)).
    { eapply GzEntryKitA.gz_entryA with (D := DSTK) (K := 80); try eassumption; flia. }
    destruct EN as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct P6 as (SC & _ & _ & _ & S2 & TP). destruct P7 as (ER & S1 & S3).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & LL1 & LL2 & LL3 & LL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
    pose proof BLK as (AL & SZ0 & RV).
    pose proof Hrg as Hrg0.
    unfold gz_ranges, gz_u32, gz_s32, gz_s64 in Hrg0.
    destruct Hrg0 as (Rhv & Rps & Rmd & Rfd & Rsz & Rwt & Rdr & Rjk & Rhw & Rag & Rst & Ref & Rpa & Rlv & Rsg & Rrs & Rfn
                      & Rsk & Rer & Rai & Rao & _ & _).
    unfold GzBoundS.gz_bndU, GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_BND in HBND.
    destruct HBND as ((Hsk0 & Hph) & Hsum3).
    assert (A0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (A1 : a1 = Z_to_bv 64 offset) by (apply sk64p_word_of_signed64; exact Ha1).
    assert (Ho : - 2 ^ 63 <= offset < 2 ^ 63) by (rewrite <- Ha1; apply sk64p_signed_range).
    assert (HWR : - 2 ^ 31 <= whence < 2 ^ 31) by (unfold gz_s32 in HW32; flia).
    assert (A2 : a2 = Z_to_bv 64 whence) by (apply sk64p_word_of_signed; [exact Ha2 | exact HWR]).
    assert (HM : gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) by (left; exact HMR).
    assert (HE' : gz_err g = 0 \/ gz_err g = -5) by (unfold Z_OK, GzSeekM.Z_BUF_ERROR in HE; exact HE).
    assert (HW' : whence = 0 \/ whence = 1) by (unfold SysState.SEEK_SET, SysState.SEEK_CUR in HW; exact HW).
    assert (SPHI : bv_unsigned sp <= 2 ^ 47) by (clear - P5 X5; lia).
    assert (P2x : p + 248 <= 2 ^ 64) by (clear - HPB AHI; lia).
    assert (LD96 : lo <= bv_unsigned sp - 96) by (clear - LD DG; lia).
    assert (SEP96 : p + 248 <= bv_unsigned sp - 96 \/ bv_unsigned sp <= p) by (left; clear - HPB LOA LD96; lia).
    assert (S1' : errno_addr tp + 4 <= bv_unsigned sp - 96 \/ bv_unsigned sp <= errno_addr tp)
      by (clear - S1 DG; lia).
    assert (S2' : TrampSysStmt.SYS_END AddrAS.d_fabsent <= bv_unsigned sp - 96
                  \/ bv_unsigned sp <= TrampSysStmt.PLAN_TAB AddrAS.d_fabsent) by (clear - S2 DG; lia).
    pose proof H_XSYS as HX. rewrite <- X1 in HX.
    pose proof H_ERRNO_AMEM as RERR. rewrite <- X1 in RERR.
    assert (XSk : forall k a, In k (LB ++ LBL) ->
              LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
              ~ (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAS.d_fabsent)
              /\ ~ (errno_addr tp <= a < errno_addr tp + 4)).
    { intros k a Hin Hr.
      assert (INB : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK))
        by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
      pose proof (HX _ _ _ _ _ _ a P1 INB Hr) as N.
      split; intros C; apply N; [left; apply H_SYS_FP; exact C | right; exact C]. }
    destruct Hs as (k0 & Hk0 & Hka & Hks).
    assert (INkL : In k0 LBL).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k1 & Hk1 & Hin1).
      rewrite Hk0 in Hk1. injection Hk1 as <-. exact Hin1. }
    assert (INk : In k0 (LB ++ LBL)) by (apply in_or_app; right; exact INkL).
    assert (INB0 : In (GzCallA.to_ablockS k0) (GzCallA.gz_blocksA LB LBL FK))
      by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; exact INk).
    assert (XSp : forall a, p <= a < p + 248 ->
              ~ (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAS.d_fabsent)
              /\ ~ (errno_addr tp <= a < errno_addr tp + 4))
      by (intros a Ha; apply (XSk k0 a INk); clear - Ha Hka Hks; lia).
    assert (PS0 : TrampSysStmt.PLAN_TAB AddrAS.d_fabsent < TrampSysStmt.SYS_END AddrAS.d_fabsent)
      by (unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; flia).
    assert (S4b : p + 248 <= TrampSysStmt.PLAN_TAB AddrAS.d_fabsent \/ TrampSysStmt.SYS_END AddrAS.d_fabsent <= p).
    { destruct (Z_le_gt_dec (p + 248) (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent)) as [C|C]; [left; exact C|].
      destruct (Z_le_gt_dec (TrampSysStmt.SYS_END AddrAS.d_fabsent) p) as [C2|C2]; [right; exact C2|].
      exfalso.
      apply (proj1 (XSp (Z.max p (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent)) ltac:(clear - C C2 PS0; lia))).
      clear - C C2 PS0. lia. }
    assert (S4c : p + 248 <= errno_addr tp \/ errno_addr tp + 4 <= p).
    { destruct (Z_le_gt_dec (p + 248) (errno_addr tp)) as [C|C]; [left; exact C|].
      destruct (Z_le_gt_dec (errno_addr tp + 4) p) as [C2|C2]; [right; exact C2|].
      exfalso. apply (proj2 (XSp (Z.max p (errno_addr tp)) ltac:(clear - C C2; lia))). clear - C C2. lia. }
     
    eapply (WK_checks_ok RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
              s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              A0 Hp ltac:(clear - HPB; pose proof (@ATOP_hi rc); lia) HM HE' Hc MI ST LO80 LOA FSTK FIMG SB BLK FPA SEP).
    intros s1' a4' a5' a6' s3' s5' s7' m1 Es1 Ea5 Es3 Es5 Es7 MU1 WM1 MI1 ST1 FR1 Hc1 SZ1.
    assert (SC1 : TrampSysStmt.sys_cells psegsAS AddrAS.d_fabsent m1 (DslZlibS.zt_sys (DState.d_t d))).
    { eapply sk64p_sys_cells_munch; [exact SC | exact MU1 | exact WM1 |].
      cbn [disjoint_from]. split; [clear - S2'; lia | exact I]. }
    assert (ER1 : rw_cells psegsAS m1 (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))]).
    { eapply rw_cells_transport; [exact ER | exact MU1 | exact WM1 |].
      cbn [disjoint_from cells_size csize]. split; [clear - S1'; lia | exact I]. }
    pose proof (gzsk_plan_split g offset whence HM HE HW) as PS. rewrite HPL in PS.
    eapply (WK_plan RNG _ ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1' (Z_to_bv 64 p)
              a1 a2 (Z_to_bv 64 (-1)) a5' a4' a6' a7 (Z_to_bv 64 (p + 24)) s3' s4 s5 s5' s7' s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 p offset
              whence g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              eq_refl eq_refl A1 A2 eq_refl Es3 Es7 Hp ltac:(clear - HPB; pose proof (@ATOP_hi rc); lia) HW' Ho Rpa
              ltac:(clear - Hsk0 Hph Hsum3 Rps Rsk Rpa Rhv; lia) ltac:(clear - Hsk0 Hph Hsum3 Rps Rsk Rpa Rhv; lia) ltac:(clear - Hsk0 Hph Hsum3 Rps Rsk Rpa Rhv; lia)
              Hc1 MI1 AL SZ1 RV FPA).
    - intros HRF. exfalso. rewrite HRF in PS. discriminate.
    - intros HGO a1'' a4'' a6''.
      assert (P0S : -2^63 < GzSk64WalkLibA.sk64_pos0 g whence).
      { clear - Hph Hsk0 Hsum3 Rps Rsk Rhv. unfold GzSk64WalkLibA.sk64_pos0. destruct (whence =? 0); [lia|].
        rewrite (GzSeekM.s64_id (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)))
          by (destruct (gz_past g =? 0); flia).
        destruct (gz_past g =? 0); flia. }
      destruct (gzsk_ovf_pass (GzSk64WalkLibA.sk64_pos0 g whence) offset (gz_pos g) Ho ltac:(clear - P0S; pose proof (gzsk_pos0_range g whence); lia) HGO) as (PR & P3x).
      rewrite HGO in PS. cbv zeta in PS.
      assert (RC : (gz_mode g =? GZ_READ) && (gz_how g =? COPY) = true)
        by (rewrite HMR, HHC, !Z.eqb_refl; reflexivity).
      rewrite RC in PS. injection PS as ED EP.
      rewrite <- EP in PR, P3x, ED |- *.
      assert (HD2 : - 2 ^ 63 <= pos - gz_pos g < 2 ^ 63).
      { first [ (clear - PR P3x Rps; unfold GzSeekM.GZ_OFF_MAX in *; destruct (Z.ltb_spec (gz_pos g) 0) as [N|N]; [specialize (P3x N)|]; lia) | dv "HD" ]. }
      assert (HDH : - 2 ^ 63 <= pos - gz_pos g - gz_have g) by flia.
      assert (EDISP : disp = pos - gz_pos g - gz_have g).
      { rewrite ED. rewrite (GzSeekM.s64_id (gz_pos g + gz_have g)) by flia.
        rewrite (GzSeekM.s64_id (pos - (gz_pos g + gz_have g))) by flia. flia. }
      rewrite EDISP in HLS.
      eapply (WK_dispatch RNG _ ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2
                (Z_to_bv 64 (p + 16)) s1' (Z_to_bv 64 p) a1 a1'' (Z_to_bv 64 (-1)) a5' (Z_to_bv 64 (gz_pos g)) a4''
                a6'' (Z_to_bv 64 (p + 24)) s3' (Z_to_bv 64 pos) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) s5' s7' s8 s9 s10 s11 t3 t4 t5 t6 F fc
                m1 p pos g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                eq_refl eq_refl eq_refl eq_refl eq_refl Ea5 Es3 eq_refl eq_refl Es7 Hp ltac:(clear - HPB; pose proof (@ATOP_hi rc); lia) HM
                PR ltac:(clear - Rps; lia) Rhw Hc1 MI1 AL SZ1 RV FPA).
      + intros HWm. exfalso. rewrite HMR in HWm. unfold GZ_READ, GZ_WRITE in HWm. flia.
      + intros HT _ a1x a3x. exfalso. destruct HT as [HWm | (_ & HC)].
        * rewrite HMR in HWm. unfold GZ_READ, GZ_WRITE in HWm. flia.
        * exact (HC HHC).
      + intros _ HC. exfalso. exact (HC HHC).
      + intros _ _ a1''' a3'''.
         
        eapply (WK_copy_call LSEEK RNG _ ra sp gp tp t0 t1 t2 (Z_to_bv 64 (p + 16)) s1' (Z_to_bv 64 p)
                  a1''' a3''' (Z_to_bv 64 (-1)) a5' (Z_to_bv 64 (gz_pos g)) a4'' a6'' (Z_to_bv 64 (p + 24)) s3' (Z_to_bv 64 pos)
                  (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) s5' s7' s8 s9 s10 s11 t3 t4 t5 t6 s0 s1 s2 s3 s4 s5 s6 s7 ra F fc m1
                  lo p pos g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                  (DslZlibS.zt_sys (DState.d_t d)) (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))
                  eq_refl eq_refl eq_refl Es3 eq_refl eq_refl Es5 Hp P2x HMR PR Rps HD2 Rhv HDH Rfd Hc1 MI1 AL SZ1 RV FPA
                  FR1 ST1 LD96 LOA SPHI FSTK FIMG SC1 ER1 P16 RERR TP S1' S2' S3 SEP96 S4b S4c).
        intros m2 r0 e0 s0' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 LS MU2 WM2 MI2 ST2 FR2 Hc2 SZ2 SC2 ER2.
         
        rewrite (proj1 (sk64p_lseek_ok_any_e _ _ (bv_unsigned (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))) _ _ _ _
                          _ _ HLS Er)) in LS.
        injection LS as <- <- <-.
        rewrite Z_to_bv_bv_unsigned in ER2.
         
        assert (MUC : munch [(bv_unsigned sp - 96, bv_unsigned sp);
                             (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent, TrampSysStmt.SYS_END AddrAS.d_fabsent);
                             (errno_addr tp, errno_addr tp + 4)] m m2).
        { intros x HO. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in HO. destruct HO as (O1 & O2 & O3 & _).
          rewrite (MU2 x) by (cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]; split; [flia | split; [exact O2 | split; [exact O3 | exact I]]]).
          apply MU1. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [flia | exact I]. }
        assert (WMt : wmono psegsAS m m2) by (eapply wmono_trans; [exact WM1 | exact WM2]).
        assert (STm2 : stk psegsAS m2 lo (bv_unsigned sp)).
        { first [ lazymatch type of FR2 with rw_cells _ _ _ ?cs =>
                    replace (bv_unsigned sp) with (bv_unsigned sp + -80 + Z.of_nat (cells_size cs))
                      by (cbn [cells_size csize]; clear; flia) end;
                  apply stk_release; [exact ST2 | exact FR2 | clear - LD96; lia]
                | dv "STm2" ]. }
        assert (POST1 : call_postA DSTK sp tp L RNG LB LBL FK (fun _ : Z => False) lo m st d1 m2 LBL fc B RNG).
        { first [ apply (H_SYS_POST DSTK TICKS L RNG m m2 st d d1 LB LBL FK ra sp tp fc lo B _ _ s'
                           (DslZlibS.zt_errno (DState.d_t d)) Hpre MUC WMt); try assumption;
                  constructor; [left; cbn [fst snd]; clear - LD96; lia|];
                  constructor; [right; right; left; cbn [fst snd]; split; [exact PS0 | intros a Ha; apply H_SYS_FP; exact Ha]|];
                  constructor; [right; right; right; cbn [fst snd]; clear; flia | constructor]
                | dv "POST1" ]. }
        assert (NX : call_preA DSTK TICKS L RNG m2 st d1 LB LBL FK ra sp tp fc lo B
                     /\ GzCallA.gz_locale_pinA psegsAS LOCPS m2 tp).
        { first [ eapply GzDpostSeqA.gz_call_pre_nextA;
                    [ exact HL1 | exact N_SYS | exact N_ERRNO | exact P_APRES | exact P_XSYS | exact Z_ERRNO
                    | vm_compute; discriminate | vm_compute; discriminate
                    | exact Hpre | exact PIN | exact POST1 | intros a _ F0; exact F0
                    | clear - DG; lia | exact X3 | exact D5 | exact D6
                    | rewrite D3; apply Z.le_refl | rewrite D3; exact X9 ]
                | dv "NX" ]. }
        destruct NX as (PRE2 & PIN2).
         
        eapply (WK_copy_ret RNG _ _ sp gp tp y5 y6 y7 (Z_to_bv 64 (p + 16))
                  s1' (Z_to_bv 64 r) y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (Z.shiftr p 3 + SHB))
                  (Z_to_bv 64 SHB) (Z_to_bv 64 pos) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15))
                  (Z_to_bv 64 p) s8 s9 s10 s11 y28 y29 y30 y31 s0 s1 s2 s3 s4 s5 s6 s7 ra F fc m2
                  lo p pos r g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Es1 eq_refl Hp P2x HMR HHC ltac:(flia)
                  Hc2 MI2 AL SZ2 RV FPA FR2 ST2 LO80 LOA SPHI FSTK FIMG SEP).
        1: { intros HN. exfalso. exact (Er HN). }
        intros _ m3 a3x MU3 WM3 MI3 ST3 FR3 Hc3 SZ3.
        apply ExecF.evtF_done. cbv beta.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.epostF fst snd].
        unfold sk64p_copy_rest. cbv beta. cbn [fst snd]. fold d1.
        first [ lazymatch goal with |- context [Z.eqb ?x (-1)%Z] => destruct (Z.eqb x (-1)%Z) eqn:ER0 end
              | destruct (r =? -1) eqn:ER0 ];
          [apply Z.eqb_eq in ER0; exfalso; exact (Er ER0)|].
         
        assert (MUC3 : munch [(bv_unsigned sp - 96, bv_unsigned sp);
                              (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent, TrampSysStmt.SYS_END AddrAS.d_fabsent);
                              (errno_addr tp, errno_addr tp + 4); (p, p + 120)] m m3).
        { intros x HO. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in HO. destruct HO as (O1 & O2 & O3 & O4 & _).
          rewrite (MU3 x) by (cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]; split; [exact O4 | exact I]).
          apply MUC. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [exact O1 | split; [exact O2 | split; [exact O3 | exact I]]]. }
        assert (WM3t : wmono psegsAS m m3) by (eapply wmono_trans; [exact WMt | exact WM3]).
        assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp + -80)
          by (apply unsigned_lit; flia).
        assert (ST3s : stk psegsAS m3 lo (bv_unsigned sp)).
        { first [ lazymatch type of FR3 with rw_cells _ _ _ ?cs =>
                    replace (bv_unsigned sp) with (bv_unsigned sp + -80 + Z.of_nat (cells_size cs))
                      by (cbn [cells_size csize]; clear; flia) end;
                  apply stk_release; [exact ST3 | exact FR3 | clear - LD96; lia]
                | dv "ST3s" ]. }
        destruct (sk64p_c1_parts psegsAS m3 p g pa ma ia oa (if GzStateP.gz_next_live g then oa + gz_next g else nx) st0
                    jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc3) as (CA & C120 & C124 & C128 & C136).
        assert (KEEP3 : forall a, 0 <= a <= ATOP ->
                  (a < ATOP -> ~ (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAS.d_fabsent) ->
                   ~ (errno_addr tp <= a < errno_addr tp + 4) -> ~ (p <= a < p + 120) -> m3 (wa a) = m (wa a))
                  /\ m3 (wa (shadow_of a)) = m (wa (shadow_of a)))
          by (intros a Ha; exact (sk64p_kept_w3 m m3 lo sp tp p a MUC3 X1 LOA LD96 Ha RV)).
        assert (MSG3 : GzStateA.msg_okA m3 (bmapA (DState.d_blocks d1) LBL) g ma).
        { first [ rewrite D4;
                  apply (sk64p_msg_ok_keep m m3 _ g ma (proj1 (proj2 (proj2 (proj2 Hrest)))));
                  [| exact WM3t];
                  intros b s k a Em Hk Hr;
                  assert (Hin : In k (LB ++ LBL))
                    by (apply in_or_app; right; destruct HIH as (_ & HIN & _);
                        destruct (HIN b (sk64p_msg_in_blks g b s Em)) as (k' & Hk' & Hin');
                        rewrite Hk in Hk'; injection Hk' as <-; exact Hin');
                  destruct (HB k Hin) as (K0 & K1 & K2);
                  destruct (XSk k a Hin Hr) as (N1 & N2);
                  assert (APk : LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= p \/ p + 248 <= LibBlkMapA.ab3_addr k)
                    by exact (Hap b k (GzStateP.in_owned_msg g b s Em) Hk);
                  destruct (KEEP3 a ltac:(clear - K0 K1 K2 Hr; lia)) as (KA & KS);
                  split; [apply KA; [clear - K2 Hr; lia | exact N1 | exact N2 | clear - APk Hr; lia] | exact KS]
                | dv "MSG3" ]. }
        assert (BLK3 : GzHandleSA.gz_blkA m3 p).
        { first [ split; [exact AL|]; split; [unfold shz0; rewrite (nshz_248 p ltac:(flia) AL); unfold shadow_of; exact SZ3
                                             | exact RV]
                | dv "BLK3" ]. }
        assert (APART : forall (b : N) (s : list Z) (k : ablk3), gz_msg g = GzMsg b s ->
                  bmapA (DState.d_blocks d1) LBL b = Some k ->
                  LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= p \/ p + 248 <= LibBlkMapA.ab3_addr k).
        { first [ intros b s k Em Hk; rewrite D4 in Hk; exact (Hap b k (GzStateP.in_owned_msg g b s Em) Hk)
                | dv "APART" ]. }
        assert (MFL : GzCloseCalleeSA.ids_listedA d1 LBL (GzCloseCalleeSA.msg_freesA g)).
        { first [ unfold GzCloseCalleeSA.ids_listedA, GzCloseCalleeSA.msg_freesA;
                  destruct (gz_msg_freed g) as [b|] eqn:Ef;
                  [ split; [first [ apply NoDup_singleton | (constructor; [intros HH; inversion HH | constructor]) ]|];
                    intros b0 [<-|[]];
                    destruct (sk64p_freed_msg g b Ef) as (sb & Emb);
                    destruct HIH as (_ & HIN & _); destruct (HIN b (sk64p_msg_in_blks g b sb Emb)) as (k & Hk & Hin);
                    split; [rewrite D4; rewrite (LibBlkMapKeepA.bmapA_lookup _ _ _ _ P2 Hk); discriminate |
                            exists k; split; [rewrite D4; exact Hk | exact Hin]]
                  | split; [first [ apply NoDup_nil_2 | constructor ] | intros b0 []] ]
                | dv "MFL" ]. }
        assert (PREE : GzCloseCalleeSA.cpreA AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS
                         glob_shzS atraces_okS aresv_okS ABase.AFREE_STACK GzSeekPS.GZSEEK_TICKS L RNG m3 st d1 LB LBL FK
                         (Z_to_bv 64 (AddrAS.f_gzseek64 + 588)) (Z_to_bv 64 (bv_unsigned sp + -80)) tp fc lo B).
        { first [ unfold GzCloseCalleeSA.cpreA;
                  eapply GzDpostSeqA.gz_call_pre_push_wA;
                    [ exact W_AHEAP | exact W_RAUXV | exact W_SCHED | exact W_RT | exact W_GLOB | exact W_STKSH
                    | exact W_LOCALE | exact HL1 | exact HL2 | exact W_SYS | exact W_ERRNO | exact N_SYS | exact N_ERRNO
                    | exact P_SYS | exact P_ERRNO | exact PRE2 | exact ED0 | clear - DEB; lia | lia | lia
                    | replace (bv_unsigned sp - (bv_unsigned sp + -80)) with 80 by flia; reflexivity
                    | apply Z.le_refl
                    | rewrite unsigned_lit by (vm_compute; split; [discriminate | reflexivity]); vm_compute; reflexivity
                    | exact MU3 | exact WM3
                    | constructor; [| constructor]; right; cbn [fst snd]; split;
                      [ exists k0; split; [exact INB0 | rewrite Hka; clear - Hks; lia]
                      | intros a Ha; exact I ]
                    | exact MI3 | exact ST3s ]
                | dv "PREE" ]. }
         
        destruct (sk64p_msg_free_run ZHooksD.G0 g d1) as (u & RUN2).
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG _ _ ZHooksD.G0
                  (fun hk => GzErrorS.gz_msg_free_h hk g) (fun _ _ => ZIface.sret (pos, GzSeekM.gz_seek_copy g pos)) d1
                  u (DState.d_alloc_n d1) (DslZlibS.zt_sys (DState.d_t d1)) (DslZlibS.zt_errno (DState.d_t d1))
                  (sk64p_msg_log g) (pos, GzSeekM.gz_seek_copy g pos) (DState.d_alloc_n d1)
                  (DslZlibS.zt_sys (DState.d_t d1)) (DslZlibS.zt_errno (DState.d_t d1)) [] st _ _ _ RUN2).
        1: { intros l. reflexivity. }
        1: { refine (ERRI (Z_to_bv 64 (AddrAS.f_gzseek64 + 436)) (Z_to_bv 64 (bv_unsigned sp + -80))
                     gp tp y5 y6 y7 (Z_to_bv 64 (p + 16)) s1' (Z_to_bv 64 p) a3x (Z_to_bv 64 0)
                     (Z_to_bv 64 (-1)) y14 y15 y16 y17 (Z_to_bv 64 (Z.shiftr p 3 + SHB)) (Z_to_bv 64 SHB)
                     (Z_to_bv 64 pos) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15))
                     (Z_to_bv 64 p) s8 s9 s10 s11 y28 y29 y30 y31 F fc L RNG m3 st d1 LB LBL FK p ma g lo B
                     eq_refl Hp eq_refl Es1 eq_refl eq_refl HE' C120 C128 MSG3
                     (ex_intro _ k0 (conj INkL (conj Hka Hks))) BLK3 APART MFL _ PREE).
             unfold GzSk64ErrInlineSA.gzsk_err_cutA.
             exists sp, s0, s1, s2, s3, s4, s5, s6, s7, s8, ra, pos, pa, ia, oa,
               (if GzStateP.gz_next_live g then oa + gz_next g else nx), st0, jk, hw, ef, rs, fn, ni, no, ao,
               pad1, pad2, zr1, zr2.
             do 4 (split; [reflexivity|]).
             split; [exact P2x|]. split; [exact Hc3|]. split; [exact MI3|]. split; [exact ST3|]. split; [exact FR3|].
             split; [exact LO80|]. split; [exact LOA|]. split; [exact SPHI|]. split; [exact FSTK|]. split; [exact FIMG|].
             split; [exact AL|]. split; [exact SZ3|]. split; [exact RV|]. split; [exact FPA | exact SEP]. }
        intros d2 st2 RNG2 ms2 POSTE.
         
        unfold GzSk64ErrInlineSA.gzsk_err_inline_postA in POSTE. cbv beta iota in POSTE.
        destruct POSTE as (ra4 & u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & s2x & s8x
                           & u3 & u4 & u5 & u6 & F2 & fc2 & m4 & LBL2 & EMS & CPE & FRD & Z120 & Z128).
        subst ms2.
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG2 _ ZHooksD.G0 _
                 (pos, GzSeekM.gz_seek_copy g pos) d2 st2); [reflexivity|].
        unfold GzCloseCalleeSA.cpostA in CPE.
        pose proof CPE as ((FPK4 & MI4 & ST4 & RX4 & AH4 & LR4 & AP4 & _) & _).
        rewrite USP in ST4.
        destruct FRD as (FR1d & FR2d & FR3d & FR4d).
        assert (IMG1 : AddrAS.img_lo <= AddrAS.img_hi) by (vm_compute; discriminate).
        assert (IMG2 : AddrAS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate).
         
        assert (FREEAP : forall b k a, gz_msg_freed g = Some b -> bmapA (DState.d_blocks d) LBL b = Some k ->
                  LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> ~ (p <= a < p + 248)).
        { intros b k a Eb Hk Hr Ha. destruct (sk64p_freed_msg g b Eb) as (sb & Em).
          pose proof (Hap b k (GzStateP.in_owned_msg g b sb Em) Hk) as AP. clear - AP Hr Ha. lia. }
        assert (K0F : forall b, In b (GzCloseCalleeSA.msg_freesA g) -> bmapA (DState.d_blocks d1) LBL b <> Some k0).
        { unfold GzCloseCalleeSA.msg_freesA. destruct (gz_msg_freed g) as [b1|] eqn:Ef; [|intros b []].
          intros b [<-|[]] Hbk. rewrite D4 in Hbk.
          first [ apply (FREEAP b1 k0 p eq_refl Hbk) | apply (FREEAP b1 k0 p Ef Hbk) ];
            [rewrite Hka; clear - Hks; lia | clear - Hp; lia]. }
        assert (K0L2 : In k0 LBL2) by exact (FR3d k0 INkL K0F).
        assert (INB0' : In (GzCallA.to_ablockS k0) (GzCallA.gz_blocksA LB LBL2 FK))
          by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact K0L2).
        assert (AH3 : AHEAPS L RNG (ModelA.psa_m st) (GzCallA.gz_blocksA LB LBL FK) m3).
        { pose proof PREE as PREEu. unfold GzCloseCalleeSA.cpreA in PREEu. destruct PREEu as [(AH & _) _]. exact AH. }
         
        assert (XINC : forall a, GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d1) LBL) p g a ->
                  GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g a).
        { intros a XA. unfold GzOpenSA.gz_error_xA in XA. unfold GzStateBlkA.gzfpA.
          destruct XA as [XA | [XA | (b & Eb & (b' & kb & Hb' & Hkb & Hr))]]; [left; clear - XA; lia | left; clear - XA; lia |].
          destruct Hb' as [<- | []]. rewrite D4 in Hkb. right. exists b, kb.
          destruct (sk64p_freed_msg g b Eb) as (sb & Em).
          split; [exact (sk64p_msg_in_blks g b sb Em)|].
          split; [| split; [exact Hkb | exact Hr]].
          intros Eself. rewrite Eself in Hkb. rewrite Hk0 in Hkb. injection Hkb as <-.
          apply (FREEAP b k0 p Eb); [rewrite Eself; exact Hk0 | rewrite Hka; clear - Hks; lia | clear - Hp; lia]. }
         
        assert (OFFX : forall a, 0 <= a < 2 ^ 47 ->
                  ~ GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g (shadow_of a)).
        { intros a Ha HXa. unfold GzStateBlkA.gzfpA in HXa. destruct HXa as [HXa | (b & kb & Hb & _ & Hkb & HXa)].
          - apply (A_OFFSH L RNG _ _ m k0 a P1 INB0 Ha). rewrite Hka. clear - HXa Hks. lia.
          - assert (INb : In (GzCallA.to_ablockS kb) (GzCallA.gz_blocksA LB LBL FK))
              by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
                  exact (GzStateA.gz_in_heapA_blk _ g LBL b kb HIH Hb Hkb)).
            exact (A_OFFSH L RNG _ _ m kb a P1 INb Ha HXa). }
         
        assert (FR4 : rw_cells psegsAS m4 (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)))
                        [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
        { first [ eapply GzDirectPfSAK.gzd_frame_backA;
                  try eassumption;
                  try (rewrite USP; cbn [cells_size csize]; clear_disj; lia);
                  try (rewrite USP; exact FR3);
                  intros a Ha HXa; rewrite USP in Ha; cbn [cells_size csize] in Ha;
                  pose proof (GzDirectPfSAK.gzd_gzfp_belowA _ (LB ++ LBL) p g a
                                (GzEntryKitA.gz_in_heap_appA _ g LB LBL HIH) HB HP0 HPB (XINC a HXa)) as BL;
                  flia
                | dv "FR4" ]. }
        rewrite USP in FR4.
        assert (FSTK4 : rng RNG2 lo (bv_unsigned sp - lo)).
        { first [ apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk L RNG RNG2 _ _ FPK4 FSTK); apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart_atop; exact LOA | dv "FSTK4" ]. }
        assert (FIMG4 : rng RNG2 AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)).
        { first [ apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk L RNG RNG2 _ _ FPK4 FIMG); apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart_img; flia | dv "FIMG4" ]. }
         
        assert (AGR34 : forall a, 0 <= a < 2 ^ 64 ->
                  (exists k, In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK)
                             /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
                  ~ GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d1) LBL) p g a ->
                  m4 (wa a) = m3 (wa a)
                  /\ (wview psegsAS m3 (wa a) <> None -> wview psegsAS m4 (wa a) <> None)).
        { first [ intros a Ha (k & INk' & Hr) NXa;
                  apply (C_APRES _ _ _ m3 m4 a AP4 Ha (C_HEAP _ _ a k INk' Hr));
                  intros [XA | XS]; [exact (NXa XA) | exact (X_OFFH L RNG _ _ m3 _ a AH3 INk' Hr ltac:(rewrite <- X1; exact XS))]
                | dv "AGR34" ]. }
        assert (KH : forall a, p <= a < p + 248 -> ~ (p + 120 <= a < p + 124) -> ~ (p + 128 <= a < p + 136) ->
                  m4 (wa a) = m3 (wa a)
                  /\ (wview psegsAS m3 (wa a) <> None -> wview psegsAS m4 (wa a) <> None)).
        { first [ intros a Ha N1 N2;
                  apply AGR34; [clear - Ha P2x Hp; lia | exists k0; split; [exact INB0 | rewrite Hka; clear - Ha Hks; lia] |];
                  unfold GzOpenSA.gz_error_xA;
                  intros [XA | [XA | (b & Eb & (b' & kb & Hb' & Hkb & Hr))]]; [exact (N1 XA) | exact (N2 XA) |];
                  destruct Hb' as [<- | []]; rewrite D4 in Hkb; exact (FREEAP b kb a Eb Hkb Hr Ha)
                | dv "KH" ]. }
         
        lazymatch type of CA with rw_cells _ _ _ ?cs =>
          assert (CA4 : rw_cells psegsAS m4 p cs)
        end.
        { first [ apply (sk64p_cells_keep m3 m4 p _ CA); intros a Ha; rewrite sk64p_c1_size23 in Ha;
                  apply KH; clear - Ha; lia
                | dv "CA4" ]. }
        assert (C124_4 : rw_cells psegsAS m4 (p + 124) [CB 4 pad2]).
        { first [ apply (sk64p_cells_keep m3 m4 (p + 124) _ C124); intros a Ha; simpl in Ha;
                  apply KH; clear - Ha; lia
                | dv "C124_4" ]. }
        lazymatch type of C136 with rw_cells _ _ _ ?cs =>
          assert (C136_4 : rw_cells psegsAS m4 (p + 136) cs)
        end.
        { first [ apply (sk64p_cells_keep m3 m4 (p + 136) _ C136); intros a Ha; rewrite sk64p_c1_size26 in Ha;
                  apply KH; clear - Ha; lia
                | dv "C136_4" ]. }
        pose proof (sk64p_c2_of_parts psegsAS m4 p g pa ma ia oa _ st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                      CA4 Z120 C124_4 Z128 C136_4) as Hc4.
         
        assert (SZ4z : shz0 psegsAS m4 p 248).
        { first [ pose proof BLK3 as (_ & SZb & _);
                  apply (GzStateA.shz0_agreeA psegsAS m3 m4 p 248 ltac:(clear - Hp; lia) ltac:(lia) SZb);
                  intros x Hx;
                  exact (H_BLKSH L L RNG RNG2 _ _ _ _ m3 m4 k0 x AH3 AH4 INB0 INB0'
                           ltac:(rewrite Hka; clear - Hx Hks; lia))
                | dv "SZ4z" ]. }
        assert (SZ4 : u8ro psegsAS m4 (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31)).
        { first [ pose proof SZ4z as SZc; unfold shz0 in SZc;
                  rewrite (nshz_248 p ltac:(clear - Hp; lia) AL) in SZc; unfold shadow_of in SZc; exact SZc
                | dv "SZ4" ]. }
        assert (FPA4 : gz_fpA RNG2 p).
        { first [ destruct (L4 _ _ _ _ _ k0 AH4 INB0') as (R1 & R2); rewrite Hka in R1, R2;
                  assert (NL : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p (LibBlkMapA.ab3_size k0)))
                    by (unfold nshz; rewrite !Z.shiftr_div_pow2 by flia; change (2 ^ 3) with 8;
                        Z.div_mod_to_equations; flia);
                  split;
                  [ exact (ExecF.rng_sub RNG2 p (LibBlkMapA.ab3_size k0) p 248 R1 (Z.le_refl p) ltac:(flia))
                  | exact (ExecF.rng_sub RNG2 (shadow_of p) (Z.of_nat (nshz p (LibBlkMapA.ab3_size k0))) (shadow_of p)
                             (Z.of_nat (nshz p 248)) R2 (Z.le_refl _) ltac:(flia)) ]
                | dv "FPA4" ]. }
         
        eapply (WK_copy_end RNG2 _ ra4 sp gp tp u0 u1 u2 (Z_to_bv 64 (p + 16)) s1' (Z_to_bv 64 p)
                  v1 v2 v3 v4 v5 v6 v7 s2x (Z_to_bv 64 SHB) (Z_to_bv 64 pos) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2))
                  (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 p) s8x s9 s10 s11 u3 u4 u5 u6
                  s0 s1 s2 s3 s4 s5 s6 s7 s8 ra F2 fc2 m4 lo p pos g pa ia oa _ st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                  eq_refl eq_refl eq_refl eq_refl eq_refl Hp P2x HMR HHC Hc4 MI4 AL SZ4 RV FPA4 FR4 ST4 LO80 LOA SPHI
                  FSTK4 FIMG4 SEP).
        intros m5 a1f a2f a3f MU5 WM5 MI5 ST5 Hc5 SZ5. apply ExecF.evtF_done.
         
        assert (AK : forall b0, In b0 (gz_blks (GzSeekM.gz_seek_copy g pos)) ->
                  In b0 (gz_blks g) /\ ~ In b0 (GzCloseCalleeSA.msg_freesA g)).
        { first [ intros b0 H0; unfold GzCloseCalleeSA.msg_freesA;
                  destruct (gz_msg_freed g) as [b|] eqn:Ef;
                  [ destruct (sk64p_freed_msg g b Ef) as (sb & Em);
                    rewrite (sk64p_copy_blks g pos) in H0;
                    destruct (GzRewindPfA.gzrw_reset_keptA g b sb b0 Em (proj1 HIH) H0) as (Hne & Hin);
                    split; [exact Hin | intros [E|[]]; apply Hne; symmetry; exact E]
                  | split; [| intros []];
                    assert (E1 : gz_blks (GzSeekM.gz_seek_copy g pos)
                                 = gz_self g :: GzStateBlkA.gz_ownedA (GzSeekM.gz_seek_copy g pos)) by reflexivity;
                    rewrite E1 in H0; destruct H0 as [<- | H0]; [unfold gz_blks; left; reflexivity |];
                    assert (E2 : gz_blks g = gz_self g :: GzStateBlkA.gz_ownedA g) by reflexivity;
                    rewrite E2; right;
                    exact (GzStateRebuildP.owned_same_blocks g _ (sk64p_copy_same_blocks g pos) b0 H0) ]
                | dv "AK" ]. }
        assert (LEQ : forall b0, In b0 (gz_blks (GzSeekM.gz_seek_copy g pos)) ->
                  bmapA (DState.d_blocks d2) LBL2 b0 = bmapA (DState.d_blocks d) LBL b0 /\ In b0 (gz_blks g)
                  /\ ~ In b0 (GzCloseCalleeSA.msg_freesA g)).
        { first [ intros b0 H0; destruct (AK b0 H0) as (Hb & Hnf);
                  pose proof HIH as (_ & HIN & _); destruct (HIN b0 Hb) as (k & Hk & _);
                  split; [rewrite Hk; exact (FR4d b0 k Hnf ltac:(rewrite D4; exact Hk)) | split; [exact Hb | exact Hnf]]
                | dv "LEQ" ]. }
        assert (HLq : forall b0, b0 = gz_self g \/ In b0 (GzStateBlkA.gz_ownedA (GzSeekM.gz_seek_copy g pos)) ->
                  bmapA (DState.d_blocks d2) LBL2 b0 = bmapA (DState.d_blocks d) LBL b0).
        { first [ intros b0 Hb0; refine (proj1 (LEQ b0 _));
                  destruct Hb0 as [-> | H0]; [left; reflexivity | right; exact H0]
                | dv "HLq" ]. }
        assert (OWNL : forall b0 k, In b0 (GzStateBlkA.gz_ownedA (GzSeekM.gz_seek_copy g pos)) ->
                  bmapA (DState.d_blocks d) LBL b0 = Some k ->
                  In k LBL /\ In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK)
                  /\ In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL2 FK)
                  /\ (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= p \/ p + 248 <= LibBlkMapA.ab3_addr k)
                  /\ 0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                  /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
        { first [
            intros b0 k Hb0 Hk;
            assert (Hin0 : In b0 (gz_blks (GzSeekM.gz_seek_copy g pos))) by (right; exact Hb0);
            destruct (AK b0 Hin0) as (Hbg & Hnf);
            assert (Hown : In b0 (GzStateBlkA.gz_ownedA g))
              by exact (GzStateRebuildP.owned_same_blocks g _ (sk64p_copy_same_blocks g pos) b0 Hb0);
            pose proof HIH as (ND & HIN & HINJ);
            assert (HkL : In k LBL) by exact (GzStateA.gz_in_heapA_blk _ g LBL b0 k HIH Hbg Hk);
            assert (HkL2 : In k LBL2);
            [ apply (FR3d k HkL); revert Hnf; unfold GzCloseCalleeSA.msg_freesA;
              destruct (gz_msg_freed g) as [b1|] eqn:Ef; [|intros _ b []];
              intros Hnf b [<-|[]] Hbk; rewrite D4 in Hbk;
              destruct (sk64p_freed_msg g b1 Ef) as (sb & Em);
              pose proof (HINJ b0 b1 k k Hbg (sk64p_msg_in_blks g b1 sb Em) Hk Hbk eq_refl) as Eb0;
              apply Hnf; left; symmetry; exact Eb0
            | ];
            destruct (HB k ltac:(apply in_or_app; right; exact HkL)) as (K0 & K1 & K2);
            split; [exact HkL|];
            split; [unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact HkL|];
            split; [unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact HkL2|];
            split; [exact (Hap b0 k Hown Hk)|];
            split; [exact K0 | split; [exact K1 | exact K2]]
          | dv "OWNL" ]. }
        assert (OWNK : forall b0 k a, In b0 (GzStateBlkA.gz_ownedA (GzSeekM.gz_seek_copy g pos)) ->
                  bmapA (DState.d_blocks d) LBL b0 = Some k ->
                  LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
                  ~ GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d1) LBL) p g a).
        { first [
            intros b0 k a Hb0 Hk Hr;
            destruct (OWNL b0 k Hb0 Hk) as (HkL & INBk & _ & APk & _);
            assert (Hin0 : In b0 (gz_blks (GzSeekM.gz_seek_copy g pos))) by (right; exact Hb0);
            destruct (AK b0 Hin0) as (Hbg & Hnf);
            pose proof HIH as (ND & HIN & HINJ);
            unfold GzOpenSA.gz_error_xA;
            intros [XA | [XA | (b & Eb & (b' & kb & Hb' & Hkb & Hrb))]]; [clear - APk Hr XA; lia | clear - APk Hr XA; lia |];
            destruct Hb' as [<- | []]; rewrite D4 in Hkb;
            destruct (sk64p_freed_msg g b Eb) as (sb & Em);
            assert (Hbb : In b (gz_blks g)) by exact (sk64p_msg_in_blks g b sb Em);
            assert (INBkb : In (GzCallA.to_ablockS kb) (GzCallA.gz_blocksA LB LBL FK))
              by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
                  exact (GzStateA.gz_in_heapA_blk _ g LBL b kb HIH Hbb Hkb));
            pose proof (H_BLKEQ L RNG _ _ m k kb a P1 INBk INBkb Hr Hrb) as Ekk; subst kb;
            pose proof (HINJ b0 b k k Hbg Hbb Hk Hkb eq_refl) as Eb0;
            revert Hnf; unfold GzCloseCalleeSA.msg_freesA; rewrite Eb; intros Hnf; apply Hnf; left; symmetry;
            exact Eb0
          | dv "OWNK" ]. }
        assert (NZ : forall k, In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK) -> 0 < LibBlkMapA.ab3_size k).
        { first [ intros [[pk Ak] nk] INk'; cbn [LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd];
                  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ P1 INk') as (N1 & _); cbn [fst snd] in N1; flia
                | dv "NZ" ]. }
         
        assert (WK : GzStateKeepA.gz_wkeepA (fun a => p <= a < p + 248
                       \/ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL)
                            (GzStateBlkA.gz_ownedA (GzSeekM.gz_seek_copy g pos)) a) m m5).
        { first [
            intros a Ha Hw; apply WM5; apply WM3t in Hw;
            destruct Ha as [Ha | (b0 & k & Hb0 & Hk & Hr)];
            [ destruct (Z_le_gt_dec (p + 124) a) as [G1 | G1];
              [ destruct (Z_le_gt_dec (p + 136) a) as [G2 | G2];
                [ exact (proj2 (KH a Ha ltac:(first [ (clear - G1 G2; lia) | flia_k SEP ]) ltac:(first [ (clear - G1 G2; lia) | flia_k SEP ])) Hw)
                | destruct (Z_le_gt_dec (p + 128) a) as [G3 | G3];
                  [ assert (W8 : wr_at psegsAS m4 (p + 128) 8) by (eapply rw_cells_wr_at; [exact Z128 | cbn; first [ (clear; lia) | flia_k SEP ]]);
                    unfold wr_at in W8; destruct W8 as (_ & _ & W8); specialize (W8 (a - (p + 128)) ltac:(first [ (clear - G2 G3; lia) | flia_k SEP ]));
                    replace (p + 128 + (a - (p + 128))) with a in W8 by (first [ (clear; lia) | flia_k SEP ]); exact W8
                  | exact (proj2 (KH a Ha ltac:(first [ (clear - G1 G3; lia) | flia_k SEP ]) ltac:(first [ (clear - G1 G3; lia) | flia_k SEP ])) Hw) ] ]
              | destruct (Z_le_gt_dec (p + 120) a) as [G3 | G3];
                [ assert (W4 : wr_at psegsAS m4 (p + 120) 4) by (eapply rw_cells_wr_at; [exact Z120 | cbn; first [ (clear; lia) | flia_k SEP ]]);
                  unfold wr_at in W4; destruct W4 as (_ & _ & W4); specialize (W4 (a - (p + 120)) ltac:(first [ (clear - G1 G3; lia) | flia_k SEP ]));
                  replace (p + 120 + (a - (p + 120))) with a in W4 by (first [ (clear; lia) | flia_k SEP ]); exact W4
                | exact (proj2 (KH a Ha ltac:(first [ (clear - G1 G3; lia) | flia_k SEP ]) ltac:(first [ (clear - G1 G3; lia) | flia_k SEP ])) Hw) ] ]
            | destruct (OWNL b0 k Hb0 Hk) as (HkL & INBk & _ & APk & K0 & K1 & K2);
              exact (proj2 (AGR34 a ltac:(first [ (clear - Hr K0 K1 K2 AHI ALO; lia) | flia_k SEP ]) (ex_intro _ k (conj INBk Hr)) (OWNK b0 k a Hb0 Hk Hr)) Hw) ]
          | dv "WK" ]. }
         
        assert (KP : GzStateRebuildA.gz_stw_keepA (bmapA (DState.d_blocks d) LBL) p (GzSeekM.gz_seek_copy g pos) m m5).
        { first [
            assert (SHK : forall a kk, In (GzCallA.to_ablockS kk) (GzCallA.gz_blocksA LB LBL FK) ->
                      In (GzCallA.to_ablockS kk) (GzCallA.gz_blocksA LB LBL2 FK) ->
                      LibBlkMapA.ab3_addr kk <= a < LibBlkMapA.ab3_addr kk + LibBlkMapA.ab3_size kk ->
                      0 <= a <= ATOP -> m5 (wa (shadow_of a)) = m (wa (shadow_of a)));
            [ intros a kk I1 I2 Hr BA; destruct (sk64p_shadow_out p a RV BA) as (SR & SO);
              rewrite (MU5 (wa (shadow_of a))) by (rewrite wa_unsigned by exact SR; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside fst snd];
                                                   repeat split; try exact I; first [ (clear - SR SO BA HP0 HPB LOA LO80 LD SPHI ALO AHI; lia) | flia_k SEP ]);
              rewrite (H_BLKSH L L RNG RNG2 _ _ _ _ m3 m4 kk a AH3 AH4 I1 I2 Hr);
              exact (proj2 (KEEP3 a BA))
            | ];
            split; [| split];
            [ intros a Ha Hw; unfold GzStateP.gz_state_w in Hw;
              destruct Ha as [Ha | (b0 & k & Hb0 & Hk & Hr)];
              [ rewrite (MU5 (wa a)) by (rewrite wa_unsigned by (first [ (clear - Ha HP0 HPB AHI ALO; lia) | flia_k SEP ]); cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside fst snd]; repeat split; try exact I; first [ (clear - Ha Hw HP0 HPB LOA LO80 LD SPHI AHI ALO; lia) | flia_k SEP ]);
                rewrite (proj1 (KH a Ha ltac:(first [ (clear - Hw Ha; lia) | flia_k SEP ]) ltac:(first [ (clear - Hw Ha; lia) | flia_k SEP ])));
                destruct (XSp a Ha) as (N1 & N2);
                exact (proj1 (KEEP3 a ltac:(first [ (clear - Ha HP0 HPB; lia) | flia_k SEP ])) ltac:(first [ (clear - Ha HP0 HPB; lia) | flia_k SEP ]) N1 N2 ltac:(first [ (clear - Ha Hw; lia) | flia_k SEP ]))
              | destruct (OWNL b0 k Hb0 Hk) as (HkL & INBk & _ & APk & K0 & K1 & K2);
                rewrite (MU5 (wa a)) by (rewrite wa_unsigned by (first [ (clear - Hr K0 K1 K2 AHI ALO; lia) | flia_k SEP ]); cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside fst snd]; repeat split; try exact I; first [ (clear - Hr K0 K1 K2 APk HP0 HPB LOA LO80 LD SPHI AHI ALO; lia) | flia_k SEP ]);
                rewrite (proj1 (AGR34 a ltac:(first [ (clear - Hr K0 K1 K2 AHI ALO; lia) | flia_k SEP ]) (ex_intro _ k (conj INBk Hr)) (OWNK b0 k a Hb0 Hk Hr)));
                destruct (XSk k a ltac:(apply in_or_app; right; exact HkL) Hr) as (N1 & N2);
                exact (proj1 (KEEP3 a ltac:(first [ (clear - Hr K0 K1 K2; lia) | flia_k SEP ])) ltac:(first [ (clear - Hr K0 K1 K2; lia) | flia_k SEP ]) N1 N2 ltac:(first [ (clear - Hr APk; lia) | flia_k SEP ])) ]
            | intros a Ha; destruct Ha as [Ha | (b0 & k & Hb0 & Hk & Hr)];
              [ exact (SHK a k0 INB0 INB0' ltac:(rewrite Hka; first [ (clear - Ha Hks; lia) | flia_k SEP ]) ltac:(first [ (clear - Ha HP0 HPB; lia) | flia_k SEP ]))
              | destruct (OWNL b0 k Hb0 Hk) as (HkL & INBk & INBk2 & APk & K0 & K1 & K2);
                exact (SHK a k INBk INBk2 Hr ltac:(first [ (clear - Hr K0 K1 K2; lia) | flia_k SEP ])) ]
            | intros b0 k Hb0 Hk; destruct (OWNL b0 k Hb0 Hk) as (HkL & INBk & INBk2 & APk & K0 & K1 & K2);
              pose proof (NZ k INBk) as NZk;
              exact (SHK (LibBlkMapA.ab3_addr k) k INBk INBk2 ltac:(first [ (clear - NZk; lia) | flia_k SEP ]) ltac:(first [ (clear - K0 K1 K2 NZk; lia) | flia_k SEP ])) ]
          | dv "KP" ]. }
         
        unfold GzSeekSAK.gz_seek_postAK. cbv beta iota.
        exists u0, u1, u2, a1f, a2f, a3f, v4, v5, v6, v7, u3, u4, u5, u6, F2, fc2, m5, LBL2.
        split; [reflexivity|].
        split.
        { 

          assert (NXE : call_preA (80 + ABase.AFREE_STACK) TICKS L RNG m2 st d1 LB LBL FK ra sp tp fc lo B
                        /\ GzCallA.gz_locale_pinA psegsAS LOCPS m2 tp).
          { first [ eapply GzDpostSeqA.gz_call_pre_nextA;
                      [ exact HL1 | exact N_SYS | exact N_ERRNO | exact P_APRES | exact P_XSYS | exact Z_ERRNO
                      | vm_compute; discriminate | vm_compute; discriminate
                      | exact Hpre | exact PIN | exact POST1 | intros a _ F0; exact F0
                      | clear - ED0 DEB; lia | exact X3 | exact D5 | exact D6
                      | rewrite D3; apply Z.le_refl | rewrite D3; exact X9 ]
                  | dv "NXE" ]. }
          destruct NXE as (PRE2E & _).
          assert (POST2E : call_postA (80 + ABase.AFREE_STACK) sp tp L RNG LB LBL FK
                             (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) lo m2 st2 d2 m5 LBL2 fc2 B RNG2).
          { first [
              apply (GzDpostSeqA.gz_call_post_seq_wfA psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS apresS sched_rep
                       sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS
                       atraces_okS aresv_okS aclientS W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH L1_64 W_SYS
                       W_ERRNO A_TRANS A_SHIFT C_APRES C_STKSH X_STKSH (80 + ABase.AFREE_STACK) ABase.AFREE_STACK TICKS L RNG
                       m2 st d1 LB LBL FK ra sp (Z_to_bv 64 (bv_unsigned sp + -80)) tp fc fc2 lo B m3 m4 m5
                       (GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d1) LBL) p g)
                       (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) st2 d2 LBL2 RNG2
                       [(p, p + 120)] [(p + 16, p + 148)] PRE2E);
              [ rewrite USP; clear; flia
              | rewrite USP; clear; flia
              | exact ED0
              | rewrite USP; Z.div_mod_to_equations; flia
              | exact MU3
              | exact WM3
              | constructor; [| constructor]; right; cbn [fst snd]; split;
                [ exists k0; split; [exact INB0 | rewrite Hka; clear - Hks; lia]
                | intros a Ha; unfold GzStateBlkA.gzfpA; left; clear - Ha; lia ]
              | exact CPE
              | exact MU5
              | exact WM5
              | constructor; [| constructor]; right; cbn [fst snd]; split;
                [ exists k0; split; [exact INB0' | rewrite Hka; clear - Hks; lia]
                | intros a Ha; unfold GzStateBlkA.gzfpA; left; clear - Ha; lia ]
              | exact MI5
              | destruct (stk_split psegsAS m5 lo (bv_unsigned sp + -80) (bv_unsigned sp) ST5 ltac:(flia)) as [_ S2s];
                rewrite USP; exact S2s
              | intros a XA; left; exact (XINC a XA)
              | intros a Ha XA; rewrite USP in Ha;
                exact (OFFX a ltac:(clear - Ha LOA LO80 SPHI ALO; lia) (XINC _ XA)) ]
            | dv "POST2E" ]. }
          assert (POST2D : call_postA DSTK sp tp L RNG LB LBL FK
                             (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) lo m2 st2 d2 m5 LBL2 fc2 B RNG2).
          { first [
              apply (GzDpostSeqA.gz_call_post_depthA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                       errno_addrA sys_fpA RATPA rt_cellsS glob_shzS aclientS C_APRES C_STKSH X_STKSH
                       DSTK (80 + ABase.AFREE_STACK) sp tp L RNG RNG2 LB LBL LBL2 FK
                       (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) lo B m2 m5 st2 d2 fc2);
              [ clear - ED0; lia
              | exact DEB
              | Z.div_mod_to_equations; flia
              | unfold GzCallA.GZA_PAGE in P9; flia
              | exact SPHI
              | exact X1
              | intros LT2; pose proof PRE2 as PRE2q;
                destruct PRE2q as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q13 & Q14 & _) _];
                unfold GzCallA.GZA_PAGE in P9;
                apply (GzDpostSeqA.shok_sub psegsAS m2 (bv_unsigned sp - DSTK) DSTK);
                [exact (conj Q13 Q14) | flia | flia | flia | flia]
              | exact POST2E
              | intros a Ha; unfold GzCallA.GZA_PAGE in P9; apply OFFX; flia ]
            | dv "POST2D" ]. }
          pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                        errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST
                        DSTK sp tp L RNG RNG RNG2 LB LBL LBL LBL2 FK (fun _ : Z => False)
                        (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) lo B m m2 m5
                        st st2 d1 d2 fc fc2 POST1 POST2D) as POST12.
          exact (GzDpostMonoA.gz_call_post_monoA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                   errno_addrA sys_fpA rt_cellsS glob_shzS A_MONO
                   DSTK sp tp L RNG LB LBL FK _ (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) lo m st2 d2 m5
                   LBL2 fc2 B RNG2 POST12 ltac:(intros a [F0|Ha]; [destruct F0 | exact Ha])). }
        split.
        { first [
            eapply (GzStateKeepA.gzrepA_rebuild_dropK gz_defrep gz_infrep m m5 _ _ p g (GzSeekM.gz_seek_copy g pos)
                      pa 0 ia oa _ st0 jk hw ef rs fn _ no ao pad1 pad2 zr1 zr2 FDK FIK Hrep (sk64p_copy_same_blocks g pos));
            [ exact HLq
            | exact (gzrestA_seek_copy0 gz_defrep gz_infrep m _ p g pa ma ia oa pos HMR Hrest)
            | exact (sk64p_ranges_copy g pos Hrg ltac:(unfold GzSeekM.GZ_OFF_MAX; clear - PR; lia))
            | exact Hbf | exact Hmd | exact LL1 | exact LL2 | exact LL3 | exact LL4 | exact WK | exact KP | exact Hc5 ]
          | dv "REP5" ]. }
        split.
        { first [
            split;
            [ rewrite (sk64p_copy_blks g pos);
              destruct (gz_msg g) as [|bm sm] eqn:Em;
              [ assert (EB : gz_blks (gz_reset_m g) = gz_blks g)
                  by (unfold gz_blks, gz_reset_m; cbv zeta; rewrite Em; cbn; reflexivity);
                rewrite EB; exact (proj1 HIH)
              | destruct (GzRewindPfA.gzrw_reset_blks_msgA g bm sm Em) as (E1 & E2);
                rewrite E2; pose proof (proj1 HIH) as ND; rewrite E1 in ND;
                exact (GzFreeListSA.NoDup_mid_dropS _ _ _ _ ND) ]
            | split;
              [ intros b0 H0; destruct (LEQ b0 H0) as (E0 & I0 & _);
                pose proof HIH as (_ & HIN & _); destruct (HIN b0 I0) as (k & Hk & _);
                exists k; split; [rewrite E0; exact Hk|];
                apply (LibBlkMapA.bmapA_In (DState.d_blocks d2) LBL2 b0); rewrite E0; exact Hk
              | intros b1 b2 k1 k2 H1 H2 Hk1 Hk2 Ef;
                destruct (LEQ b1 H1) as (E1 & I1 & _); destruct (LEQ b2 H2) as (E2 & I2 & _);
                rewrite E1 in Hk1; rewrite E2 in Hk2;
                pose proof HIH as (_ & _ & HINJ); exact (HINJ b1 b2 k1 k2 I1 I2 Hk1 Hk2 Ef) ] ]
          | dv "HIH5" ]. }
        split; [intros _; exact (GzSeekM.gz_rhinv_seek_copy g pos (Hrd HMR))|]. split.
        {
        intros HWm. exfalso. change (gz_mode g = GZ_WRITE) in HWm. rewrite HMR in HWm.
        unfold GZ_READ, GZ_WRITE in HWm. flia.
        }
        split.
        { apply (GzKeepTransA.gz_lkeep_transA AHEAPS (GzCallInstSA.gzc_aheap_id_eqA AI)
                   d d1 d2 LBL LBL LBL2 LB FK L RNG (ModelA.psa_m st) m3).
          - intros x e k _ _ Hk. exact (LibBlkMapA.bmapA_In _ _ _ _ Hk).
          - intros x e k _ H2 Hk. apply (LibBlkMapA.bmapA_In (DState.d_blocks d2) LBL2 x).
            apply (FR4d x k); [|exact Hk].
            intros Hin. assert (E : existsb (N.eqb x) (GzCloseCalleeSA.msg_freesA g) = true).
            { apply existsb_exists. exists x. split; [exact Hin | apply N.eqb_refl]. }
            rewrite (FR2d x), E in H2. discriminate.
          - exact P2.
          - rewrite D4. exact P2.
          - exact AH3.
          - intros x e Hx _. rewrite D4. exact Hx. }
        unfold GzReadSAW2.blk_mkeepA. intros b0 _ Hb. exact (proj1 (LEQ b0 Hb)).
  Qed.

   
  Theorem gzseek64_spec_sAK :
    @GzSeekSAK.gzseek64_spec_sAK_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA LOCPS rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep
      GZSEEK64_STACK_SA.
  Proof. exact (gzseek64_cases_sA gzsk_copy_ok_routeA). Qed.
End GzSk64PfA.
