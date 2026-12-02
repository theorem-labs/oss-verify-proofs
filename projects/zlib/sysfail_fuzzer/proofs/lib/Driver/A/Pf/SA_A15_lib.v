(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzBoundS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ArmReadLemA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

 
 
 
Lemma u8DA_stepsSA : forall d : DS, d_steps (snd (A_hsiteS.u8DA d)) = d_steps d.
Proof.
  intros d. unfold A_hsiteS.u8DA.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d <=? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d);
    reflexivity.
Qed.
Lemma choiceDA_stepsSA : forall n (d : DS), d_steps (snd (A_hsiteSA.choiceDA n d)) = d_steps d.
Proof.
  intros n d. unfold A_hsiteSA.choiceDA. pose proof (u8DA_stepsSA d) as S.
  destruct (A_hsiteS.u8DA d) as [b d1]. exact S.
Qed.
 
Lemma gz_bound_refileSA : forall (d : DS) (slot : N) (e1 e2 : handle DslZlibS.zobj) (steps : Z)
    (P : Z -> GzStateS.gzst -> Prop),
  (N.to_nat slot < length (d_h d))%nat -> (forall g, h_p e2 <> Some (ZO_gz g)) ->
  (forall i g, (i < 16)%N -> h_p (nthN i (set_nthN slot (d_h d) e1) h_empty) = Some (ZO_gz g) -> P steps g) ->
  forall i g, (i < 16)%N -> h_p (nthN i (set_nthN slot (d_h d) e2) h_empty) = Some (ZO_gz g) -> P steps g.
Proof.
  intros d slot e1 e2 steps P L NG H i g Hi Hg.
  rewrite set_nthN_set_nth, nthN_nth in Hg.
  destruct (Nat.eq_dec (N.to_nat i) (N.to_nat slot)) as [E|NE].
  - rewrite E, nth_set_nth_same in Hg by exact L. exfalso. exact (NG g Hg).
  - rewrite nth_set_nth_other in Hg by exact NE.
    apply (H i g Hi). rewrite set_nthN_set_nth, nthN_nth, nth_set_nth_other by exact NE. exact Hg.
Qed.
 
Lemma pws_nthSA : forall c j, nth j (pws c) 0 = snd (fst (nth j (mv_h c) (0, 0, 0))).
Proof.
  intros c j. unfold pws. change 0 with ((fun x : Z * Z * Z => snd (fst x)) (0, 0, 0)) at 1. rewrite map_nth. reflexivity.
Qed.

 
 
 
Lemma hstore_dinvSA : forall (d : DS) i kind (o' : DslZlibS.zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.
Lemma hstore_mf0SA : forall k (d0 d : DS) hs, ArmKitPA.mfSA k d0 d -> ArmKitPA.mfSA 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (ArmKitPA.mf_pcA _ _ _ F). pose proof (ArmKitPA.mf_feA _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
 
 
Lemma udigits_aux_lengthSA : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthSA : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lengthSA 23 (v / 10)). lia.
Qed.
Lemma sdecZ_lengthSA : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_lengthSA (- v)). pose proof (udecZ_lengthSA v). destruct (v <? 0); cbn [length]; lia. Qed.

Definition reset_lineSA (which wb rcx : Z) : list Z :=
  s"inf_reset which=" ++ udecZ which ++ s" wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rcx ++ nl.
Lemma reset_lineSA_len : forall w b r, 1 <= zlength (reset_lineSA w b r) <= 239.
Proof.
  intros w b r. unfold reset_lineSA, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (udecZ_lengthSA w) as L1. pose proof (sdecZ_lengthSA b) as L2. pose proof (sdecZ_lengthSA r) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (udecZ w). generalize dependent (sdecZ b). generalize dependent (sdecZ r). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma reset_lineSA_bytes : forall w b r, Forall (fun ch => 0 <= ch < 256) (reset_lineSA w b r).
Proof.
  intros w b r. unfold reset_lineSA, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma reset_lineSA_renders : forall which wb rc, 0 <= which < 2^32 -> -2^31 <= wb < 2^31 -> -2^31 <= rc < 2^31 ->
  renders ZF_inf_reset_which [PA_u which; PA_i wb; PA_i rc] (s"inf_reset which=" ++ udecZ which ++ s" wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.

Lemma mod64_mod32SA : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma arg_i_ofSA : forall i, -2^31 <= i < 2^31 -> A_nsiteS.arg_staticA (Z_to_bv 64 i) (PA_i i).
Proof. intros i R. split; [exact R|]. rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32SA. Qed.
Lemma arg_u_ofSA : forall u, 0 <= u < 2^32 -> A_nsiteS.arg_staticA (Z_to_bv 64 u) (PA_u u).
Proof.
  intros u R. split; [exact R|]. rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). rewrite mod64_mod32SA.
  apply Z.mod_small. lia.
Qed.

 
 
 
Definition nwbSA (b0 b1 : Z) : Z :=
  let base := 8 + b0 mod 8 in
  let md := b1 mod 5 in
  if md =? 0 then base else if md =? 1 then - base else if md =? 2 then base + 16 else if md =? 3 then base + 32 else 0.
Lemma nwbSA_of : forall b0 b1, 0 <= b0 -> 0 <= b1 ->
  nwbSA b0 b1 = ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N b0 mod 8)) (Z.to_N b1 mod 5)%N.
Proof.
  intros b0 b1 H0 H1. unfold nwbSA, ZArmsGen.iwb_of.
  rewrite N2Z.inj_mod, Z2N.id by lia. change (Z.of_N 8) with 8.
  replace (Z.to_N b1 mod 5)%N with (Z.to_N (b1 mod 5)) by (rewrite Z2N.inj_mod by lia; reflexivity).
  pose proof (Z.mod_pos_bound b1 5 ltac:(lia)) as R.
  assert (C : b1 mod 5 = 0 \/ b1 mod 5 = 1 \/ b1 mod 5 = 2 \/ b1 mod 5 = 3 \/ b1 mod 5 = 4) by lia.
  destruct C as [E|[E|[E|[E|E]]]]; rewrite E; cbn; reflexivity.
Qed.
Lemma nwbSA_range : forall b0 b1, 0 <= b0 -> -15 <= nwbSA b0 b1 <= 47.
Proof.
  intros b0 b1 H0. unfold nwbSA. pose proof (Z.mod_pos_bound b0 8 ltac:(lia)).
  destruct (b1 mod 5 =? 0); [lia|]. destruct (b1 mod 5 =? 1); [lia|]. destruct (b1 mod 5 =? 2); [lia|].
  destruct (b1 mod 5 =? 3); lia.
Qed.

 


 
 
Lemma stk_store_cellSA : forall m m' lo hi A cs W,
  stk psegsAS m lo hi -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi ->
  munch W m m' -> wmono psegsAS m m' -> disjoint_from W lo (A - lo) ->
  disjoint_from W (A + Z.of_nat (cells_size cs)) (hi - (A + Z.of_nat (cells_size cs))) ->
  rw_cells psegsAS m' A cs -> stk psegsAS m' lo hi.
Proof.
  intros m m' lo hi A cs W ST L H MU WM D1 D2 RW.
  destruct (stk_split psegsAS m lo A hi ST ltac:(lia)) as [S1 S2].
  destruct (stk_split psegsAS m A (A + Z.of_nat (cells_size cs)) hi S2 ltac:(lia)) as [_ S3].
  eapply stk_merge; [eapply stk_transport_disjoint; [exact S1| exact MU| exact WM| exact D1]| | lia].
  eapply stk_merge; [apply stk_of_rw_cells; exact RW| eapply stk_transport_disjoint; [exact S3| exact MU| exact WM| exact D2]| lia].
Qed.



Lemma dframeA_hn_openSA : forall F FB lo mid sv m,
  dframeA F FB lo mid sv m ->
  rw_cells psegsAS m (ac_s1 F) [CB 88 lo; C8 (wz FB); C8 (wz FB); CB 8 (firstn 8 mid)]
  /\ rw_cells psegsAS m (ac_s1 F + 112) [CB 8 (skipn 8 mid)]
  /\ rw_cells psegsAS m (ac_s1 F + 120) (map C8 sv).
Proof.
  intros F FB lo mid sv m D. unfold dframeA in D.
  change (CB 88 lo :: C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 sv)
    with (([CB 88 lo; C8 (wz FB); C8 (wz FB)] ++ [CB 16 mid]) ++ map C8 sv) in D.
  apply (proj1 (Startup_kit.rw_cells_app psegsAS m (ac_s1 F) _ _)) in D. destruct D as (D1 & D3).
  apply (proj1 (Startup_kit.rw_cells_app psegsAS m (ac_s1 F) _ _)) in D1. destruct D1 as (D0 & D2).
  change (Z.of_nat (cells_size ([CB 88 lo; C8 (wz FB); C8 (wz FB)] ++ [CB 16 mid]))) with 120 in D3.
  change (Z.of_nat (cells_size [CB 88 lo; C8 (wz FB); C8 (wz FB)])) with 104 in D2.
  assert (LM : length mid = 16%nat) by (pose proof D2 as [[WF _] _]; clear - WF; cbn [cells_wf cell_wf] in WF; tauto).
  assert (D2' : rw_cells psegsAS m (ac_s1 F + 104) ([CB 8 (firstn 8 mid)] ++ [CB 8 (skipn 8 mid)])).
  { eapply (rw_cells_recast psegsAS); [exact D2| | cbn [cells_bytes cbytes app]; rewrite !app_nil_r, firstn_skipn; reflexivity
                                     | reflexivity].
    cbn [app cells_wf cell_wf]. rewrite length_firstn, length_skipn, LM. repeat split. }
  apply (proj1 (Startup_kit.rw_cells_app psegsAS m (ac_s1 F + 104) _ _)) in D2'. destruct D2' as (E1 & E2).
  change (Z.of_nat (cells_size [CB 8 (firstn 8 mid)])) with 8 in E2.
  replace (ac_s1 F + 104 + 8) with (ac_s1 F + 112) in E2 by lia.
  split; [| split; [exact E2| exact D3]].
  change [CB 88 lo; C8 (wz FB); C8 (wz FB); CB 8 (firstn 8 mid)]
    with ([CB 88 lo; C8 (wz FB); C8 (wz FB)] ++ [CB 8 (firstn 8 mid)]).
  apply (proj2 (Startup_kit.rw_cells_app psegsAS m (ac_s1 F) _ _)). split; [exact D0|].
  change (Z.of_nat (cells_size [CB 88 lo; C8 (wz FB); C8 (wz FB)])) with 104. exact E1.
Qed.

 
Lemma dframeA_hn_closeSA : forall F FB lo lo8 w sv m,
  rw_cells psegsAS m (ac_s1 F) [CB 88 lo; C8 (wz FB); C8 (wz FB); CB 8 lo8] ->
  rw_cells psegsAS m (ac_s1 F + 112) [C8 w] ->
  rw_cells psegsAS m (ac_s1 F + 120) (map C8 sv) ->
  dframeA F FB lo (lo8 ++ Mem.le8 w) sv m.
Proof.
  intros F FB lo lo8 w sv m D0 E2 D3. unfold dframeA.
  assert (L8 : length lo8 = 8%nat) by (pose proof D0 as [[WF _] _]; clear - WF; cbn [cells_wf cell_wf] in WF; tauto).
  change [CB 88 lo; C8 (wz FB); C8 (wz FB); CB 8 lo8] with ([CB 88 lo; C8 (wz FB); C8 (wz FB)] ++ [CB 8 lo8]) in D0.
  apply (proj1 (Startup_kit.rw_cells_app psegsAS m (ac_s1 F) _ _)) in D0. destruct D0 as (D0 & E1).
  change (Z.of_nat (cells_size [CB 88 lo; C8 (wz FB); C8 (wz FB)])) with 104 in E1.
  assert (E12 : rw_cells psegsAS m (ac_s1 F + 104) ([CB 8 lo8] ++ [C8 w])).
  { apply (proj2 (Startup_kit.rw_cells_app psegsAS m (ac_s1 F + 104) _ _)). split; [exact E1|].
    change (Z.of_nat (cells_size [CB 8 lo8])) with 8. replace (ac_s1 F + 104 + 8) with (ac_s1 F + 112) by lia. exact E2. }
  assert (D2 : rw_cells psegsAS m (ac_s1 F + 104) [CB 16 (lo8 ++ Mem.le8 w)]).
  { eapply (rw_cells_recast psegsAS); [exact E12| | cbn [cells_bytes cbytes app]; rewrite !app_nil_r; reflexivity| reflexivity].
    cbn [cells_wf cell_wf]. rewrite length_app, Mem.length_le8, L8. repeat split. }
  change (CB 88 lo :: C8 (wz FB) :: C8 (wz FB) :: CB 16 (lo8 ++ Mem.le8 w) :: map C8 sv)
    with (([CB 88 lo; C8 (wz FB); C8 (wz FB)] ++ [CB 16 (lo8 ++ Mem.le8 w)]) ++ map C8 sv).
  apply (proj2 (Startup_kit.rw_cells_app psegsAS m (ac_s1 F) _ _)). split.
  - apply (proj2 (Startup_kit.rw_cells_app psegsAS m (ac_s1 F) _ _)). split; [exact D0|].
    change (Z.of_nat (cells_size [CB 88 lo; C8 (wz FB); C8 (wz FB)])) with 104. exact D2.
  - change (Z.of_nat (cells_size ([CB 88 lo; C8 (wz FB); C8 (wz FB)] ++ [CB 16 (lo8 ++ Mem.le8 w)]))) with 120. exact D3.
Qed.

 


 
Section PreSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Lemma u8_pre_ofSA : forall F RNG (d : DS) s m c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c ->
    vmc_wf c /\ u8_pre (V_A F) c (to_bytes (d_prog d)) /\ 0 < ac_pay F
    /\ ac_pay F + Z.of_nat (length (d_prog d)) <= ATOP.
  Proof.
    intros F RNG d s m c AOK MC.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (AR : 0 <= mv_arena c < 2^64).
    { clear - CH HP AH. revert CH. generalize (d_arena d) as ar. intros ar CH.
      destruct ar as [|[b t] ar]; destruct LA as [|[[b' A0] sz] LA']; cbn in CH; try contradiction; [lia|].
      destruct CH as (_ & _ & -> & A0P & _ & _).
      assert (INA : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap b') A0 sz)
                       (map to_ablock (ac_lb F ++ ((b', A0, sz) :: LA') ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (b', A0, sz). split; [reflexivity|]. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INA) as (_ & BS & BB). cbn in BS, BB. lia. }
    assert (SL : length (mv_scratch c) = 64%nat) by exact (proj1 (VAT_lengthsA _ _ _ V)).
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m (ac_buf F) HP HbL) as (BK & B1 & B2).
    pose proof (V_apart_blk AI F 0 RNG s LA LBL m HP AOK (ac_buf F) HbL) as VBUF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in BK.
    pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_cfg_len _ WF) as CLEN. pose proof (vw_cur _ WF) as CUR.
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF); try exact AR; try exact SL; unfold Prelim.zlength in *; lia. }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    unfold Prelim.zlength in CUR, PLEN, CLEN, IB2, IB3, E2.
    assert (PPOS : 0 < ac_pay F) by (clear - BK IB1 IB2; lia).
    split; [exact WFC|].
    split; [| split; [exact PPOS| clear - IB3 B2; lia]].
    unfold u8_pre. rewrite E1, E2, E3, E5.
    split; [exact WFC|].
    split; [unfold V_A, SA_V_OFF; clear - FR32; Z.div_mod_to_equations; lia|].
    split; [clear - VIM; lia|].
    split; [unfold VSIZE, SA_V_SIZE in *; clear - VAB AB47; lia|].
    split; [unfold to_bytes; rewrite length_map; reflexivity|].
    split; [lia|]. split; [lia|]. split; [exact PPOS|].
    unfold VSIZE, SA_V_SIZE in *. clear - VBUF IB1 IB2 IB3. lia.
  Qed.
End PreSA.

 


 
Definition arm_vctxSA (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (v : vmc) (payload : list byte)
    (m : mem) : Prop :=
  AddrAS.img_hi <= V_A F /\ V_A F + VSIZE <= 2^64 /\ V_A F mod 8 = 0
  /\ VAT psegsAS m (V_A F) v /\ vmc_wf v /\ mem_inv psegsAS m /\ ExecF.rng RNG (V_A F) VSIZE
  /\ u8ro psegsAS m (mv_prog v) payload /\ Z.of_nat (length payload) = mv_prog_len v
  /\ mv_pc v <= mv_frame_end v /\ mv_frame_end v <= mv_prog_len v
  /\ shz psegsAS m (mv_prog v) (mv_prog_len v) /\ amem_rng (mv_prog v) (mv_prog_len v)
  /\ ExecF.rng RNG (mv_prog v) (mv_prog_len v)
  /\ ExecF.rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v)))
  /\ (mv_prog v + mv_prog_len v <= V_A F \/ V_A F + VSIZE <= mv_prog v)
  /\ shz0 psegsAS m (V_A F) VSIZE /\ ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))
  /\ amem_rng (V_A F) VSIZE /\ shbase_ok psegsAS m
  /\ 0 < mv_prog v /\ mv_prog v + mv_prog_len v <= ac_lo F
  /\ u8_pre (V_A F) v payload.

Section ArmVctxSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Lemma arm_vop_ctx_ofSA : forall F FB RNG (d : DS) s m c,
    actx_okA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> 0 < Z.of_nat (length (d_prog d)) ->
    arm_vctxSA F RNG c (to_bytes (d_prog d)) m /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d.
  Proof.
    intros F FB RNG d s m c AOK BK FP MC LP.
    assert (ASITE : actx_siteA (arm_ctxA F FB)) by exact (actx_site_pushA F FB AOK BK).
    destruct (u8_pre_ofSA librep hp AI (arm_ctxA F FB) RNG d s m c ASITE MC) as (WFC & U8 & PPOS & PTOP).
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & CNT & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & SMF3 & UZ2 & UZ1 & RV & VIM & VAB & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold arm_vctxSA, V_A in *.
    cbn [arm_ctxA push_fkA ac_sp ac_s1 ac_fr ac_gp ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L] in *.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN.
    pose proof U8 as (_ & _ & _ & _ & _ & _ & _ & _ & SEP).
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                   /\ ExecF.rng RNG Ab nb
                   /\ ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad Ab)
                                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (nb + 7))
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock_shadow m Ab nb).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pb) Ab nb)
                       (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ds_fkblkA FB :: ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH)
        as (NB & (ABK & N0 & ATP & AL16) & BRNG & BSRNG & ASH & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj AL16 (conj BRNG (conj BSRNG ASH))))))). }
    destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & AL16 & BRNG & BSRNG & ASH).
    rewrite EAb in IB1, IB3. rewrite Enb in IB3.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in ABK.
    unfold Prelim.zlength in CUR, PLEN, IB2, IB3, E2.
    assert (PB : u8ro psegsAS m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    assert (SZP : shz psegsAS m (mv_prog c) (mv_prog_len c)).
    { rewrite E1, E2. eapply (ShzHeapA.shz_of_ablock_any psegsAS m Ab nb).
      1: exact ASH. 1: lia. 1: lia. 1: clear - AL16; Z.div_mod_to_equations; lia. 1: lia. 1: lia. 1: lia. }
    assert (BSR : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BSRNG|].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.nshz_val by lia.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (AMP : amem_rng (mv_prog c) (mv_prog_len c)).
    { unfold amem_rng, SHB, HIGHMEM_LO. rewrite E1, E2. clear - ABK IB1 IB2 IB3 AH. lia. }
    assert (RP : ExecF.rng RNG (mv_prog c) (mv_prog_len c)).
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BRNG| clear - IB1 IB2 IB3; lia]. }
    split; [| split; [exact REL| exact WF]].
    split; [exact VIM|]. split; [unfold VSIZE, SA_V_SIZE in *; lia|].
    split; [unfold SA_V_OFF; clear - FR32; Z.div_mod_to_equations; lia|].
    split; [exact V|]. split; [exact WFC|]. split; [exact MEMI|]. split; [exact FP6|].
    split; [exact PB|]. split; [rewrite E2; unfold to_bytes; rewrite length_map; reflexivity|].
    split; [rewrite E3, E5; lia|]. split; [rewrite E5, E2; lia|].
    split; [exact SZP|]. split; [exact AMP|]. split; [exact RP|]. split; [exact BSR|].
    split; [exact SEP|]. split; [exact SHZV|]. split; [exact FP7|]. split; [exact RV|].
    split; [exact (proj1 RTC)|].
    split; [rewrite E1; exact PPOS|].
    split; [rewrite E1, E2; clear - IB3 ATP ALO; lia|].
    exact U8.
  Qed.
End ArmVctxSA.
