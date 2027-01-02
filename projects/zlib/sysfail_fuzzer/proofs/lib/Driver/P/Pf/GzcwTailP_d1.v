(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS GzCloseM GzCloseCalleeS GzCloseCalleeAt
  LibBlkMap GzCloseWCalleeS GzWriteRun GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface Deflate DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzCloseS GzOpenS GzDpostSeqP ZliftSKitP GzZrC0 GzZrC1
  GzZrC9a GzKeepSeqP GzBmapLawsInstP GzRepsC GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzRpresLawsP PA_minv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzCloseKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzcwSeqP_d1 GzcwInvP_d1 GzcwTailStmtP_d4.
Import ListNotations.
Open Scope Z_scope.

Local Ltac to_evtP :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK0 := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Abbreviation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).

 
Lemma bmap_injC : forall bl LBL x y k, List.NoDup (map blk_id LBL) ->
  LibBlkMap.bmap bl LBL x = Some k -> LibBlkMap.bmap bl LBL y = Some k -> x = y.
Proof.
  induction bl as [|[b e] bl IH]; intros [|k0 LBL] x y k ND Hx Hy; cbn in Hx, Hy; try discriminate.
  cbn [map] in ND. inversion ND as [|? ? NI ND']; subst.
  destruct (N.eqb_spec b x) as [Ebx|Nbx]; destruct (N.eqb_spec b y) as [Eby|Nby].
  - congruence.
  - injection Hx as <-. exfalso. apply NI. apply in_map. exact (LibBlkMap.bmap_In _ _ _ _ Hy).
  - injection Hy as <-. exfalso. apply NI. apply in_map. exact (LibBlkMap.bmap_In _ _ _ _ Hx).
  - exact (IH LBL x y k ND' Hx Hy).
Qed.

Lemma lookup_bmap : forall bl LBL x e, LibBlkMap.lbl_rel bl LBL -> ZHooksD.blk_lookup x bl = Some e ->
  exists k, LibBlkMap.bmap bl LBL x = Some k /\ blk_id k = fst e.
Proof.
  induction bl as [|[b [q n]] bl IH]; intros [|k0 LBL] x e LR Hx; cbn in LR, Hx |- *; try contradiction; try discriminate.
  destruct LR as (Eid & _ & LR').
  destruct (N.eqb b x) eqn:Ebx.
  - injection Hx as <-. exists k0. split; [reflexivity| exact Eid].
  - exact (IH LBL x e LR' Hx).
Qed.

 
Lemma oldkeep_of_freed : forall (d d' : DS) (F : list N),
  (forall x, ZHooksD.blk_lookup x (DState.d_blocks d')
             = if existsb (N.eqb x) F then None else ZHooksD.blk_lookup x (DState.d_blocks d)) ->
  GzKeepSeqP.gz_oldkeep d d'.
Proof.
  intros d d' F LK x e _ Hx. rewrite LK in Hx. destruct (existsb (N.eqb x) F); [discriminate Hx| exact Hx].
Qed.

Lemma lkeep_of_freed : forall (d d' : DS) (LBL LBL' : list block) (F : list N), List.NoDup (map blk_id LBL) ->
  (forall x, ZHooksD.blk_lookup x (DState.d_blocks d')
             = if existsb (N.eqb x) F then None else ZHooksD.blk_lookup x (DState.d_blocks d)) ->
  (forall k, In k LBL -> (forall b, In b F -> Lof d LBL b <> Some k) -> In k LBL') ->
  GzCallP.gz_lkeep GzCallConcP.gzc_bmap d d' LBL LBL'.
Proof.
  intros d d' LBL LBL' F ND LK LS x e k Hd Hd' Hm.
  apply LS; [exact (LibBlkMap.bmap_In _ _ _ _ Hm)|].
  intros b Hb Hb'. pose proof (bmap_injC _ _ _ _ _ ND Hb' Hm) as E. subst b.
  rewrite LK in Hd'.
  assert (Ex : existsb (N.eqb x) F = true) by (apply existsb_exists; exists x; split; [exact Hb| apply N.eqb_refl]).
  rewrite Ex in Hd'. discriminate Hd'.
Qed.

Lemma bkeep_of_freed : forall (d d' : DS) (LBL : list block) (F : list N) (X : Z -> Prop),
  LibBlkMap.lbl_rel (DState.d_blocks d) LBL -> List.NoDup (map blk_id LBL) ->
  (forall x, ZHooksD.blk_lookup x (DState.d_blocks d')
             = if existsb (N.eqb x) F then None else ZHooksD.blk_lookup x (DState.d_blocks d)) ->
  (forall b k, In b F -> Lof d LBL b = Some k -> forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a) ->
  GzCallP.gz_bkeep d d' LBL X.
Proof.
  intros d d' LBL F X LR ND LK FX x e Hd.
  rewrite LK. destruct (existsb (N.eqb x) F) eqn:Ex; [right| left; exact Hd].
  intros k Hk Eid a Ha.
  apply existsb_exists in Ex. destruct Ex as (y & Hy & Ey). apply N.eqb_eq in Ey. subst y.
  destruct (lookup_bmap _ _ _ _ LR Hd) as (k' & Hk' & Eid').
  assert (Ek : k = k').
  { apply (PA_minv.nodup_map_inj blk_id LBL k k' ND Hk (LibBlkMap.bmap_In _ _ _ _ Hk')). congruence. }
  subst k'. exact (FX x k Hy Hk' a Ha).
Qed.

 
Lemma lc_stepW : forall (d : DS) (LBL0 LBL LBL' : list block) (F : list N) (L : N -> option block) (blks : list N),
  (forall k, In k LBL -> (forall b, In b F -> Lof d LBL b <> Some k) -> In k LBL') ->
  (forall b k, In b F -> Lof d LBL b = Some k -> In k LBL0 -> exists b0, In b0 blks /\ L b0 = Some k) ->
  (forall k, In k LBL0 -> In k LBL \/ exists b, In b blks /\ L b = Some k) ->
  forall k, In k LBL0 -> In k LBL' \/ exists b, In b blks /\ L b = Some k.
Proof.
  intros d LBL0 LBL LBL' F L blks LS IMG LC k Hk.
  destruct (LC k Hk) as [Ik | EX]; [| right; exact EX].
  assert (DEC : forall b, {Lof d LBL b = Some k} + {~ Lof d LBL b = Some k}).
  { intros b. destruct (Lof d LBL b) as [k'|].
    - destruct (blk_eq_dec k' k) as [<-|NE]; [left; reflexivity| right; intros H; injection H; exact NE].
    - right; discriminate. }
  destruct (Stdlib.Lists.List.Exists_dec _ F DEC) as [EX|NEX].
  - apply Stdlib.Lists.List.Exists_exists in EX. destruct EX as (b & Hb & Lb). right. exact (IMG b k Hb Lb Hk).
  - left. apply (LS k Ik). intros b Hb Lb. apply NEX. apply Stdlib.Lists.List.Exists_exists. exists b. split; assumption.
Qed.

 
Lemma rw_cells_at : forall (segs : list Segment) (m : mem) (A : Z) (pre mid post : list cell) (A' : Z),
  rw_cells segs m A (pre ++ mid ++ post) -> A' = A + Z.of_nat (cells_size pre) -> rw_cells segs m A' mid.
Proof.
  intros segs m A pre mid post A' [[Hwf Hb] Hw] ->.
  apply cells_wf_app in Hwf. destruct Hwf as [H1 H23]. apply cells_wf_app in H23. destruct H23 as [H2 _].
  rewrite !cells_bytes_app in Hb. apply Mem.bytes_at_app in Hb. destruct Hb as [_ Hb].
  apply Mem.bytes_at_app in Hb. destruct Hb as [Hb _].
  rewrite (cells_bytes_length pre H1) in Hb.
  split; [split; [exact H2| exact Hb]|].
  eapply InitMem.wr_at_sub; [exact Hw| lia|]. rewrite !cells_size_app. lia.
Qed.

Lemma bmap_lookup : forall bl LBL x k, LibBlkMap.bmap bl LBL x = Some k -> ZHooksD.blk_lookup x bl <> None.
Proof.
  induction bl as [|[b e] bl IH]; intros [|k0 LBL] x k Hx; cbn in Hx |- *; try discriminate.
  destruct (N.eqb b x); [discriminate| exact (IH LBL x k Hx)].
Qed.

Lemma lof_freed_none : forall (d' : DS) (d : DS) (LBL' : list block) (F : list N) (b : N) (k : block),
  (forall x, ZHooksD.blk_lookup x (DState.d_blocks d')
             = if existsb (N.eqb x) F then None else ZHooksD.blk_lookup x (DState.d_blocks d)) ->
  In b F -> Lof d' LBL' b = Some k -> False.
Proof.
  intros d' d LBL' F b k LK Hb Hk. apply (bmap_lookup _ _ _ _ Hk). rewrite LK.
  replace (existsb (N.eqb b) F) with true; [reflexivity|].
  symmetry. apply existsb_exists. exists b. split; [exact Hb| apply N.eqb_refl].
Qed.

Lemma lof_back : forall (d d' : DS) (LBL LBL' : list block) (F : list N) (b : N) (k : block),
  LibBlkMap.lbl_rel (DState.d_blocks d) LBL ->
  (forall x, ZHooksD.blk_lookup x (DState.d_blocks d')
             = if existsb (N.eqb x) F then None else ZHooksD.blk_lookup x (DState.d_blocks d)) ->
  (forall x k, ~ In x F -> Lof d LBL x = Some k -> Lof d' LBL' x = Some k) ->
  ~ In b F -> Lof d' LBL' b = Some k -> Lof d LBL b = Some k.
Proof.
  intros d d' LBL LBL' F b k LR LK BK Nb Hk.
  pose proof (bmap_lookup _ _ _ _ Hk) as Hl. rewrite LK, (existsb_notin _ _ Nb) in Hl.
  destruct (ZHooksD.blk_lookup b (DState.d_blocks d)) as [e|] eqn:He; [| contradiction].
  destruct (lookup_bmap _ _ _ _ LR He) as (k0 & Hk0 & _).
  rewrite (BK b k0 Nb Hk0) in Hk. injection Hk as <-. exact Hk0.
Qed.

Lemma nodup_list : forall (l : list N), NoDup l -> List.NoDup l.
Proof.
  induction l as [|x l IH]; intros H; [constructor|].
  constructor; [exact (nodup_cons_notin _ _ H)| apply IH; inversion H; assumption].
Qed.

 
Definition oblog (o : option N) : list ZHooksD.zev := match o with Some b => [ZHooksD.ZF b] | None => [] end.
Definition dendlog (ds : DeflateState.deflate_state) : list ZHooksD.zev :=
  ZHooksD.ZF (DeflateState.ds_self_blk ds) :: oblog (DeflateState.ds_window_blk ds) ++ oblog (DeflateState.ds_prev_blk ds)
  ++ oblog (DeflateState.ds_head_blk ds) ++ oblog (DeflateState.ds_pending_buf_blk ds).

Section RunsD.
  Variables (t sc : Z) (cf : list Z) (sy : SysState.sysS) (e : Z) (l : list ZHooksD.zev).
  Lemma run_free : forall b, ZHooksS.gh_free HK0 b (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (tt, ZHooksS.mkGS t sc cf sy e ([ZHooksD.ZF b] ++ l)).
  Proof using. intros b. reflexivity. Qed.
  Lemma run_dend : forall z ds, Deflate.deflateStateCheck ds = false ->
    GzCloseM.gzc_strm_end HK0 (GzDef z ds) (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (tt, ZHooksS.mkGS t sc cf sy e (dendlog ds ++ l)).
  Proof using.
    intros z ds DSC.
    unfold GzCloseM.gzc_strm_end, Deflate.deflateEnd_m, Deflate.deflateEnd_core, Deflate.try_free, dendlog, oblog.
    rewrite DSC.
    destruct (DeflateState.ds_pending_buf_blk ds), (DeflateState.ds_head_blk ds), (DeflateState.ds_prev_blk ds),
      (DeflateState.ds_window_blk ds); reflexivity.
  Qed.
  Lemma run_eo : forall z ds bo so, Deflate.deflateStateCheck ds = false ->
    ZIface.sbind (GzCloseM.gzc_strm_end HK0 (GzDef z ds)) (fun _ => GzCloseM.gzc_free_buf HK0 (Some (bo, so)))
      (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (tt, ZHooksS.mkGS t sc cf sy e ((ZHooksD.ZF bo :: dendlog ds) ++ l)).
  Proof using.
    intros z ds bo so DSC.
    unfold GzCloseM.gzc_strm_end, GzCloseM.gzc_free_buf, Deflate.deflateEnd_m, Deflate.deflateEnd_core,
      Deflate.try_free, dendlog, oblog.
    rewrite DSC.
    destruct (DeflateState.ds_pending_buf_blk ds), (DeflateState.ds_head_blk ds), (DeflateState.ds_prev_blk ds),
      (DeflateState.ds_window_blk ds); reflexivity.
  Qed.
  Lemma run_sb : forall z ds bo so bi si, Deflate.deflateStateCheck ds = false ->
    ZIface.sbind (ZIface.sbind (GzCloseM.gzc_strm_end HK0 (GzDef z ds)) (fun _ => GzCloseM.gzc_free_buf HK0 (Some (bo, so))))
      (fun _ => GzCloseM.gzc_free_buf HK0 (Some (bi, si))) (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (tt, ZHooksS.mkGS t sc cf sy e ((ZHooksD.ZF bi :: ZHooksD.ZF bo :: dendlog ds) ++ l)).
  Proof using.
    intros z ds bo so bi si DSC.
    unfold GzCloseM.gzc_strm_end, GzCloseM.gzc_free_buf, Deflate.deflateEnd_m, Deflate.deflateEnd_core,
      Deflate.try_free, dendlog, oblog.
    rewrite DSC.
    destruct (DeflateState.ds_pending_buf_blk ds), (DeflateState.ds_head_blk ds), (DeflateState.ds_prev_blk ds),
      (DeflateState.ds_window_blk ds); reflexivity.
  Qed.
End RunsD.


 
Definition cwt_res (r ret1 : Z) : Z := if r =? -1 then -1 else ret1.
Definition cwt_k7 (ret1 : Z) (g : gzst) (r : Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (ZHooksS.gh_free hk (gz_self g)) (fun _ => ZIface.sret (cwt_res r ret1)).
Definition cwt_k5 (ret1 : Z) (g : gzst) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (ZHooksS.gh_close hk (gz_fd g)) (fun r => cwt_k7 ret1 g r hk).
Definition cwt_k4 (ret1 : Z) (g : gzst) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (ZHooksS.gh_free hk (gz_path_blk g)) (fun _ => cwt_k5 ret1 g hk).

Lemma cw_k3_eq : forall ret1 g,
  (fun hk : GH => GzcwSeqP_d1.cw_k3 ret1 g hk)
  = (fun hk : GH => ZIface.sbind (GzErrorS.gz_msg_free_h hk g) (fun _ => cwt_k4 ret1 g hk)).
Proof. reflexivity. Qed.

 
Lemma alu_w : forall r ret1, (r = 0 \/ r = -1) ->
  Z_to_bv 64 (Z.lor (Z.land (bv_swrap 32 (Z.b2z (Z.land r 18446744073709551615 <? 18446744073709551615) + -1))
                       18446744073709551615) (Z.land ret1 18446744073709551615))
  = Z_to_bv 64 (cwt_res r ret1).
Proof.
  intros r ret1 [-> | ->]; unfold cwt_res.
  - change (Z.land (bv_swrap 32 (Z.b2z (Z.land 0 18446744073709551615 <? 18446744073709551615) + -1)) 18446744073709551615)
      with 0.
    rewrite Z.lor_0_l. exact (Z_to_bv_land64 ret1).
  - change (Z.land (bv_swrap 32 (Z.b2z (Z.land (-1) 18446744073709551615 <? 18446744073709551615) + -1)) 18446744073709551615)
      with 18446744073709551615.
    assert (E : Z.lor 18446744073709551615 (Z.land ret1 18446744073709551615) = 18446744073709551615).
    { change 18446744073709551615 with (Z.ones 64). apply Z.bits_inj'. intros n Hn. rewrite Z.lor_spec, Z.land_spec.
      destruct (Z.lt_ge_cases n 64) as [L|L].
      - rewrite Z.ones_spec_low by lia. reflexivity.
      - rewrite !Z.ones_spec_high by lia. rewrite andb_false_r. reflexivity. }
    rewrite E. cbn [Z.eqb Pos.eqb]. rewrite <- (Z_to_bv_land64 (-1)). reflexivity.
Qed.

Section RunsW.
  Variables (t sc : Z) (cf : list Z) (sy : SysState.sysS) (e : Z) (l : list ZHooksD.zev).
  Variables (g : gzst) (ret1 r e' : Z) (sy' : SysState.sysS).
  Hypothesis SC : SysState.sys_close sy e (gz_fd g) = (r, e', sy').
  Lemma runw_k7 : forall r0, cwt_k7 ret1 g r0 HK0 (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (cwt_res r0 ret1, ZHooksS.mkGS t sc cf sy e ([ZHooksD.ZF (gz_self g)] ++ l)).
  Proof using. intros r0. reflexivity. Qed.
  Lemma runw_k5 : cwt_k5 ret1 g HK0 (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (cwt_res r ret1, ZHooksS.mkGS t sc cf sy' e' ([ZHooksD.ZF (gz_self g)] ++ l)).
  Proof using SC. unfold cwt_k5, cwt_k7. cbn -[SysState.sys_close]. unfold ZHooksS.sys_step. rewrite SC. reflexivity. Qed.
  Lemma runw_k4 : cwt_k4 ret1 g HK0 (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (cwt_res r ret1, ZHooksS.mkGS t sc cf sy' e' ([ZHooksD.ZF (gz_self g); ZHooksD.ZF (gz_path_blk g)] ++ l)).
  Proof using SC. unfold cwt_k4, cwt_k5, cwt_k7. cbn -[SysState.sys_close]. unfold ZHooksS.sys_step. rewrite SC. reflexivity. Qed.
  Lemma runw_k3 : GzcwSeqP_d1.cw_k3 ret1 g HK0 (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (cwt_res r ret1, ZHooksS.mkGS t sc cf sy' e'
                   (([ZHooksD.ZF (gz_self g); ZHooksD.ZF (gz_path_blk g)] ++ msglog g) ++ l)).
  Proof using SC.
    unfold GzcwSeqP_d1.cw_k3, GzErrorS.gz_msg_free_h, msglog, cwt_res.
    destruct (gz_msg_freed g); cbn -[SysState.sys_close]; unfold ZHooksS.sys_step; rewrite SC; reflexivity.
  Qed.
End RunsW.

Section GzcwTailProof.
  Context {rc : runConstT}.
  Variables (FREE_STACK_P GZERROR_STACK_P Tg : Z).
  Hypothesis HDFR : 0 <= FREE_STACK_P /\ FREE_STACK_P + 32 <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis HDGE : 0 <= GZERROR_STACK_P /\ GZERROR_STACK_P + 32 <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis HFREE : @GzCloseCalleeS.free_spec_zS_stmt rc PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
    GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
    GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap AddrPS.f_free FREE_STACK_P.
  Hypothesis HGERR : @GzCloseCalleeAt.gz_error_null_spec_zS_stmt_at rc PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
    GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
    GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap AddrPS.f_gz_error
    GZERROR_STACK_P (fun p => 0 < p) Tg.
  Hypothesis HCLOSE : TrampSysStmtS.tramp_sys_close_stmtS.
  Variable DEND_STACK_P : Z.
  Hypothesis HDDE : 0 <= DEND_STACK_P /\ DEND_STACK_P + 32 <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis HDEND : @GzCloseWCalleeS.dend_gz_spec_zS_stmt rc PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
    GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
    GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap GzRepsC.gz_defrepC
    AddrPS.f_deflateEnd DEND_STACK_P.

   
  #[local] Abbreviation keep_blkC := (GzCloseKitP.keep_blk GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
    GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
    GzCallConcP.gzc_RATP GzCallConcP.gzc_rpres_blk GzCallConcP.gzc_heap_apart_xsys).

  #[local] Abbreviation tsys_cpostC := (GzCloseKitP.tsys_cpost GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
    GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
    GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rheap_below GzCallConcP.gzc_sched_frame
    GzCallConcP.gzc_sched_below GzCallConcP.gzc_rheap_tsys GzCallConcP.gzc_rauxv_tsys GzCallConcP.gzc_rpres_x
    GzCallConcP.gzc_sched_apart_tsys GzCallConcP.gzc_sched_dstate GzCallConcP.gzc_tsys_below).

  #[local] Abbreviation cpost_weakenC := (GzCloseKitP.cpost_weaken GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
    GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
    GzCallConcP.gzc_rpres_weaken).

  

  Definition tail_join_stmt : Prop :=
    forall (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32) (lo B p : Z)
           (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (m1 : mem)
           (mF : mem) (stF : PState) (dF : DS) (LBLF : list block) (fcF : bv 32) (g2 : gzst) (ret1 : Z)
           (raF t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (kS kp : block) (pa ma : Z),
      0 < p -> 0 <= Tg ->
      GzZrC0.ZCPRE GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S m0 st0 d0 LB LBL0 ra sp tp fc0 lo B ->
      Frame.munch [(bv_unsigned sp - 32, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 ->
      GzcwInvP_d1.INVW GzCloseS.GZCLOSE_STACK_S d0 LB LBL0 ra sp tp lo B p g0 s0 s1 j m1 mF stF dF LBLF fcF g2 ->
      DState.d_alloc_n dF + Tg <= DState.d_alloc_n d0 + GzCloseM.GZCLOSE_TICKS_S ->
      - 2 ^ 31 <= ret1 < 2 ^ 31 ->
      - 2 ^ 31 <= gz_err g2 < 2 ^ 31 -> - 2 ^ 31 <= gz_fd g2 < 2 ^ 31 ->
      gz_self g2 = gz_self g0 ->
      Lof dF LBLF (gz_self g2) = Some kS -> blk_addr kS = p -> 248 <= blk_size kS -> In kS LBLF ->
      ZHooksD.blk_lookup (gz_self g2) (DState.d_blocks dF) <> None ->
      Lof dF LBLF (gz_path_blk g2) = Some kp -> blk_addr kp = pa -> In kp LBLF ->
      ZHooksD.blk_lookup (gz_path_blk g2) (DState.d_blocks dF) <> None ->
      gz_self g2 <> gz_path_blk g2 ->
      gz_apart (Lof dF LBLF) g2 p ->
      (forall b1 b2 k1 k2, In b1 (gz_blks g2) -> In b2 (gz_blks g2) -> Lof dF LBLF b1 = Some k1 ->
         Lof dF LBLF b2 = Some k2 -> blk_id k1 = blk_id k2 -> b1 = b2) ->
      ~ In (gz_path_blk g2) (GzCloseCalleeS.msg_frees g2) -> ~ In (gz_self g2) (GzCloseCalleeS.msg_frees g2) ->
      (forall b k, In b (gz_blks g2) -> Lof dF LBLF b = Some k -> In k LBL0 ->
         exists b0, In b0 (gz_blks g0) /\ Lof d0 LBL0 b0 = Some k) ->
      Lof d0 LBL0 (gz_self g0) = Some kS ->
      (forall k, In k LBL0 -> In k LBLF \/ exists b0, In b0 (gz_blks g0) /\ Lof d0 LBL0 b0 = Some k) ->
      rw_cells PS mF (p + 28) [C4 (Z_to_bv 64 (gz_fd g2))] ->
      rw_cells PS mF (p + 32) [C8 (Z_to_bv 64 pa)] ->
      rw_cells PS mF (p + 120) [C4 (Z_to_bv 64 (gz_err g2))] ->
      rw_cells PS mF (p + 128) [C8 (Z_to_bv 64 ma)] ->
      msg_ok PS mF (Lof dF LBLF) g2 ma ->
      GzCloseCalleeS.ids_listed GzCallConcP.gzc_bmap dF LBLF (GzCloseCalleeS.msg_frees g2) ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzcwSeqP_d1.cw_k3 ret1 g2 hk) dF) stF
        (GzCloseS.gzclose_post_s PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
           GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL0 lo m0
           (GzCloseS.gzc_L GzCallConcP.gzc_bmap d0 LBL0) p g0 B)
        (MS (mkR raF (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 ret1)
                 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (AddrPS.f_gzclose_w + 136)) fcF None mF (seg_rom PS)).

  Lemma tail_join : tail_join_stmt.
  Proof.
    unfold tail_join_stmt.
    intros m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 mF stF dF LBLF fcF g2 ret1
      raF t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F kS kp pa ma
      Hp HTg PRE0 MU1 WM1 INV HTB R1R ERR FDR ESELF LkS AkS SkS IkS LKS Lkp Akp Ikp LKp SNEP AP HINJ P_NM S_NM ENT
      E1S LC0 CFD CPA C120 C128 MSG MFL.
    let x := eval vm_compute in (AddrPS.f_gzclose_w + 136) in change (AddrPS.f_gzclose_w + 136) with x.
    destruct (SysState.sys_close (DslZlibS.zt_sys (DState.d_t dF)) (DslZlibS.zt_errno (DState.d_t dF)) (gz_fd g2))
      as [[r e'] sy'] eqn:SC.
    pose proof (GzcwInvP_d1.invw_heap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV) as RHF.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    destruct (GzCallConcP.gzc_rheap_below stF (LB ++ LBLF) mF kS RHF (in_or_app _ _ _ (or_intror IkS))) as (KB0 & _ & KB1).
    to_evtP. zstep. zstep. zstep. zstep. apply evt_done.
    rewrite cw_k3_eq.
    eapply zseq_cps with (l2 := [ZHooksD.ZF (gz_self g2); ZHooksD.ZF (gz_path_blk g2)]).
    { exact (run_msg _ _ _ _ _ [] g2). }
    { intros l. cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno].
      exact (runw_k4 _ _ _ _ _ l g2 ret1 r e' sy' SC). }
    eapply implM_mono.
    { eapply HGERR with (LB := LB) (LBL := LBLF) (lo := lo) (B := B) (p := p) (g := g2) (ma := ma).
      - rewrite unsigned_lit by lia. reflexivity.
      - exact Hp.
      - rewrite unsigned_lit by lia. reflexivity.
      - rewrite unsigned_lit by lia. reflexivity.
      - exact C120.
      - lia.
      - exact C128.
      - exact MSG.
      - exists kS. split; [exact IkS|]. split; [exact AkS| exact SkS].
      - intros bq sq kq EQ LQ. apply (AP bq kq); [| exact LQ].
        unfold gz_owned, gz_blks. rewrite EQ. cbn [tl app]. right.
        apply in_or_app; right. apply in_or_app; right. left. reflexivity.
      - exact MFL.
      - pose proof PRE0 as [_ XP0]. destruct XP0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HAL0 & _).
        eapply GzcwInvP_d1.invw_pre;
          [exact (proj1 HDGE)| exact (proj2 HDGE)| exact HTg| exact INV| unfold GzCloseM.GZCLOSE_TICKS_S in *; lia|
           rewrite unsigned_lit by lia; reflexivity]. }
     
    intros [u4 d4] st4 ms4 (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d
                           & F4 & fc4 & m5 & LBL4 & E4 & CP4 & FP4 & (C120z & C128z)).
    subst ms4. cbn [snd].
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    destruct FP4 as (DE4 & LK4 & LS4 & BK4).
    assert (NDF : List.NoDup (map blk_id LBLF)).
    { pose proof (GzBmapLawsInstP.rheap_nodup_P stF (LB ++ LBLF) mF RHF) as NDA. rewrite map_app in NDA.
      exact (NoDup_app_remove_l _ _ NDA). }
    pose proof (GzcwInvP_d1.invw_lr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV) as LRF.
    assert (GEXF : forall a, GzOpenS.gz_error_x (Lof dF LBLF) p g2 a -> gzfp (Lof dF LBLF) p g2 a).
    { intros a [H|[H|(b & EF & (b' & k & [Eb|[]] & Lk & Hk))]]; [left; lia| left; lia|].
      subst b'. right. exists b, k. split; [| split; [| split; [exact Lk| exact Hk]]].
      - unfold gz_msg_freed in EF. destruct (gz_msg g2) as [|bm sm] eqn:EMSG; [discriminate EF|].
        destruct (gz_err g2 =? Z_MEM_ERROR); [discriminate EF|]. injection EF as <-.
        unfold gz_blks. rewrite EMSG. cbn [app]. right. right. apply in_or_app; right. apply in_or_app; right.
        left. reflexivity.
      - intros E. apply S_NM. unfold GzCloseCalleeS.msg_frees. rewrite EF. left. exact E. }
    assert (FXm : forall b k, In b (GzCloseCalleeS.msg_frees g2) -> Lof dF LBLF b = Some k ->
              forall a, blk_addr k <= a < blk_addr k + blk_size k -> GzOpenS.gz_error_x (Lof dF LBLF) p g2 a).
    { intros b k Hb Lb a Ha. right. right. exists b.
      unfold GzCloseCalleeS.msg_frees in Hb. destruct (gz_msg_freed g2) as [b'|] eqn:EF; [| destruct Hb].
      destruct Hb as [<-|[]]. split; [first [reflexivity| exact EF]|].
      exists b', k. split; [left; reflexivity| split; [exact Lb| exact Ha]]. }
    assert (IkS4 : In kS LBL4).
    { apply (LS4 kS IkS). intros b Hb Lb. apply S_NM.
      pose proof (bmap_injC _ _ _ _ _ NDF Lb LkS) as E. rewrite <- E. exact Hb. }
    assert (SB4 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL4 a).
    { intros a Ha. exists kS. split; [exact IkS4| lia]. }
    assert (INV4 : GzcwInvP_d1.INVW GzCloseS.GZCLOSE_STACK_S d0 LB LBL0 ra sp tp lo B p g0 s0 s1 j m1 m5 st4 d4 LBL4 fc4 g2).
    { eapply (GzcwInvP_d1.invw_post_g GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S);
        [exact PRE0| unfold GzCloseS.GZCLOSE_STACK_S; lia| exact INV| exact GEXF| exact CP4|
         exact (bkeep_of_freed dF d4 LBLF _ _ LRF NDF LK4 FXm)|
         exact (lkeep_of_freed dF d4 LBLF LBL4 _ NDF LK4 LS4)|
         exact (oldkeep_of_freed dF d4 _ LK4)| exact SB4| reflexivity| intros b Hb; left; exact Hb|
         rewrite DE4; reflexivity| rewrite DE4; reflexivity| rewrite DE4; cbn; lia]. }
     
    pose proof PRE0 as [_ XPq]. destruct XPq as (HTP & _).
    assert (OWNM : forall b, gz_msg_freed g2 = Some b -> In b (gz_owned g2)).
    { intros b EF. unfold gz_msg_freed in EF. destruct (gz_msg g2) as [|bm sm] eqn:EMSG; [discriminate EF|].
      destruct (gz_err g2 =? Z_MEM_ERROR); [discriminate EF|]. injection EF as <-.
      unfold gz_owned, gz_blks. rewrite EMSG. cbn [tl app]. right. apply in_or_app; right. apply in_or_app; right.
      left. reflexivity. }
    assert (KEEP4 : forall A cs, p <= A -> A + Z.of_nat (cells_size cs) <= p + 120 -> rw_cells PS mF A cs ->
              rw_cells PS m5 A cs).
    { intros A cs HAlo HAhi C.
      apply (keep_blkC stF LB LBLF _ tp _ lo mF st4 d4 m5 LBL4 fc4 B A cs CP4 RHF HTP); [| exact C].
      intros a Ha. split.
      - exists kS. split; [apply in_or_app; right; exact IkS| lia].
      - intros [H|[H|(b & EF & (b' & k & [Eb|[]] & Lk & Hk))]]; [lia| lia|].
        subst b'. destruct (AP b k (OWNM b EF) Lk); lia. }
    assert (CPA5 : rw_cells PS m5 (p + 32) [C8 (Z_to_bv 64 pa)]) by (apply KEEP4; [lia| cbn; lia| exact CPA]).
    assert (CFD5 : rw_cells PS m5 (p + 28) [C4 (Z_to_bv 64 (gz_fd g2))]) by (apply KEEP4; [lia| cbn; lia| exact CFD]).
     
    destruct (GzCallConcP.gzc_rheap_below stF (LB ++ LBLF) mF kp RHF (in_or_app _ _ _ (or_intror Ikp))) as (KP0 & KPm & KP1).
    assert (DT4 : DState.d_t d4 = DState.d_t dF) by (rewrite DE4; reflexivity).
    assert (BKp4 : Lof d4 LBL4 (gz_path_blk g2) = Some kp) by exact (BK4 _ kp P_NM Lkp).
    assert (Ikp4 : In kp LBL4).
    { apply (LS4 kp Ikp). intros b Hb Lb. apply P_NM.
      pose proof (bmap_injC _ _ _ _ _ NDF Lb Lkp) as E. rewrite <- E. exact Hb. }
    to_evtP. zstep. zstep. apply evt_done.
    unfold cwt_k4. cbv beta.
    eapply zseq_cps with (l2 := [ZHooksD.ZF (gz_self g2)]).
    { reflexivity. }
    { intros l. cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno]. rewrite DT4.
      exact (runw_k5 _ _ _ _ _ l g2 ret1 r e' sy' SC). }
    eapply implM_mono.
    { eapply HFREE with (LB := LB) (LBL := LBL4) (lo := lo) (B := B) (b := gz_path_blk g2) (k := kp).
      - unfold GzCloseCalleeS.ids_listed. split.
        + constructor; [intros Hn; inversion Hn| constructor].
        + intros b [<-|[]]. split.
          * rewrite LK4, (existsb_notin _ _ P_NM). exact LKp.
          * exists kp. split; [exact BKp4| exact Ikp4].
      - exact BKp4.
      - rewrite unsigned_lit by lia. symmetry. exact Akp.
      - pose proof PRE0 as [_ XP0]. destruct XP0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HAL0 & _).
        eapply GzcwInvP_d1.invw_pre;
          [exact (proj1 HDFR)| exact (proj2 HDFR)| lia| exact INV4|
           rewrite DE4; cbn; unfold GzCloseM.GZCLOSE_TICKS_S in *; lia| rewrite unsigned_lit by lia; reflexivity]. }
     
    intros [u5 d5] st5 ms5 (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e
                           & F5 & fc5 & m6 & LBL5 & E5 & CP5 & FP5 & _).
    subst ms5. cbn [snd].
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    destruct FP5 as (DE5 & LK5 & LS5 & BK5).
    pose proof (GzcwInvP_d1.invw_heap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV4) as RH4.
    pose proof (GzcwInvP_d1.invw_lr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV4) as LR4.
    assert (ND4 : List.NoDup (map blk_id LBL4)).
    { pose proof (GzBmapLawsInstP.rheap_nodup_P st4 (LB ++ LBL4) m5 RH4) as NDA. rewrite map_app in NDA.
      exact (NoDup_app_remove_l _ _ NDA). }
    assert (BKS4 : Lof d4 LBL4 (gz_self g2) = Some kS) by exact (BK4 _ kS S_NM LkS).
    assert (S_NP : ~ In (gz_self g2) [gz_path_blk g2]) by (intros [E|[]]; exact (SNEP (eq_sym E))).
    assert (IkS5 : In kS LBL5).
    { apply (LS5 kS IkS4). intros b [<-|[]] Lb. rewrite BKp4 in Lb. injection Lb as E.
      apply S_NP. left. exact (HINJ _ _ kp kS ltac:(right; left; reflexivity) ltac:(left; reflexivity) Lkp LkS
                                  (f_equal blk_id E)). }
    assert (FXp : forall b k, In b [gz_path_blk g2] -> Lof d4 LBL4 b = Some k ->
              forall a, blk_addr k <= a < blk_addr k + blk_size k -> gz_blks_fp (Lof d4 LBL4) [gz_path_blk g2] a).
    { intros b k Hb Lb a Ha. exists b, k. split; [exact Hb| split; [exact Lb| exact Ha]]. }
    assert (PXF : forall a, gz_blks_fp (Lof d4 LBL4) [gz_path_blk g2] a -> gzfp (Lof d4 LBL4) p g2 a).
    { intros a (b & k & [<-|[]] & Lk & Hk). right. exists (gz_path_blk g2), k.
      split; [right; left; reflexivity|]. split; [intros E; exact (SNEP (eq_sym E))|]. split; [exact Lk| exact Hk]. }
    assert (INV5 : GzcwInvP_d1.INVW GzCloseS.GZCLOSE_STACK_S d0 LB LBL0 ra sp tp lo B p g0 s0 s1 j m1 m6 st5 d5 LBL5 fc5 g2).
    { eapply (GzcwInvP_d1.invw_post_g GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S);
        [exact PRE0| unfold GzCloseS.GZCLOSE_STACK_S; lia| exact INV4| exact PXF| exact CP5|
         exact (bkeep_of_freed d4 d5 LBL4 _ _ LR4 ND4 LK5 FXp)|
         exact (lkeep_of_freed d4 d5 LBL4 LBL5 _ ND4 LK5 LS5)|
         exact (oldkeep_of_freed d4 d5 _ LK5)|
         intros a Ha; exists kS; split; [exact IkS5| lia]| reflexivity| intros b Hb; left; exact Hb|
         rewrite DE5; reflexivity| rewrite DE5; reflexivity| rewrite DE5; cbn; lia]. }
     
    assert (CFD6 : rw_cells PS m6 (p + 28) [C4 (Z_to_bv 64 (gz_fd g2))]).
    { apply (keep_blkC st4 LB LBL4 _ tp _ lo m5 st5 d5 m6 LBL5 fc5 B (p + 28) _ CP5 RH4 HTP); [| exact CFD5].
      intros a Ha. cbn [cells_size csize] in Ha. split.
      - exists kS. split; [apply in_or_app; right; exact IkS4| lia].
      - intros (b & k & [<-|[]] & Lk & Hk). rewrite BKp4 in Lk. injection Lk as <-.
        assert (OWNp : In (gz_path_blk g2) (gz_owned g2)) by (left; reflexivity).
        destruct (AP _ kp OWNp Lkp); lia. }
    assert (DT5 : DState.d_t d5 = DState.d_t dF) by (rewrite DE5; exact DT4).
     
    to_evtP. zstep. rewrite (sx32_small (gz_fd g2) ltac:(lia)). zstep. apply evt_done.
    unfold cwt_k5. cbv beta.
    assert (RUNC : ZHooksS.gh_close HK0 (gz_fd g2) (ZHooksS.gs0 d5)
                   = Prog.MRet (r, ZHooksS.mkGS (DState.d_alloc_n d5) (DState.d_sched32 d5) (DState.d_cfg d5) sy' e' [])).
    { cbn [ZHooksS.gh_close ZHooksS.hooksS]. unfold ZHooksS.sys_step, ZHooksS.gs0.
      cbn [ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick ZHooksS.gs_log]. rewrite DT5, SC. reflexivity. }
    eapply zseq_cps with (l2 := [ZHooksD.ZF (gz_self g2)]).
    { exact RUNC. }
    { intros l. exact (runw_k7 _ _ _ _ _ l g2 ret1 r). }
    apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free PS Z ZHooksD.G0
                    (fun hk => ZHooksS.gh_close hk (gz_fd g2)) d5 r _ st5 _ _ RUNC)).
    cbn [ZHooksS.gs_log rev ZHooksD.replayD].
    match goal with |- implM _ _ _ ?Q ?ms =>
      change (implM PS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit
                (ZHooksS.mkGS (DState.d_alloc_n d5) (DState.d_sched32 d5) (DState.d_cfg d5) sy' e' [])))
                (fun _ => DslMonad.retD r) d5) st5 Q ms) end.
    apply ZcLift.implMD_modify_l.
    pose proof PRE0 as [_ XP0']. destruct XP0' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HAL0 & _).
    assert (CPC : GzZrC0.ZCPRE 16 0 m6 st5 d5 LB LBL5 (Z_to_bv 64 (AddrPS.f_gzclose_w + 0x11c))
                    (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc5 lo B).
    { eapply GzcwInvP_d1.invw_pre. all: try exact INV5. all: try lia.
      - unfold GzCloseS.GZCLOSE_STACK_S. lia.
      - rewrite DE5, DE4. cbn. unfold GzCloseM.GZCLOSE_TICKS_S in *. lia.
      - rewrite unsigned_lit by lia. reflexivity. }
    pose proof CPC as CPC'. destruct CPC' as ((_ & _ & _ & _ & _ & SYSP & ERRP & _) & _).
    destruct (SysState.sys_close (DslZlibS.zt_sys (DState.d_t d5)) (bv_unsigned (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d5))))
                (gz_fd g2)) as [[rM eM] sM] eqn:SCM.
    assert (SC5 : SysState.sys_close (DslZlibS.zt_sys (DState.d_t d5)) (DslZlibS.zt_errno (DState.d_t d5)) (gz_fd g2)
                  = (r, e', sy')) by (rewrite DT5; exact SC).
    destruct (sys_close_e _ _ _ _ _ _ _ _ _ _ SCM SC5) as (ER & ES & EX). subst rM sM.
    eapply evt_mono.
    { eapply (close_evt HCLOSE); [exact SYSP| exact ERRP| reflexivity| lia| exact SCM]. }
    intros ms7 (t0f & t1f & t2f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f & m7
                & E7 & MU7 & WM7 & MI7 & ST7 & (SC7 & EC7)).
    subst ms7. cbn [ITree.epost fst snd].
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    set (d6 := ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n d5) (DState.d_sched32 d5) (DState.d_cfg d5) sy' e' []) d5) in *.
    assert (DB6 : DState.d_blocks d6 = DState.d_blocks d5) by reflexivity.
    assert (D6S : DslZlibS.zt_sys (DState.d_t d6) = sy') by reflexivity.
    assert (D6E : DslZlibS.zt_errno (DState.d_t d6) = e') by reflexivity.
    assert (EC7' : rw_cells PS m7 (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d6)))]).
    { rewrite D6E. destruct EX as [<-|(E1 & E2)]; [exact EC7|]. rewrite E1, Z_to_bv_bv_unsigned in EC7.
      rewrite E2. exact EC7. }
    pose proof (tsys_cpostC m6 m7 st5 d5 d6 LB LBL5 (Z_to_bv 64 (AddrPS.f_gzclose_w + 0x11c))
                  (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc5 lo B CPC
                  MU7 WM7 MI7 ST7 ltac:(rewrite D6S; exact SC7) EC7' DB6 eq_refl eq_refl eq_refl) as CPclose.
    assert (INV6 : GzcwInvP_d1.INVW GzCloseS.GZCLOSE_STACK_S d0 LB LBL0 ra sp tp lo B p g0 s0 s1 j m1 m7 st5 d6 LBL5 fc5 g2).
    { eapply (GzcwInvP_d1.invw_post_g GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S) with (X2 := fun _ => False);
        [exact PRE0| unfold GzCloseS.GZCLOSE_STACK_S; lia| exact INV5| intros a []| exact CPclose|
         intros x e Hx; left; rewrite DB6; exact Hx|
         intros x e k _ _ Hm; exact (LibBlkMap.bmap_In _ _ _ _ Hm)|
         intros x e _ Hx; rewrite DB6 in Hx; exact Hx|
         intros a Ha; exists kS; split; [exact IkS5| lia]| reflexivity| intros b Hb; left; exact Hb|
         reflexivity| reflexivity| cbn; lia]. }
     
    to_evtP. zstep. zstep. zstep. zstep. zstep. apply evt_done.
    rewrite (alu_w r ret1 (sys_close_r _ _ _ _ _ _ SC)).
     
    assert (BKS5 : Lof d6 LBL5 (gz_self g2) = Some kS).
    { change (Lof d5 LBL5 (gz_self g2) = Some kS). exact (BK5 _ kS S_NP BKS4). }
    unfold cwt_k7. cbv beta.
    eapply zseq_cps with (l2 := []).
    { reflexivity. }
    { intros l. reflexivity. }
    eapply implM_mono.
    { eapply HFREE with (LB := LB) (LBL := LBL5) (lo := lo) (B := B) (b := gz_self g2) (k := kS).
      - unfold GzCloseCalleeS.ids_listed. split.
        + constructor; [intros Hn; inversion Hn| constructor].
        + intros b [<-|[]]. split.
          * rewrite DB6, LK5, (existsb_notin _ _ S_NP), LK4, (existsb_notin _ _ S_NM). exact LKS.
          * exists kS. split; [exact BKS5| exact IkS5].
      - exact BKS5.
      - rewrite unsigned_lit by lia. symmetry. exact AkS.
      - assert (DA6 : DState.d_alloc_n d6 = DState.d_alloc_n dF) by (unfold d6; cbn; rewrite DE5, DE4; reflexivity).
        eapply GzcwInvP_d1.invw_pre. all: try exact INV6. all: try lia.
        all: try (rewrite DA6; unfold GzCloseM.GZCLOSE_TICKS_S in *; lia).
        all: rewrite unsigned_lit by lia; reflexivity. }
    intros [u7 d7] st7 ms8 (t0g & t1g & t2g & a0g & a1g & a2g & a3g & a4g & a5g & a6g & a7g & t3g & t4g & t5g & t6g
                           & F7 & fc7 & m8 & LBL7 & E8 & CP7 & FP7 & _).
    subst ms8. cbn [snd].
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    destruct FP7 as (DE7 & LK7 & LS7 & BK7).
     
    pose proof INV6 as INV6'. destruct INV6' as (_ & CPc6 & _ & _ & _ & FR7 & _).
    assert (PF0 : ATOP <= lo /\ lo <= bv_unsigned sp - GzCloseS.GZCLOSE_STACK_S /\ tp = Z_to_bv 64 GzCallConcP.gzc_RATP
                  /\ bv_unsigned sp <= 2^47).
    { eapply (GzcwInvP_d1.pre0_factsW GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S).
      all: first [exact PRE0| unfold GzCloseS.GZCLOSE_STACK_S; lia]. }
    destruct PF0 as (HATlo & Hlosp & _ & HSP47).
    pose proof CP7 as CP7'. destruct CP7' as ((MI8 & _ & _ & _ & _ & RP7 & _) & _).
    assert (FR8 : rw_cells PS m8 (bv_unsigned sp + -32) (GzcwInvP_d1.cwfr j s1 s0 ra)).
    { eapply (GzcwInvP_d1.frame_keptW GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S);
        [exact PRE0| unfold GzCloseS.GZCLOSE_STACK_S; lia| exact RP7| | exact FR7].
      intros a (b & k & [<-|[]] & Lk & Hk). rewrite BKS5 in Lk. injection Lk as <-.
      rewrite unsigned_lit by lia. lia. }
     
    unfold GzcwInvP_d1.cwfr in FR8.
    to_evtP. zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done.
    apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS Z ZHooksD.G0 (cwt_res r ret1) d7 st7 _ _)).
    apply evt_done.
     
    pose proof (GzZrC1.cpost_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CPc6 CP7) as CPT.
    unfold GzcwInvP_d1.XcW, GzcwInvP_d1.XeW, GzcwInvP_d1.FrW in CPT.
    assert (CPS : GzZrC1.ZCPOSTC (Z_to_bv 64 (bv_unsigned sp + -32)) tp LB LBL0
                    (fun a => gzfp (Lof d0 LBL0) p g0 a \/ gz_blks_fp (Lof d6 LBL5) [gz_self g2] a) lo m1 st7 d7 m8 LBL7 fc7 B).
    { apply (GzZrC1.cpost_shrink _ _ _ _ _ (fun a => gzfp (Lof d0 LBL0) p g0 a \/ gz_blks_fp (Lof d6 LBL5) [gz_self g2] a)
               (fun a => ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_addr (LB ++ LBL0)
                             (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) a
                         /\ ~ GzCallP.gz_in_blks LBL0 a) _ _ _ _ _ _ _).
      - apply (cpost_weakenC _ _ _ _ _ _ _ _ _ _ _ _ _ _ CPT).
        intros a [[H|H]|H]; [left; left; exact H| right; exact H| left; right; exact H].
      - intros a Ha. right. exact Ha. }
     
    assert (CPF : GzZrC1.ZCPOSTC sp tp LB LBL0
                    (fun a => gzfp (GzCloseS.gzc_L GzCallConcP.gzc_bmap d0 LBL0) p g0 a
                              \/ gz_blks_fp (GzCloseS.gzc_L GzCallConcP.gzc_bmap d0 LBL0) [gz_self g0] a)
                    lo m0 st7 d7 m8 LBL7 fc7 B).
    { apply (GzZrC9a.zpost_wf GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S m0 st0 d0 LB LBL0 ra sp
               (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc0 fc7 lo B m1 m8 m8
               (fun a => gzfp (Lof d0 LBL0) p g0 a \/ gz_blks_fp (Lof d6 LBL5) [gz_self g2] a)
               (fun a => gzfp (GzCloseS.gzc_L GzCallConcP.gzc_bmap d0 LBL0) p g0 a
                         \/ gz_blks_fp (GzCloseS.gzc_L GzCallConcP.gzc_bmap d0 LBL0) [gz_self g0] a)
               st7 d7 LBL7 PRE0).
      - rewrite unsigned_lit by lia. unfold GzCloseS.GZCLOSE_STACK_S. lia.
      - intros x Hx _. apply MU1. cbn [outside]. rewrite unsigned_lit in Hx by lia. split; [lia| exact I].
      - exact WM1.
      - exact CPS.
      - intros x _ _. reflexivity.
      - apply wmono_refl.
      - exact MI8.
      - rewrite unsigned_lit by lia. pose proof (Frame.stk_of_rw_cells _ _ _ _ FR8) as STK.
        cbn [cells_size csize] in STK.
        replace (bv_unsigned sp + -32 + Z.of_nat (8 + (8 + (8 + (8 + 0))))) with (bv_unsigned sp) in STK by lia. exact STK.
      - intros a [H|(b & k & [<-|[]] & Lk & Hk)]; [left; left; exact H|].
        rewrite BKS5 in Lk. injection Lk as <-. left. right. exists (gz_self g0), kS.
        split; [left; reflexivity| split; [exact E1S| exact Hk]]. }
     
    assert (IN_TL : forall (x : N) (l : list N), In x (tl l) -> In x l) by (intros x [|y l] H; [destruct H| right; exact H]).
    assert (LCF : forall k, In k LBL0 -> In k LBL7 \/ exists b, In b (gz_blks g0) /\ Lof d0 LBL0 b = Some k).
    { assert (LC4 := lc_stepW dF LBL0 LBLF LBL4 (GzCloseCalleeS.msg_frees g2) (Lof d0 LBL0) (gz_blks g0) LS4
                      (fun b k Hb Lb Hk0 => ENT b k (IN_TL _ _ (OWNM b ltac:(unfold GzCloseCalleeS.msg_frees in Hb;
                           destruct (gz_msg_freed g2) as [b'|]; [destruct Hb as [<-|[]]; reflexivity| destruct Hb]))) Lb Hk0)
                      LC0).
      assert (LC5 := lc_stepW d4 LBL0 LBL4 LBL5 [gz_path_blk g2] (Lof d0 LBL0) (gz_blks g0) LS5
                      (fun b k Hb Lb Hk0 => ltac:(destruct Hb as [<-|[]]; rewrite BKp4 in Lb; injection Lb as <-;
                                                  exact (ENT _ kp ltac:(right; left; reflexivity) Lkp Hk0)))
                      LC4).
      exact (lc_stepW d6 LBL0 LBL5 LBL7 [gz_self g2] (Lof d0 LBL0) (gz_blks g0) LS7
               (fun b k Hb Lb Hk0 => ltac:(destruct Hb as [<-|[]]; rewrite BKS5 in Lb; injection Lb as <-;
                                           exact (ENT _ kS ltac:(left; reflexivity) LkS Hk0)))
               LC5). }
    cbn [ITree.epost fst snd]. unfold GzCloseS.gzclose_post_s. cbv beta iota.
    exists t0g, t1g, t2g, a1g, a2g, a3g, a4g, a5g, a6g, a7g, t3g, t4g, t5g, t6g, F7, fc7, m8, LBL7.
    split; [reflexivity|]. split; [exact CPF| exact LCF].
  Qed.

   
  Lemma gzw_tail : GzcwTailStmtP_d4.gzw_tail_stmt Tg.
  Proof.
    unfold GzcwTailStmtP_d4.gzw_tail_stmt.
    intros m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 mF stF dF LBLF fcF g2 ret1
      raF t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F
      Hp HTg PRE0 MU1 WM1 INV ZW HTB R1R ESELF BREL0 E1 E2 E3.
     
    destruct ZW as (HM & HR & HH & (WOK & WIC) & HIH).
    destruct HR as (pa & ma & ia & oa & nx & stv & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                    & BIS & CELLS & LP1 & LP2 & LZ1 & LZ2 & RNG & REST & NB & MODE2 & APF).
    destruct BIS as (kS & LkSF & AkS & SkS).
    destruct REST as ((kp & LkpF & Akp & Skp) & PCELLS & MSGF & BUFS & SOK).
    destruct HIH as (NDG & IMGF & INJF).
    destruct WOK as ((WM & WW1 & WW2 & WD & WS & WA & WR & WFn & WZ0 & WZN) & WX).
    destruct RNG as (RH0 & RP0 & RM0 & RFD & RSZ & RWT & RDI & RJK & RHW & RAG & RST & REF & RPS & RLV & RSG & RRS & RFN
                     & RSK & RER & _).
    unfold gz_s32 in RFD, RER, RDI. unfold gz_u32 in RSZ, RWT.
    pose proof (nodup_list _ NDG) as NDL.
    assert (SNO : ~ In (gz_self g2) (gz_owned g2)) by exact (nodup_cons_notin (gz_self g2) (gz_owned g2) NDG).
    assert (OWNB : forall b, In b (gz_owned g2) -> In b (gz_blks g2)) by (intros b H; right; exact H).
    assert (PNS : gz_self g2 <> gz_path_blk g2).
    { intros E. apply SNO. rewrite E. exact (in_owned_path g2). }
    assert (MPN : forall bm sm, gz_msg g2 = GzMsg bm sm -> bm <> gz_path_blk g2).
    { intros bm sm EM E. pose proof NDL as N1. unfold gz_blks in N1. cbn [app] in N1.
      apply List.NoDup_cons_iff in N1. destruct N1 as [_ N2]. apply List.NoDup_cons_iff in N2. destruct N2 as [NP _].
      apply NP. rewrite <- E. rewrite EM. apply in_or_app; right. apply in_or_app; right. apply in_or_app; left.
      left. reflexivity. }
    assert (P_NM : ~ In (gz_path_blk g2) (GzCloseCalleeS.msg_frees g2)).
    { unfold GzCloseCalleeS.msg_frees, gz_msg_freed. destruct (gz_msg g2) as [|bm sm] eqn:EM; [intros []|].
      destruct (gz_err g2 =? Z_MEM_ERROR); [intros []|]. intros [E|[]]. exact (MPN bm sm eq_refl E). }
    assert (S_NM : ~ In (gz_self g2) (GzCloseCalleeS.msg_frees g2)).
    { unfold GzCloseCalleeS.msg_frees, gz_msg_freed. destruct (gz_msg g2) as [|bm sm] eqn:EM; [intros []|].
      destruct (gz_err g2 =? Z_MEM_ERROR); [intros []|]. intros [E|[]].
      apply SNO. rewrite <- E. exact (in_owned_msg g2 bm sm EM). }
     
    assert (C28F : rw_cells PS mF (p + 28)
                     [C4 (Z_to_bv 64 (gz_fd g2)); C8 (Z_to_bv 64 pa); C4 (Z_to_bv 64 (gz_size g2));
                      C4 (Z_to_bv 64 (gz_want g2)); C8 (Z_to_bv 64 ia); C8 (Z_to_bv 64 oa);
                      C4 (Z_to_bv 64 (gz_direct g2))]).
    { eapply (rw_cells_at PS mF p [_; _; _; _; _] _ _ (p + 28)); [exact CELLS|]. cbn [cells_size csize c4 c8]. lia. }
    assert (C120F : rw_cells PS mF (p + 120) [C4 (Z_to_bv 64 (gz_err g2)); CB 4 pad2; C8 (Z_to_bv 64 ma)]).
    { eapply (rw_cells_at PS mF p [_; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _] _ _ (p + 120));
        [exact CELLS|].
      cbn [cells_size csize c4 c8]. lia. }
     
    pose (JF := fun (FR : list N) (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) =>
      GzcwInvP_d1.INVW GzCloseS.GZCLOSE_STACK_S d0 LB LBL0 ra sp tp lo B p g0 s0 s1 j m1 m st d LBL fc g2
      /\ DState.d_alloc_n d = DState.d_alloc_n dF
      /\ ~ In (gz_self g2) FR
      /\ (forall b k, In b (gz_blks g2) -> ~ In b FR -> Lof dF LBLF b = Some k ->
            Lof d LBL b = Some k /\ In k LBL /\ ZHooksD.blk_lookup b (DState.d_blocks d) <> None)
      /\ (forall b k, In b (gz_blks g2) -> Lof d LBL b = Some k -> Lof dF LBLF b = Some k)
      /\ (forall k, In k LBL0 -> In k LBL \/ exists b0, In b0 (gz_blks g0) /\ Lof d0 LBL0 b0 = Some k)
      /\ rw_cells PS m (p + 28)
           [C4 (Z_to_bv 64 (gz_fd g2)); C8 (Z_to_bv 64 pa); C4 (Z_to_bv 64 (gz_size g2));
            C4 (Z_to_bv 64 (gz_want g2)); C8 (Z_to_bv 64 ia); C8 (Z_to_bv 64 oa); C4 (Z_to_bv 64 (gz_direct g2))]
      /\ rw_cells PS m (p + 120) [C4 (Z_to_bv 64 (gz_err g2)); CB 4 pad2; C8 (Z_to_bv 64 ma)]
      /\ msg_ok PS m (Lof d LBL) g2 ma).
    assert (JF0 : JF [] mF stF dF LBLF fcF).
    { unfold JF. split; [exact INV|]. split; [reflexivity|]. split; [intros []|].
      split; [| split; [intros b k _ Hk; exact Hk|]].
      - intros b k Hb _ Hk. split; [exact Hk|].
        split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact (bmap_lookup _ _ _ _ Hk)].
      - split; [exact E3|]. split; [exact C28F|]. split; [exact C120F| exact MSGF]. }
    pose proof PRE0 as [_ XPq]. destruct XPq as (HTP & _).
     
    assert (JSTEP : forall (FR FB : list N) (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32)
                      (m' : mem) (st' : PState) (d' : DS) (LBL' : list block) (fc' : bv 32) (X : Z -> Prop),
      JF FR m st d LBL fc ->
      (forall b, In b FB -> In b (gz_owned g2)) ->
      (forall bm sm, gz_msg g2 = GzMsg bm sm -> ~ In bm FB) ->
      (forall a, X a -> gz_blks_fp (Lof d LBL) FB a \/ p + 192 <= a < p + 200) ->
      (forall b k, In b FB -> Lof d LBL b = Some k -> forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a) ->
      GzZrC1.ZCPOSTC (Z_to_bv 64 (bv_unsigned sp + -32)) tp LB LBL X lo m st' d' m' LBL' fc' B ->
      d' = DState.sd_blocks d (DState.d_blocks d') ->
      (forall x, ZHooksD.blk_lookup x (DState.d_blocks d')
                 = if existsb (N.eqb x) FB then None else ZHooksD.blk_lookup x (DState.d_blocks d)) ->
      (forall k, In k LBL -> (forall b, In b FB -> Lof d LBL b <> Some k) -> In k LBL') ->
      (forall x k, ~ In x FB -> Lof d LBL x = Some k -> Lof d' LBL' x = Some k) ->
      JF (FR ++ FB) m' st' d' LBL' fc').
    { intros FR FB m st d LBL fc m' st' d' LBL' fc' X J FBo FBm XW XC CP DE LK LS BK.
      unfold JF in J |- *. destruct J as (INVJ & HALJ & SFR & IMG & BACK & LC & C28 & C120 & MSGJ).
      pose proof (GzcwInvP_d1.invw_heap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INVJ) as RH.
      pose proof (GzcwInvP_d1.invw_lr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INVJ) as LR.
      pose proof INVJ as (_ & _ & _ & _ & _ & _ & SBJ & _).
      assert (ND : List.NoDup (map blk_id LBL)).
      { pose proof (GzBmapLawsInstP.rheap_nodup_P st (LB ++ LBL) m RH) as NDA. rewrite map_app in NDA.
        exact (NoDup_app_remove_l _ _ NDA). }
      assert (BACK' : forall b k, In b (gz_blks g2) -> Lof d' LBL' b = Some k -> Lof dF LBLF b = Some k).
      { intros b k Hb Hk. destruct (in_dec N.eq_dec b FB) as [Hf|Hf].
        - exfalso. exact (lof_freed_none d' d LBL' FB b k LK Hf Hk).
        - exact (BACK b k Hb (lof_back d d' LBL LBL' FB b k LR LK BK Hf Hk)). }
      assert (NOX : forall b k a, In b (gz_owned g2) -> ~ In b FB -> Lof d LBL b = Some k ->
                      blk_addr k <= a < blk_addr k + blk_size k -> ~ X a).
      { intros b k a Hb Hf Lk Ha XA. destruct (XW a XA) as [(b' & k' & Hb' & Lk' & Ha') | Hst].
        - assert (Nid : blk_id k <> blk_id k').
          { intros E. apply Hf.
            rewrite (INJF b b' k k' (OWNB _ Hb) (OWNB _ (FBo _ Hb')) (BACK _ _ (OWNB _ Hb) Lk)
                       (BACK _ _ (OWNB _ (FBo _ Hb')) Lk') E).
            exact Hb'. }
          destruct (GzCallConcP.gzc_rheap_disj st (LB ++ LBL) m k k' RH
                      (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lk)))
                      (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lk'))) Nid); lia.
        - destruct (APF b k Hb (BACK _ _ (OWNB _ Hb) Lk)); lia. }
      assert (IMG' : forall b k, In b (gz_blks g2) -> ~ In b (FR ++ FB) -> Lof dF LBLF b = Some k ->
                Lof d' LBL' b = Some k /\ In k LBL' /\ ZHooksD.blk_lookup b (DState.d_blocks d') <> None).
      { intros b k Hb Hn Lk.
        assert (Hr : ~ In b FR) by (intros H; apply Hn; apply in_or_app; left; exact H).
        assert (Hf : ~ In b FB) by (intros H; apply Hn; apply in_or_app; right; exact H).
        destruct (IMG b k Hb Hr Lk) as (Lk1 & _ & Lu1).
        pose proof (BK b k Hf Lk1) as Lk2.
        split; [exact Lk2|]. split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk2)|].
        rewrite LK, (existsb_notin _ _ Hf). exact Lu1. }
      assert (SFR' : ~ In (gz_self g2) (FR ++ FB)).
      { intros H. apply in_app_or in H. destruct H as [H|H]; [exact (SFR H)| exact (SNO (FBo _ H))]. }
      assert (LC' : forall k, In k LBL0 -> In k LBL' \/ exists b0, In b0 (gz_blks g0) /\ Lof d0 LBL0 b0 = Some k).
      { exact (lc_stepW d LBL0 LBL LBL' FB (Lof d0 LBL0) (gz_blks g0) LS
                 (fun b k Hb Lk Hk0 => E2 b k (OWNB _ (FBo _ Hb)) (BACK _ _ (OWNB _ (FBo _ Hb)) Lk) Hk0) LC). }
      assert (KEEP : forall A cs, p <= A -> A + Z.of_nat (cells_size cs) <= p + 192 -> rw_cells PS m A cs ->
                rw_cells PS m' A cs).
      { intros A cs HAlo HAhi C.
        apply (keep_blkC st LB LBL _ tp _ lo m st' d' m' LBL' fc' B A cs CP RH HTP); [| exact C].
        intros a Ha. split.
        - apply GzcwInvP_d1.in_blks_app_lw. apply SBJ. lia.
        - intros XA. destruct (XW a XA) as [(b' & k' & Hb' & Lk' & Ha') | Hst]; [| lia].
          destruct (APF b' k' (FBo _ Hb') (BACK _ _ (OWNB _ (FBo _ Hb')) Lk')); lia. }
      assert (MSG' : msg_ok PS m' (Lof d' LBL') g2 ma).
      { revert MSGJ. unfold msg_ok. destruct (gz_msg g2) as [|bm sm] eqn:EM; [exact (fun H => H)|].
        intros (ERRm & (km & Lkm & Akm & Skm) & CM).
        assert (Hbm : In bm (gz_owned g2)) by exact (in_owned_msg g2 bm sm EM).
        assert (Hfm : ~ In bm FB) by exact (FBm bm sm eq_refl).
        split; [exact ERRm|]. split; [unfold blk_is; exists km; split; [exact (BK bm km Hfm Lkm)| split; [exact Akm| exact Skm]]|].
        apply (keep_blkC st LB LBL _ tp _ lo m st' d' m' LBL' fc' B ma _ CP RH HTP); [| exact CM].
        intros a Ha. cbn [cells_size csize] in Ha. split.
        - exists km. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lkm)| clear - Ha Akm Skm; lia].
        - exact (NOX bm km a Hbm Hfm Lkm ltac:(clear - Ha Akm Skm; lia)). }
      assert (XFP : forall a, X a -> gzfp (Lof d LBL) p g2 a).
      { intros a XA. destruct (XW a XA) as [(b' & k' & Hb' & Lk' & Ha') | Hst].
        - right. exists b', k'. split; [exact (OWNB _ (FBo _ Hb'))|].
          split; [intros E; rewrite E in Hb'; exact (SNO (FBo _ Hb'))|]. split; [exact Lk'| exact Ha'].
        - left. lia. }
      destruct (IMG _ kS ltac:(left; reflexivity) SFR LkSF) as (LkSd & IkSd & _).
      assert (IkS' : In kS LBL').
      { apply (LS kS IkSd). intros b Hb Lb. apply SNO.
        rewrite <- (INJF b (gz_self g2) kS kS (OWNB _ (FBo _ Hb)) ltac:(left; reflexivity)
                      (BACK _ _ (OWNB _ (FBo _ Hb)) Lb) LkSF eq_refl).
        exact (FBo _ Hb). }
      assert (INV' : GzcwInvP_d1.INVW GzCloseS.GZCLOSE_STACK_S d0 LB LBL0 ra sp tp lo B p g0 s0 s1 j m1 m' st' d' LBL' fc'
                       g2).
      { eapply (GzcwInvP_d1.invw_post_g GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S) with (X2 := X);
          [exact PRE0| unfold GzCloseS.GZCLOSE_STACK_S; lia| exact INVJ| exact XFP| exact CP|
           exact (bkeep_of_freed d d' LBL FB X LR ND LK XC)|
           exact (lkeep_of_freed d d' LBL LBL' FB ND LK LS)|
           exact (oldkeep_of_freed d d' FB LK)|
           intros a Ha; exists kS; split; [exact IkS'| lia]| reflexivity| intros b Hb; left; exact Hb|
           rewrite DE; reflexivity| rewrite DE; reflexivity| rewrite DE; cbn; lia]. }
      refine (conj INV' (conj _ (conj SFR' (conj IMG' (conj BACK' (conj LC' (conj _ (conj _ MSG')))))))).
      - rewrite DE. cbn. exact HALJ.
      - apply KEEP; [lia| cbn [cells_size csize]; lia| exact C28].
      - apply KEEP; [lia| cbn [cells_size csize]; lia| exact C120]. }
     
    assert (TJ : forall (FR : list N) (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32)
                   (raJ t0J t1J t2J a0J a1J a2J a3J a4J a5J a6J a7J t3J t4J t5J t6J : word) (FJ : bvmap 5 word),
      JF FR m st d LBL fc -> ~ In (gz_path_blk g2) FR -> (forall bm sm, gz_msg g2 = GzMsg bm sm -> ~ In bm FR) ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzcwSeqP_d1.cw_k3 ret1 g2 hk) d) st
        (GzCloseS.gzclose_post_s PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
           GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL0 lo m0
           (GzCloseS.gzc_L GzCallConcP.gzc_bmap d0 LBL0) p g0 B)
        (MS (mkR raJ (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0J t1J t2J (Z_to_bv 64 p) (Z_to_bv 64 ret1)
                 a0J a1J a2J a3J a4J a5J a6J a7J s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3J t4J t5J t6J)
            FJ (Z_to_bv 64 (AddrPS.f_gzclose_w + 136)) fc None m (seg_rom PS))).
    { intros FR m st d LBL fc raJ t0J t1J t2J a0J a1J a2J a3J a4J a5J a6J a7J t3J t4J t5J t6J FJ J PNF MNF.
      unfold JF in J. destruct J as (INVJ & HALJ & SFR & IMG & BACK & LC & C28 & C120 & MSGJ).
      destruct (IMG _ kS ltac:(left; reflexivity) SFR LkSF) as (LkS & IkS & LKS).
      destruct (IMG _ kp ltac:(right; left; reflexivity) PNF LkpF) as (Lkp & Ikp & LKp).
      apply (tail_join m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 m st d LBL fc
               g2 ret1 raJ t0J t1J t2J a0J a1J a2J a3J a4J a5J a6J a7J t3J t4J t5J t6J FJ kS kp pa ma).
      - exact Hp.
      - exact HTg.
      - exact PRE0.
      - exact MU1.
      - exact WM1.
      - exact INVJ.
      - rewrite HALJ. exact HTB.
      - exact R1R.
      - lia.
      - lia.
      - exact ESELF.
      - exact LkS.
      - exact AkS.
      - exact SkS.
      - exact IkS.
      - exact LKS.
      - exact Lkp.
      - exact Akp.
      - exact Ikp.
      - exact LKp.
      - exact PNS.
      - intros b k Hb Lk. exact (APF b k Hb (BACK _ _ (OWNB _ Hb) Lk)).
      - intros b1 b2 k1 k2 H1 H2 L1 L2 E. exact (INJF b1 b2 k1 k2 H1 H2 (BACK _ _ H1 L1) (BACK _ _ H2 L2) E).
      - exact P_NM.
      - exact S_NM.
      - intros b k Hb Lk Hk0. exact (E2 b k Hb (BACK _ _ Hb Lk) Hk0).
      - rewrite E1. exact LkSF.
      - exact LC.
      - eapply (rw_cells_at PS m (p + 28) [] [_] _ (p + 28) C28). cbn. lia.
      - eapply (rw_cells_at PS m (p + 28) [_] [_] _ (p + 32) C28). cbn. lia.
      - eapply (rw_cells_at PS m (p + 120) [] [_] _ (p + 120) C120). cbn. lia.
      - eapply (rw_cells_at PS m (p + 120) [_; _] [_] _ (p + 128) C120). cbn. lia.
      - exact MSGJ.
      - unfold GzCloseCalleeS.ids_listed, GzCloseCalleeS.msg_frees.
        destruct (gz_msg_freed g2) as [bm|] eqn:EF.
        + assert (EMb : exists sm, gz_msg g2 = GzMsg bm sm).
          { unfold gz_msg_freed in EF. destruct (gz_msg g2) as [|b' sm]; [discriminate EF|].
            destruct (gz_err g2 =? Z_MEM_ERROR); [discriminate EF|]. injection EF as <-. exists sm. reflexivity. }
          destruct EMb as (sm & EM).
          destruct (IMGF bm (OWNB _ (in_owned_msg g2 bm sm EM))) as (km & Lkm & _).
          destruct (IMG bm km (OWNB _ (in_owned_msg g2 bm sm EM)) (MNF bm sm EM) Lkm) as (Lkm' & Ikm' & Lum').
          split; [constructor; [intros Hn; inversion Hn| constructor]|].
          intros b [<-|[]]. split; [exact Lum'| exists km; split; [exact Lkm'| exact Ikm']].
        + split; [constructor| intros b []]. }
    destruct (SysState.sys_close (DslZlibS.zt_sys (DState.d_t dF)) (DslZlibS.zt_errno (DState.d_t dF)) (gz_fd g2))
      as [[r e'] sy'] eqn:SC.
    let x := eval vm_compute in (AddrPS.f_gzclose_w + 96) in change (AddrPS.f_gzclose_w + 96) with x.
    pose proof (GzcwInvP_d1.invw_heap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV) as RHF.
    pose proof PRE0 as [_ XP0]. destruct XP0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HAL0 & _).
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
     
    assert (NRS : NoDup (tl (gz_owned g2))) by exact (nodup_app_r [gz_self g2; gz_path_blk g2] _ NDG).
    assert (PNR : ~ In (gz_path_blk g2) (tl (gz_owned g2))).
    { pose proof NDL as N1. unfold gz_blks in N1. cbn [app] in N1.
      apply List.NoDup_cons_iff in N1. destruct N1 as [_ N2]. apply List.NoDup_cons_iff in N2. exact (proj1 N2). }
    assert (TLO : forall b, In b (tl (gz_owned g2)) -> In b (gz_owned g2)) by (intros b H; right; exact H).
    destruct (Z.eq_dec (gz_size g2) 0) as [SZ0|SZN].
    -  
      to_evtP. zstep. rewrite (sx32_small (gz_size g2) ltac:(lia)). zstep. br_t K. apply evt_done.
      unfold GzcwSeqP_d1.cw_k2. rewrite SZ0. cbn [Z.eqb].
      change (fun hk : GH => ZIface.sbind (ZIface.sret tt) (fun _ => GzcwSeqP_d1.cw_k3 ret1 g2 hk))
        with (fun hk : GH => GzcwSeqP_d1.cw_k3 ret1 g2 hk).
      eapply (TJ [] mF stF dF LBLF fcF); [exact JF0| intros []| intros _ _ _ []].
    -  
      destruct (WZN SZN) as (SZW & (bin & sin & EIN & _ & _) & _ & WD1 & WD0).
      assert (BT : gz_bufs g2 = true) by (unfold gz_bufs; rewrite (proj2 (Z.eqb_neq _ _) SZN); reflexivity).
      destruct (BUFS BT) as (BOI & BOO).
      rewrite EIN in BOI. destruct BOI as ((kin & Lkin & Akin & Skin) & _).
      destruct (GzCallConcP.gzc_rheap_below stF (LB ++ LBLF) mF kin RHF
                  (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lkin)))) as (KI0 & KIm & KI1).
      assert (NRI : NoDup ([bin] ++ tl (tl (gz_owned g2)))).
      { pose proof NRS as N. unfold gz_owned, gz_blks in N |- *. rewrite EIN in N |- *. cbn [tl app] in N |- *. exact N. }
      assert (BIN_T : In bin (tl (gz_owned g2))).
      { unfold gz_owned, gz_blks. cbn [tl app]. rewrite EIN. left. reflexivity. }
      assert (OWI : In bin (gz_owned g2)) by exact (TLO _ BIN_T).
      assert (BIP : bin <> gz_path_blk g2) by (intros E; apply PNR; rewrite <- E; exact BIN_T).
      assert (MIN : forall bm sm, gz_msg g2 = GzMsg bm sm -> bm <> bin).
      { intros bm sm EM E. apply (nodup_app_disj [bin] _ bin NRI ltac:(left; reflexivity)). rewrite <- E.
        unfold gz_owned, gz_blks. rewrite EIN. cbn [tl app].
        apply in_or_app; right. rewrite EM. apply in_or_app; left. left. reflexivity. }
      to_evtP. zstep. rewrite (sx32_small (gz_size g2) ltac:(clear - SZW WW2 RSZ; lia)). zstep.
      br_f_by K ltac:(clear - K SZN RSZ; lia). zstep.
      rewrite (sx32_small (gz_direct g2) ltac:(clear - RDI; lia)). zstep.
      destruct WD as [D0|D1].
      +  
        br_f_by K2 ltac:(clear - K2 D0; lia).
        destruct (WD0 D0) as (bout & os & z & ds & q & EOUT & _ & _ & EST & _).
        rewrite EOUT in BOO. destruct BOO as ((kout & LkoutF & Akout & Skout) & _).
        destruct (GzCallConcP.gzc_rheap_below stF (LB ++ LBLF) mF kout RHF
                    (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ LkoutF)))) as (KO0 & KOm & KO1).
        destruct (GzCallConcP.gzc_rheap_below stF (LB ++ LBLF) mF kS RHF
                    (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ LkSF)))) as (KS0 & KSm & KS1).
        pose proof (proj1 (proj1 (proj2 WX) z ds EST)) as DSC.
         
        assert (NRI2 : NoDup (bin :: bout :: ((match gz_msg g2 with GzNoMsg => [] | GzMsg b _ => [b] end)
                                              ++ gz_def_blks ds))).
        { pose proof NRS as N. unfold gz_owned, gz_blks in N. rewrite EIN, EOUT, EST in N.
          cbn [tl app gz_strm_blks] in N. exact N. }
        assert (PNR2 : ~ In (gz_path_blk g2) (bin :: bout :: ((match gz_msg g2 with GzNoMsg => [] | GzMsg b _ => [b] end)
                                                             ++ gz_def_blks ds))).
        { pose proof PNR as N. unfold gz_owned, gz_blks in N. rewrite EIN, EOUT, EST in N.
          cbn [tl app gz_strm_blks] in N. exact N. }
        assert (BIX := nodup_cons_notin _ _ NRI2).
        assert (NRO := nodup_app_r [bin] _ NRI2).
        assert (BOX := nodup_cons_notin _ _ NRO).
        assert (NRM := nodup_app_r [bout] _ NRO).
        assert (NDdef : NoDup (gz_def_blks ds)) by exact (nodup_app_r _ _ NRM).
        assert (MDF : forall bm sm, gz_msg g2 = GzMsg bm sm -> ~ In bm (gz_def_blks ds)).
        { intros bm sm EM H. pose proof NRM as N. rewrite EM in N. exact (nodup_cons_notin _ _ N H). }
        assert (MOT : forall bm sm, gz_msg g2 = GzMsg bm sm -> bm <> bout).
        { intros bm sm EM E. apply BOX. rewrite <- E, EM. left. reflexivity. }
        assert (OWO : In bout (gz_owned g2)) by exact (in_owned_out g2 bout os EOUT).
        assert (DFO : forall b, In b (gz_def_blks ds) -> In b (gz_owned g2)).
        { intros b Hb. apply in_owned_strm. rewrite EST. exact Hb. }
        assert (IkSF : In kS LBLF).
        { destruct (IMGF _ ltac:(left; reflexivity)) as (k0 & Lk0 & Ik0). rewrite LkSF in Lk0. injection Lk0 as <-.
          exact Ik0. }
         
        zstep. zstep. apply evt_done.
        unfold GzcwSeqP_d1.cw_k2. rewrite (proj2 (Z.eqb_neq _ _) SZN), D0. cbn [Z.eqb]. rewrite EIN, EOUT, EST.
        eapply zseq_cps with (l2 := [ZHooksD.ZF (gz_self g2); ZHooksD.ZF (gz_path_blk g2)] ++ msglog g2).
        { exact (run_sb _ _ _ _ _ [] z ds bout os bin sin DSC). }
        { intros l. exact (runw_k3 _ _ _ _ _ l g2 ret1 r e' sy' SC). }
        eapply zseq_cps with (l2 := [ZHooksD.ZF bin]).
        { exact (run_eo _ _ _ _ _ [] z ds bout os DSC). }
        { intros l. exact (run_free _ _ _ _ _ l bin). }
        eapply zseq_cps with (l2 := [ZHooksD.ZF bout]).
        { exact (run_dend _ _ _ _ _ [] z ds DSC). }
        { intros l. exact (run_free _ _ _ _ _ l bout). }
        eapply implM_mono.
        { eapply HDEND with (LB := LB) (LBL := LBLF) (lo := lo) (B := B) (pv := p + 136) (z := z) (ds := ds).
          - first [ rewrite unsigned_lit by lia; lia
                  | rewrite (unsigned_lit p) by lia; rewrite unsigned_lit by lia; lia ].
          - unfold gz_strm_ok in SOK. rewrite EST in SOK. exact (proj1 SOK).
          - exact DSC.
          - unfold GzCloseCalleeS.ids_listed. split; [exact NDdef|].
            intros b Hb. destruct (IMGF b (OWNB _ (DFO b Hb))) as (k & Lk & Ik).
            split; [exact (bmap_lookup _ _ _ _ Lk)| exists k; split; [exact Lk| exact Ik]].
          - exists kS. split; [exact IkSF|]. split; [lia|]. split; [lia|].
            intros b Hb Lb. apply SNO.
            rewrite <- (INJF b (gz_self g2) kS kS (OWNB _ (DFO b Hb)) ltac:(left; reflexivity) Lb LkSF eq_refl).
            exact (DFO b Hb).
          - eapply GzcwInvP_d1.invw_pre;
              [exact (proj1 HDDE)| exact (proj2 HDDE)| lia| exact INV| unfold GzCloseM.GZCLOSE_TICKS_S in *; lia|
               rewrite unsigned_lit by lia; reflexivity]. }
        intros [u1 d1] st1 ms1 (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d
                                & F1 & fc1 & m2 & LBL1 & E1' & CP1 & FP1 & _).
        subst ms1. cbn [snd fst]. cbv beta.
        match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
          replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
        destruct FP1 as (DE1 & LK1 & LS1 & BK1).
        assert (JF1 : JF ([] ++ gz_def_blks ds) m2 st1 d1 LBL1 fc1).
        { eapply (JSTEP [] (gz_def_blks ds) mF stF dF LBLF fcF m2 st1 d1 LBL1 fc1 _ JF0);
            [| | | | exact CP1| exact DE1| exact LK1| exact LS1| exact BK1].
          - exact DFO.
          - exact MDF.
          - intros a [H|H]; [left; exact H| right; lia].
          - intros b k Hb Lk a Ha. left. exists b, k. split; [exact Hb| split; [exact Lk| exact Ha]]. }
        pose proof JF1 as JF1'. unfold JF in JF1'. destruct JF1' as (INV1 & HAL1 & _ & IMG1 & _ & _ & C28m2 & _).
        assert (NOD : ~ In bout ([] ++ gz_def_blks ds)).
        { intros H. apply BOX. apply in_or_app; right. exact H. }
        destruct (IMG1 bout kout (OWNB _ OWO) NOD LkoutF) as (Lko1 & Iko1 & Luo1).
         
        to_evtP. zstep. zstep. apply evt_done.
        change (fun hk : GH => GzCloseM.gzc_free_buf hk (Some (bout, os))) with (fun hk : GH => ZHooksS.gh_free hk bout).
        eapply implM_mono.
        { eapply HFREE with (LB := LB) (LBL := LBL1) (lo := lo) (B := B) (b := bout) (k := kout).
          - unfold GzCloseCalleeS.ids_listed. split.
            + constructor; [intros Hn; inversion Hn| constructor].
            + intros b [<-|[]]. split; [exact Luo1| exists kout; split; [exact Lko1| exact Iko1]].
          - exact Lko1.
          - rewrite unsigned_lit by (clear - Akout KO0 KOm KO1 HA0 HA1; lia). symmetry. exact Akout.
          - eapply GzcwInvP_d1.invw_pre;
              [exact (proj1 HDFR)| exact (proj2 HDFR)| lia| exact INV1|
               rewrite HAL1; unfold GzCloseM.GZCLOSE_TICKS_S in *; lia| rewrite unsigned_lit by lia; reflexivity]. }
        intros [u2 d2] st2 ms2 (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e
                                & F2 & fc2 & m3 & LBL2 & E2' & CP2 & FP2 & _).
        subst ms2. cbn [snd fst]. cbv beta.
        match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
          replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
        destruct FP2 as (DE2 & LK2 & LS2 & BK2).
        assert (JF2 : JF (([] ++ gz_def_blks ds) ++ [bout]) m3 st2 d2 LBL2 fc2).
        { eapply (JSTEP ([] ++ gz_def_blks ds) [bout] m2 st1 d1 LBL1 fc1 m3 st2 d2 LBL2 fc2 _ JF1);
            [| | | | exact CP2| exact DE2| exact LK2| exact LS2| exact BK2].
          - intros b [<-|[]]. exact OWO.
          - intros bm sm EM [E|[]]. exact (MOT bm sm EM (eq_sym E)).
          - intros a XA. left. exact XA.
          - intros b k Hb Lk a Ha. exists b, k. split; [exact Hb| split; [exact Lk| exact Ha]]. }
        pose proof JF2 as JF2'. unfold JF in JF2'. destruct JF2' as (INV2 & HAL2 & _ & IMG2 & _ & _ & C28m3 & _).
        assert (NID : ~ In bin (([] ++ gz_def_blks ds) ++ [bout])).
        { intros H. apply BIX. apply in_app_or in H. destruct H as [H|[H|[]]].
          - right. apply in_or_app; right. exact H.
          - left. exact H. }
        destruct (IMG2 bin kin (OWNB _ OWI) NID Lkin) as (Lki2 & Iki2 & Lui2).
         
        to_evtP. zstep. zstep. apply evt_done.
        change (fun hk : GH => GzCloseM.gzc_free_buf hk (Some (bin, sin))) with (fun hk : GH => ZHooksS.gh_free hk bin).
        eapply implM_mono.
        { eapply HFREE with (LB := LB) (LBL := LBL2) (lo := lo) (B := B) (b := bin) (k := kin).
          - unfold GzCloseCalleeS.ids_listed. split.
            + constructor; [intros Hn; inversion Hn| constructor].
            + intros b [<-|[]]. split; [exact Lui2| exists kin; split; [exact Lki2| exact Iki2]].
          - exact Lki2.
          - rewrite unsigned_lit by (clear - Akin KI0 KIm KI1 HA0 HA1; lia). symmetry. exact Akin.
          - eapply GzcwInvP_d1.invw_pre;
              [exact (proj1 HDFR)| exact (proj2 HDFR)| lia| exact INV2|
               rewrite HAL2; unfold GzCloseM.GZCLOSE_TICKS_S in *; lia| rewrite unsigned_lit by lia; reflexivity]. }
        intros [u3 d3] st3 ms3 (t0f & t1f & t2f & a0f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f
                                & F3 & fc3 & m4 & LBL3 & E3' & CP3 & FP3 & _).
        subst ms3. cbn [snd fst]. cbv beta.
        match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
          replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
        destruct FP3 as (DE3 & LK3 & LS3 & BK3).
        assert (JF3 : JF ((([] ++ gz_def_blks ds) ++ [bout]) ++ [bin]) m4 st3 d3 LBL3 fc3).
        { eapply (JSTEP (([] ++ gz_def_blks ds) ++ [bout]) [bin] m3 st2 d2 LBL2 fc2 m4 st3 d3 LBL3 fc3 _ JF2);
            [| | | | exact CP3| exact DE3| exact LK3| exact LS3| exact BK3].
          - intros b [<-|[]]. exact OWI.
          - intros bm sm EM [E|[]]. exact (MIN bm sm EM (eq_sym E)).
          - intros a XA. left. exact XA.
          - intros b k Hb Lk a Ha. exists b, k. split; [exact Hb| split; [exact Lk| exact Ha]]. }
        eapply (TJ ((([] ++ gz_def_blks ds) ++ [bout]) ++ [bin]) m4 st3 d3 LBL3 fc3); [exact JF3| |].
        * intros H. apply PNR2. rewrite app_nil_l in H. apply in_app_or in H. destruct H as [H|[H|[]]].
          -- apply in_app_or in H. destruct H as [H|[H|[]]].
             ++ right. right. apply in_or_app; right. exact H.
             ++ right. left. exact H.
          -- left. exact H.
        * intros bm sm EM H. rewrite app_nil_l in H. apply in_app_or in H. destruct H as [H|[H|[]]].
          -- apply in_app_or in H. destruct H as [H|[H|[]]].
             ++ exact (MDF bm sm EM H).
             ++ exact (MOT bm sm EM (eq_sym H)).
          -- exact (MIN bm sm EM (eq_sym H)).
      +  
        br_t_by K2 ltac:(clear - K2 D1; lia). zstep. zstep. apply evt_done.
        unfold GzcwSeqP_d1.cw_k2. rewrite (proj2 (Z.eqb_neq _ _) SZN), D1. cbn [Z.eqb Pos.eqb]. rewrite EIN.
        eapply zseq_cps with (l2 := [ZHooksD.ZF (gz_self g2); ZHooksD.ZF (gz_path_blk g2)] ++ msglog g2).
        { reflexivity. }
        { intros l. exact (runw_k3 _ _ _ _ _ l g2 ret1 r e' sy' SC). }
        change (fun hk : GH => ZIface.sbind (ZIface.sret tt) (fun _ => GzCloseM.gzc_free_buf hk (Some (bin, sin))))
          with (fun hk : GH => ZHooksS.gh_free hk bin).
        eapply implM_mono.
        { eapply HFREE with (LB := LB) (LBL := LBLF) (lo := lo) (B := B) (b := bin) (k := kin).
          - unfold GzCloseCalleeS.ids_listed. split.
            + constructor; [intros Hn; inversion Hn| constructor].
            + intros b [<-|[]]. split; [exact (bmap_lookup _ _ _ _ Lkin)|].
              exists kin. split; [exact Lkin| exact (LibBlkMap.bmap_In _ _ _ _ Lkin)].
          - exact Lkin.
          - rewrite unsigned_lit by (clear - Akin KI0 KIm KI1 HA0 HA1; lia). symmetry. exact Akin.
          - eapply GzcwInvP_d1.invw_pre;
              [exact (proj1 HDFR)| exact (proj2 HDFR)| lia| exact INV| unfold GzCloseM.GZCLOSE_TICKS_S in *; lia|
               rewrite unsigned_lit by lia; reflexivity]. }
        intros [u1 d1] st1 ms1 (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d
                                & F1 & fc1 & m2 & LBL1 & E1' & CP1 & FP1 & _).
        subst ms1. cbn [snd fst]. cbv beta.
        match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
          replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
        destruct FP1 as (DE1 & LK1 & LS1 & BK1).
        assert (JF1 : JF ([] ++ [bin]) m2 st1 d1 LBL1 fc1).
        { eapply (JSTEP [] [bin] mF stF dF LBLF fcF m2 st1 d1 LBL1 fc1 _ JF0);
            [| | | | exact CP1| exact DE1| exact LK1| exact LS1| exact BK1].
          - intros b [<-|[]]. exact OWI.
          - intros bm sm EM [E|[]]. exact (MIN bm sm EM (eq_sym E)).
          - intros a XA. left. exact XA.
          - intros b k Hb Lk a Ha. exists b, k. split; [exact Hb| split; [exact Lk| exact Ha]]. }
        eapply (TJ ([] ++ [bin]) m2 st1 d1 LBL1 fc1); [exact JF1| |].
        * intros [E|[]]. exact (BIP E).
        * intros bm sm EM [E|[]]. exact (MIN bm sm EM (eq_sym E)).
  Qed.
End GzcwTailProof.
