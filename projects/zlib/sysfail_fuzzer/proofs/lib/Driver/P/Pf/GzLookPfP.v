(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadCalleeS GzMallocCalleeS GzCloseCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP GzBmapLawsP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun GzBoundS
  GzRdSFuel GzRunFacts GzErrorRun GzReadRunPf GzRunS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP GzKeepSeqP ZliftSeqDP GzFpKeepP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadLfrS GzRdErrno GzReadCarS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCstoreP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadPW2C.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadCalleeNS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzAvailSegP GzLookSegP GzLookSegGP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require RehostTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateSync InflateCarReq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadFrameP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadUiPf GzReadCalleeMNB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRpresFreshP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBmapHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GZ_STR_OUT_RO_lawS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRheapRoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLookAllocP.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).

Local Lemma ulit : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z Hz. rewrite unsigned_lit by lia. reflexivity. Qed.
Local Lemma cells_field : forall m A cs n, rw_cells psegsS m A cs ->
  rw_cells psegsS m (A + Z.of_nat (cells_size (firstn n cs))) (firstn 1 (skipn n cs)).
Proof.
  intros m A cs n H. rewrite <- (firstn_skipn n cs) in H.
  destruct (GzLoadWalkKitP.pf_rw_cells_split2 psegsS m A _ _ H) as [_ H2].
  rewrite <- (firstn_skipn 1 (skipn n cs)) in H2.
  destruct (GzLoadWalkKitP.pf_rw_cells_split2 psegsS m _ _ _ H2) as [H3 _]. exact H3.
Qed.
Local Lemma cells_munch_nil : forall m m' A cs, rw_cells psegsS m A cs -> munch [] m m' -> wmono psegsS m m' ->
  rw_cells psegsS m' A cs.
Proof.
  intros m m' A cs C MU WM.
  apply (DrvAgree.rw_cells_magree psegsS _ m m' _ _ (DrvAgree.magree_of_munch psegsS _ m m' MU WM) C).
  intros a Ha. cbn [Frame.outside]. exact I.
Qed.
Local Lemma cells_munch_below : forall m m' A cs q h, rw_cells psegsS m A cs -> munch [(q, h)] m m' -> wmono psegsS m m' ->
  A + Z.of_nat (cells_size cs) <= q -> rw_cells psegsS m' A cs.
Proof.
  intros m m' A cs q h C MU WM HA.
  apply (DrvAgree.rw_cells_magree psegsS _ m m' _ _ (DrvAgree.magree_of_munch psegsS _ m m' MU WM) C).
  intros a Ha. cbn [Frame.outside]. split; [lia | exact I].
Qed.
Local Lemma callee_seq_keU : forall (segs : list Segment) {A B : Type}
    (m1 : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
    (m2 : A -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS B)
    (n : A -> Z) (NB : Z) (jj : Z) (own : list N) (R : A -> list N -> Prop)
    (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st : PState)
    (Q1 : A * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop)
    (Q : B * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop) (ms : machine_state),
  GzRunFacts.gz_runLd n jj ZHooksD.G0 m1 own R ->
  (forall a, n a <= NB) ->
  (forall a, GzRunFacts.gz_lfr ZHooksD.G0 (m2 a)) ->
  (forall a kept gh, R a kept -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
     exists b gh2, m2 a (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (b, gh2)
                   /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh) ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  List.NoDup own -> incl own (map fst (DState.d_blocks d)) -> List.NoDup (map fst (DState.d_blocks d)) ->
  Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
  0 <= DState.d_alloc_n d -> DState.d_alloc_n d + NB <= 2^32 ->
  implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st Q1 ms ->
  (forall a es d1 st1 ms1 (gh1 : ZHooksS.zgS),
     m1 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (a, gh1) ->
     DslZlibS.zt_errno (DState.d_t d1) = ZHooksS.gs_errno gh1 ->
     DslZlibS.zt_sys (DState.d_t d1) = ZHooksS.gs_sys gh1 ->
     R a (GzRunS.gz_kept own es) -> GzRunS.gz_events_ok (DState.d_alloc_n d) own [] es ->
     Z.of_nat (GzRunS.gz_ntick es) <= n a ->
     DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es ->
     DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
     GzKeepSeqP.gz_oldkeep d d1 ->
     Q1 (a, d1) st1 ms1 ->
     implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 a) d1) st1 Q ms1) ->
  implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d)
    st Q ms.
Proof.
  intros segs A B m1 m2 n NB jj own R d st Q1 Q ms RUN HNB LFR TOT SW NDO INC ND LT T0 TR Hi HC.
  assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact SW.
  destruct (RUN (ZHooksS.gs0 d) SW0) as (a1 & gh1 & es & Erun & Elog & Esch & Ecfg & EOK & Etk & Ent & _ & _ & SW1 & HR).
  pose proof (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free segs _ ZHooksD.G0 m1 NB d own st Q1 ms a1 gh1 es Erun
                ltac:(rewrite Elog; cbn [ZHooksS.gs0 ZHooksS.gs_log]; apply app_nil_r)
                EOK ltac:(pose proof (HNB a1); lia) NDO INC ND LT T0 TR Hi) as Hi'.
  destruct gh1 as [u1 sch1 cfg1 y1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in Esch, Ecfg, Etk, SW1, EOK.
  subst sch1 cfg1.
  destruct (TOT a1 _ (ZHooksS.mkGS u1 (DState.d_sched32 d) (DState.d_cfg d) y1 e1 []) HR SW1) as (a2 & gh2 & E2 & S2 & C2).
  destruct gh2 as [u2 sch2 cfg2 y2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
  assert (E2l : forall l, m2 a1 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.mkGS u1 (DState.d_sched32 d) (DState.d_cfg d) y1 e1 l)
                          = Prog.MRet (a2, ZHooksS.mkGS u2 (DState.d_sched32 d) (DState.d_cfg d) y2 e2 (l2 ++ l))).
  { intros l. exact (LFR a1 _ _ _ E2 l). }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free segs _ _ ZHooksD.G0 m1 m2 d a1 u1 y1 e1 l1 a2 u2 y2 e2 l2 st _ Q ms
           Erun E2l Hi').
  intros d1 st1 ms1 [HQ1 OKP] Ean Esc1 Ecf1 Edt _.
  apply (HC a1 es d1 st1 ms1 (ZHooksS.mkGS u1 (DState.d_sched32 d) (DState.d_cfg d) y1 e1 l1) Erun
           ltac:(rewrite Edt; reflexivity) ltac:(rewrite Edt; reflexivity) HR EOK Ent).
  - rewrite Ean. exact Etk.
  - exact Esc1.
  - exact Ecf1.
  - rewrite Edt. exact SW1.
  - exact OKP.
  - exact HQ1.
Qed.
Local Lemma errx_fp : forall L p g a, base.NoDup (gz_blks g) -> GzOpenS.gz_error_x L p g a -> gzfp L p g a.
Proof.
  intros L p g a ND [H | [H | (b & Eb & (b' & k & Ib' & Lb & Rk))]]; [left; lia | left; lia |].
  destruct Ib' as [<- | []].
  unfold GzStateS.gz_msg_freed in Eb.
  destruct (GzStateS.gz_msg g) as [| b0 s0] eqn:EM; [discriminate Eb |].
  destruct (gz_err g =? ZIface.Z_MEM_ERROR); [discriminate Eb |]. injection Eb as <-.
  assert (IT : In b0 (gz_path_blk g :: (match gz_in g with Some (b, _) => [b] | None => [] end
                 ++ match gz_out g with Some (b, _) => [b] | None => [] end
                 ++ match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end
                 ++ gz_strm_blks (gz_strm g)))).
  { right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. rewrite EM. left. reflexivity. }
  right. exists b0, k. split; [unfold gz_blks; right; exact IT |].
  split; [| split; [exact Lb | exact Rk]].
  intros E. apply NoDup_ListNoDup in ND. unfold gz_blks in ND. cbn [app] in ND.
  apply NoDup_cons_iff in ND. destruct ND as [NI _]. apply NI. rewrite <- E. exact IT.
Qed.
Local Lemma fp_in_blks : forall L p g (LBx : list block) a, gz_in_heap L g LBx -> blk_is L (gz_self g) p 248 ->
  gzfp L p g a -> GzCallP.gz_in_blks LBx a.
Proof.
  intros L p g LBx a (_ & HIN & _) (k & Hk & Ha & Hs) [H | (b & k' & Ib & _ & Lb & R)].
  - destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Ik0).
    rewrite Hk in Hk0. injection Hk0 as <-. exists k. split; [exact Ik0 | lia].
  - destruct (HIN b Ib) as (k0 & Hk0 & Ik0). rewrite Lb in Hk0. injection Hk0 as <-. exists k'. exact (conj Ik0 R).
Qed.
Local Lemma in_heap_app : forall L g (LB LBL : list block), gz_in_heap L g LBL -> gz_in_heap L g (LB ++ LBL).
Proof.
  intros L g LB LBL (N0 & HIN & U). split; [exact N0 | split; [| exact U]].
  intros b Hb. destruct (HIN b Hb) as (k & Hk & Ik). exists k. split; [exact Hk | apply in_or_app; right; exact Ik].
Qed.

 
Local Lemma cells_piece : forall m A cs i n, rw_cells psegsS m A cs ->
  rw_cells psegsS m (A + Z.of_nat (cells_size (firstn i cs))) (firstn n (skipn i cs)).
Proof.
  intros m A cs i n H. rewrite <- (firstn_skipn i cs) in H.
  destruct (GzLoadWalkKitP.pf_rw_cells_split2 psegsS m A _ _ H) as [_ H2].
  rewrite <- (firstn_skipn n (skipn i cs)) in H2.
  destruct (GzLoadWalkKitP.pf_rw_cells_split2 psegsS m _ _ _ H2) as [H3 _]. exact H3.
Qed.

 
Local Lemma cells_4bytes : forall m A (l : list Z) n, rw_cells psegsS m A [CB n (zbytes l)] -> length l = n ->
  (4 <= n)%nat ->
  exists c0 c1 c2 c3 rest, l = c0 :: c1 :: c2 :: c3 :: rest
    /\ rw_cells psegsS m A [CB 1 [Z_to_bv 8 c0]; CB 1 [Z_to_bv 8 c1]; CB 1 [Z_to_bv 8 c2]; CB 1 [Z_to_bv 8 c3]].
Proof.
  intros m A l n C Hl Hn. destruct l as [|c0 [|c1 [|c2 [|c3 rest]]]]; cbn [length] in Hl; try lia.
  exists c0, c1, c2, c3, rest. split; [reflexivity |].
  assert (C2 : rw_cells psegsS m A ([CB 1 [Z_to_bv 8 c0]; CB 1 [Z_to_bv 8 c1]; CB 1 [Z_to_bv 8 c2];
                                      CB 1 [Z_to_bv 8 c3]] ++ [CB (n - 4) (zbytes rest)])).
  { apply (GzLoadWalkKitP.pf_rw_cells_rebytes psegsS m A _ _ C).
    - cbn [app cells_wf cell_wf]. unfold zbytes. rewrite length_map.
      split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [lia | exact I]]]]].
    - reflexivity. }
  exact (proj1 (GzLoadWalkKitP.pf_rw_cells_split2 psegsS m A _ _ C2)).
Qed.

 
Local Lemma join_at : forall m A B cs1 cs2, rw_cells psegsS m A cs1 -> B = A + Z.of_nat (cells_size cs1) ->
  rw_cells psegsS m B cs2 -> rw_cells psegsS m A (cs1 ++ cs2).
Proof. intros m A B cs1 cs2 H1 -> H2. exact (GzLoadWalkKitP.pf_rw_cells_join2 psegsS m A cs1 cs2 H1 H2). Qed.

 
Local Lemma cells_keep : forall (P : Z -> Prop) m m' A cs, DrvAgree.magree psegsS P m m' ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> P a) -> rw_cells psegsS m A cs -> rw_cells psegsS m' A cs.
Proof. intros P m m' A cs MG HP C. exact (DrvAgree.rw_cells_magree psegsS P m m' A cs MG C HP). Qed.

 
 
 
 
Local Definition fb_ok (fd : Z) (s : SysState.sysS) : Prop :=
  SysState.desc_of s fd <> None -> SysState.s_size s <= GzReadM.GZ_RD_FILE_MAX.
Local Definition fkeep {A : Type} (fd : Z) (m : ZIface.SM ZHooksS.zgS A) : Prop :=
  forall gh a gh', fb_ok fd (ZHooksS.gs_sys gh) -> m gh = Prog.MRet (a, gh') -> fb_ok fd (ZHooksS.gs_sys gh').

Local Lemma fk_ret : forall {A : Type} fd (a : A), fkeep fd (ZIface.sret a).
Proof. intros A fd a gh a' gh' R E. unfold ZIface.sret in E. injection E as _ <-. exact R. Qed.

Local Lemma fk_bind : forall {A B : Type} fd (m : ZIface.SM ZHooksS.zgS A) (k : A -> ZIface.SM ZHooksS.zgS B),
  fkeep fd m -> (forall a, fkeep fd (k a)) -> fkeep fd (ZIface.sbind m k).
Proof.
  intros A B fd m k Hm Hk gh b gh2 R E. unfold ZIface.sbind in E.
  destruct (m gh) as [[a gh1]|bs k'|c|k'] eqn:E1; cbn [Prog.mbind fst snd] in E; try discriminate.
  exact (Hk a _ _ _ (Hm _ _ _ R E1) E).
Qed.

Local Lemma fk_alloc : forall fd garb req, fkeep fd (ZHooksS.tramp_alloc req garb).
Proof.
  intros fd garb req gh a gh' R E. unfold ZHooksS.tramp_alloc in E. cbv zeta in E.
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as _ <-; exact R.
Qed.
Local Lemma fk_free : forall fd b, fkeep fd (ZHooksS.tramp_free b).
Proof. intros fd b gh a gh' R E. unfold ZHooksS.tramp_free in E. injection E as _ <-. exact R. Qed.

 
Local Lemma sys_read_size : forall s e fd n bn, SysState.s_size (snd (SysState.sys_read s e fd n bn)) = SysState.s_size s.
Proof.
  intros s e fd n bn. unfold SysState.sys_read.
  destruct (SysState.tick s SysState.K_READ) as [en s1] eqn:ET. cbv beta iota.
  assert (S1 : SysState.s_size s1 = SysState.s_size s).
  { unfold SysState.tick in ET. cbv zeta in ET. injection ET as _ <-. reflexivity. }
  destruct (SysState.desc_of s1 fd) as [d|]; cbv zeta; [|exact S1].
  repeat (match goal with |- context [if ?c then _ else _] => destruct c end); exact S1.
Qed.

Local Lemma sys_read_fb : forall s e fd n bn, fb_ok fd s -> fb_ok fd (snd (SysState.sys_read s e fd n bn)).
Proof.
  intros s e fd n bn H. pose proof (sys_read_size s e fd n bn) as SZ. unfold fb_ok in *. rewrite SZ.
  intros HD. apply H. revert HD. unfold SysState.sys_read.
  destruct (SysState.tick s SysState.K_READ) as [en s1] eqn:ET. cbv beta iota.
  assert (D1 : SysState.desc_of s1 fd = SysState.desc_of s fd).
  { unfold SysState.tick in ET. cbv zeta in ET. injection ET as _ <-. reflexivity. }
  rewrite <- D1. destruct (SysState.desc_of s1 fd) as [d|] eqn:ED; [intros _; discriminate|].
  cbn [snd]. rewrite ED. exact (fun X => X).
Qed.

Local Lemma fk_read : forall fd n, fkeep fd (ZHooksS.sys_read_step fd n).
Proof.
  intros fd n gh a gh' R E. unfold ZHooksS.sys_read_step in E.
  pose proof (sys_read_fb (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false R) as X.
  destruct (SysState.sys_read (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false) as [[[r e'] bs] s'].
  cbn [snd] in X. injection E as _ <-. exact X.
Qed.

Local Lemma fk_malloc : forall fd garb n, fkeep fd (ZHooksS.gh_malloc (ZHooksS.hooksS garb) n).
Proof. intros fd garb n. exact (fk_alloc fd garb n). Qed.
Local Lemma fk_hfree : forall fd garb b, fkeep fd (ZHooksS.gh_free (ZHooksS.hooksS garb) b).
Proof. intros fd garb b. exact (fk_free fd b). Qed.
Local Lemma fk_hread : forall fd garb n, fkeep fd (ZHooksS.gh_read (ZHooksS.hooksS garb) fd n).
Proof. intros fd garb n. exact (fk_read fd n). Qed.
Local Lemma fk_errno : forall fd garb, fkeep fd (ZHooksS.gh_errno (ZHooksS.hooksS garb)).
Proof. intros fd garb gh a gh' R E. cbn in E. injection E as _ <-. exact R. Qed.
Local Lemma fk_set_errno : forall fd garb v, fkeep fd (ZHooksS.gh_set_errno (ZHooksS.hooksS garb) v).
Proof. intros fd garb v gh a gh' R E. cbn in E. injection E as _ <-. exact R. Qed.
Local Lemma fk_zalloc : forall fd garb n s, fkeep fd (ZIface.zalloc (ZHooksS.gh_z (ZHooksS.hooksS garb)) n s).
Proof. intros fd garb n s. exact (fk_alloc fd garb (ZHooksD.req_zc n s)). Qed.
Local Lemma fk_zfree : forall fd garb b, fkeep fd (ZIface.zfree (ZHooksS.gh_z (ZHooksS.hooksS garb)) b).
Proof. intros fd garb b. exact (fk_free fd b). Qed.

#[local] Ltac fk_go :=
  repeat (cbv beta iota zeta;
    match goal with
    | |- fkeep _ (ZIface.sret _) => apply fk_ret
    | |- fkeep _ (ZIface.sbind _ _) => apply fk_bind
    | |- fkeep _ (ZIface.zalloc _ _ _) => apply fk_zalloc
    | |- fkeep _ (ZIface.zfree _ _) => apply fk_zfree
    | |- fkeep _ (ZHooksS.gh_malloc _ _) => apply fk_malloc
    | |- fkeep _ (ZHooksS.gh_free _ _) => apply fk_hfree
    | |- fkeep ?fd (ZHooksS.gh_read _ ?fd _) => apply fk_hread
    | |- fkeep _ (ZHooksS.gh_errno _) => apply fk_errno
    | |- fkeep _ (ZHooksS.gh_set_errno _ _) => apply fk_set_errno
    | |- fkeep _ (match ?x with _ => _ end) => destruct x
    | |- forall _, _ => intros ?
    end).

Local Lemma error_fk : forall fd g e m,
  fkeep fd (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g e m).
Proof. intros fd g e m. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h. fk_go. Qed.

Local Lemma load_loop_fk : forall fuel fd len acc,
  fkeep fd (GzReadM.gz_load_loop (ZHooksS.hooksS ZHooksD.G0) fuel fd len acc).
Proof. induction fuel as [|f IH]; intros fd len acc; cbn [GzReadM.gz_load_loop]; fk_go; apply IH. Qed.

Local Lemma load_fk : forall g g0 len, gz_fd g0 = gz_fd g ->
  fkeep (gz_fd g) (GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g0 len).
Proof.
  intros g g0 len E. unfold GzReadM.gz_load_m. rewrite <- E.
  fk_go; first [apply load_loop_fk | apply error_fk].
Qed.

Local Lemma avail_fk : forall g,
  fkeep (gz_fd g) (GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g).
Proof. intros g. unfold GzReadM.gz_avail_m. fk_go; apply load_fk; reflexivity. Qed.

Local Lemma resetH_fk : forall fd st z,
  fkeep fd (InflateSync.inflateResetH_m (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0)) st z).
Proof. intros fd st z. unfold InflateSync.inflateResetH_m, InflateSync.inflateResetH. fk_go. Qed.

 
Local Definition rk {A : Type} (P : A -> Prop) (m : ZIface.SM ZHooksS.zgS A) : Prop :=
  forall gh a gh', m gh = Prog.MRet (a, gh') -> P a.
Local Lemma rk_ret : forall {A : Type} (P : A -> Prop) (a : A), P a -> rk P (ZIface.sret a).
Proof. intros A P a H gh a' gh' E. unfold ZIface.sret in E. injection E as <- _. exact H. Qed.
Local Lemma rk_bind : forall {A B : Type} (Q : A -> Prop) (P : B -> Prop) (m : ZIface.SM ZHooksS.zgS A)
    (k : A -> ZIface.SM ZHooksS.zgS B),
  rk Q m -> (forall a, Q a -> rk P (k a)) -> rk P (ZIface.sbind m k).
Proof.
  intros A B Q P m k Hm Hk gh b gh2 E. unfold ZIface.sbind in E.
  destruct (m gh) as [[a gh1]|bs k'|c|k'] eqn:E1; cbn [Prog.mbind fst snd] in E; try discriminate.
  exact (Hk a (Hm _ _ _ E1) _ _ _ E).
Qed.
Local Lemma rk_true : forall {A : Type} (m : ZIface.SM ZHooksS.zgS A), rk (fun _ => True) m.
Proof. intros A m gh a gh' _. exact I. Qed.

 
Local Definition fps (g' g : gzst) : Prop := gz_fd g' = gz_fd g /\ gz_pos g' = gz_pos g /\ gz_skip g' = gz_skip g.

Local Lemma error_rk : forall g e msg,
  rk (fun g' => fps g' g) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g e msg).
Proof.
  intros g e msg. unfold GzErrorS.gz_error_h.
  apply (rk_bind (fun _ => True)); [apply rk_true | intros _ _].
  destruct msg as [s|].
  - destruct (e =? ZIface.Z_MEM_ERROR) eqn:EM.
    + apply rk_ret. cbv beta. unfold gz_error_m. rewrite EM. split; [|split]; reflexivity.
    + apply (rk_bind (fun _ => True)); [apply rk_true | intros r _].
      apply rk_ret. cbv beta. unfold gz_error_m. rewrite EM.
      destruct (option_map fst r); (split; [|split]; reflexivity).
  - apply rk_ret. split; [|split]; reflexivity.
Qed.

#[local] Ltac fd_close :=
  unfold fps in *;
  cbn [fst snd gz_fd gz_pos gz_skip gz_set_again gz_set_eof gz_set_in gz_set_next_in gz_set_avail_in] in *;
  intuition congruence.

#[local] Ltac rk_go :=
  repeat (cbv beta iota zeta;
    match goal with
    | |- rk _ (ZIface.sret _) => apply rk_ret
    | |- rk _ (ZIface.sbind (GzErrorS.gz_error_h _ ?g _ _) _) =>
        apply (rk_bind (fun g' => fps g' g)); [apply error_rk | intros ? ?]
    | |- rk _ (ZIface.sbind _ _) => apply (rk_bind (fun _ => True)); [apply rk_true | intros ? _]
    | |- rk _ (match ?x with _ => _ end) => destruct x
    | |- forall _, _ => intros ?
    end).

Local Lemma load_rk : forall g len,
  rk (fun r => fps (snd r) g)
    (GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g len).
Proof. intros g len. unfold GzReadM.gz_load_m. rk_go; fd_close. Qed.

Local Lemma avail_rk : forall g,
  rk (fun r => fps (snd r) g)
    (GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g).
Proof.
  intros g. unfold GzReadM.gz_avail_m.
  repeat (cbv beta iota zeta;
    match goal with
    | |- rk _ (ZIface.sret _) => apply rk_ret
    | |- rk _ (ZIface.sbind (GzReadM.gz_load_m _ _ _ ?g0 _) _) =>
        apply (rk_bind (fun r => fps (snd r) g0)); [apply load_rk | intros ? ?]
    | |- rk _ (match ?x with _ => _ end) => destruct x
    end); fd_close.
Qed.

 
Local Lemma avail_rc : forall g,
  rk (fun r => fst r = -1 \/ fst r = 0)
    (GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g).
Proof.
  intros g. unfold GzReadM.gz_avail_m.
  repeat (cbv beta iota zeta;
    match goal with
    | |- rk _ (ZIface.sret _) => apply rk_ret
    | |- rk _ (ZIface.sbind _ _) => apply (rk_bind (fun _ => True)); [apply rk_true | intros ? _]
    | |- rk _ (match ?x with _ => _ end) => destruct x
    end); cbn [fst]; lia.
Qed.

 
Local Definition copy_st (g2 : gzst) : gzst :=
  let bs := GzReadM.gz_in_bytes g2 in
  let g3 := match gz_out g2 with
            | Some (bo, oo) => gz_set_out (Some (bo, GzReadM.write_at oo O bs)) g2
            | None => g2
            end in
  gz_set_how COPY (gz_set_avail_in 0 (gz_set_x (gz_avail_in g2) 0 (gz_pos g2) g3)).

 
Local Lemma copy_st_eq : forall g2 bo oo, gz_out g2 = Some (bo, oo) ->
  copy_st g2 = gz_set_how COPY (gz_set_avail_in 0 (gz_set_x (gz_avail_in g2) 0 (gz_pos g2)
                 (gz_set_out (Some (bo, GzReadM.write_at oo O (GzReadM.gz_in_bytes g2))) g2))).
Proof. intros g2 bo oo EO. unfold copy_st. rewrite EO. reflexivity. Qed.

Local Lemma copy_blks : forall g2 bo oo, gz_out g2 = Some (bo, oo) -> gz_blks (copy_st g2) = gz_blks g2.
Proof. intros g2 bo oo EO. rewrite (copy_st_eq g2 bo oo EO). unfold gz_blks. rewrite EO. reflexivity. Qed.

Local Lemma rhinv_copy : forall g2 bo oo, GzReadM.gz_rhinv g2 -> gz_out g2 = Some (bo, oo) ->
  0 < gz_avail_in g2 -> GzReadM.gz_rhinv (copy_st g2).
Proof.
  intros g2 bo oo Hrh EO A0. rewrite (copy_st_eq g2 bo oo EO).
  set (oo' := GzReadM.write_at oo O (GzReadM.gz_in_bytes g2)).
  assert (LO' : length oo' = length oo) by apply GzReadFacts.write_at_length.
  remember (gz_set_how COPY (gz_set_avail_in 0 (gz_set_x (gz_avail_in g2) 0 (gz_pos g2) (gz_set_out (Some (bo, oo'))
              g2)))) as gC eqn:EC.
  assert (Emd : gz_mode gC = gz_mode g2) by (rewrite EC; reflexivity).
  assert (Ehw : gz_how gC = COPY) by (rewrite EC; reflexivity).
  assert (Esz : gz_size gC = gz_size g2) by (rewrite EC; reflexivity).
  assert (Ein : gz_in gC = gz_in g2) by (rewrite EC; reflexivity).
  assert (Eou : gz_out gC = Some (bo, oo')) by (rewrite EC; reflexivity).
  assert (Ehv : gz_have gC = gz_avail_in g2) by (rewrite EC; reflexivity).
  assert (Enx : gz_next gC = 0) by (rewrite EC; reflexivity).
  assert (Eai : gz_avail_in gC = 0) by (rewrite EC; reflexivity).
  assert (Eni : gz_next_in gC = gz_next_in g2) by (rewrite EC; reflexivity).
  assert (Esk : gz_skip gC = gz_skip g2) by (rewrite EC; reflexivity).
  assert (Eag : gz_again gC = gz_again g2) by (rewrite EC; reflexivity).
  assert (Eef : gz_eof gC = gz_eof g2) by (rewrite EC; reflexivity).
  assert (Eps : gz_past gC = gz_past g2) by (rewrite EC; reflexivity).
  assert (Est : gz_strm gC = gz_strm g2) by (rewrite EC; reflexivity).
  assert (Ewt : gz_want gC = gz_want g2) by (rewrite EC; reflexivity).
  assert (Eer : gz_err gC = gz_err g2) by (rewrite EC; reflexivity).
  assert (Eph : gz_path gC = gz_path g2) by (rewrite EC; reflexivity).
  clear EC.
  destruct Hrh as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  unfold GzReadM.gz_rhinv. unfold GzPathS.gz_path_ok in *.
  rewrite Emd, Ehw, Esz, Ein, Eou, Ehv, Enx, Eai, Eni, Esk, Eag, Eef, Eps, Est, Ewt, Eer, Eph.
  refine (conj H1 (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj H8 (conj H9 (conj H10 (conj H11 (conj _
           (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 H19)))))))))))))))))).
  - right. left. reflexivity.
  - destruct H3 as [(S0 & I0 & _) | (S0 & bi & ii & bo' & oo2 & EI & LI & EO' & LO)]; [lia |].
    rewrite EO in EO'. injection EO' as <- <-.
    right. split; [exact S0 |]. exists bi, ii, bo, oo'.
    split; [exact EI |]. split; [exact LI |]. split; [reflexivity |]. rewrite LO'. exact LO.
  - lia.
  - intros _. lia.
  - pose proof H6. lia.
  - intros X. lia.
  - unfold GZIP, COPY. intros X. discriminate X.
Qed.

 
Local Definition look3_k (ra : Z * gzst) (hk : ZHooksS.gzhooks ZHooksS.zgS) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  let '(rc, g2) := ra in
  if rc =? -1 then ZIface.sret (-1, g2)
  else if (gz_avail_in g2 =? 0) || (negb (gz_again g2 =? 0) && (gz_avail_in g2 <? 4)) then ZIface.sret (0, g2)
  else if (3 <? gz_avail_in g2) && GzReadM.gz_magic4 (GzReadM.gz_in_bytes g2) then
    ZIface.sbind (GzReadM.gz_inf_reset hk g2)
      (fun g3 => ZIface.sret (0, gz_set_direct 0 (gz_set_junk 0 (gz_set_how GZIP g3))))
  else ZIface.sret (0, copy_st g2).

Local Lemma sbind_sret : forall {A B : Type} (a : A) (k : A -> ZIface.SM ZHooksS.zgS B) gh,
  ZIface.sbind (ZIface.sret a) k gh = k a gh.
Proof. intros A B a k gh. reflexivity. Qed.

Local Lemma look3_split : forall g, gz_size g <> 0 -> gz_direct g <> -1 -> gz_junk g <> 0 -> forall gh,
  GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS ZHooksD.G0) g gh =
  ZIface.sbind (GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g)
    (fun ra => look3_k ra (ZHooksS.hooksS ZHooksD.G0)) gh.
Proof.
  intros g S D J gh. unfold GzReadFuel.rd_look, GzReadM.gz_look_m, GzReadM.gz_look_alloc.
  rewrite (proj2 (Z.eqb_neq _ _) S). cbn [negb].
  rewrite sbind_sret. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) D), (proj2 (Z.eqb_neq _ _) J). cbn [negb orb].
  reflexivity.
Qed.

 
Local Definition look2_commit (g2 : gzst) (hk : ZHooksS.gzhooks ZHooksS.zgS) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  ZIface.sbind (GzReadM.gz_inf_reset hk g2)
    (fun g3 => ZIface.sret (0, gz_set_direct 0 (gz_set_junk (if gz_junk g2 =? -1 then 0 else 1) (gz_set_how GZIP g3)))).

 
Local Lemma look2b_split : forall g, gz_size g <> 0 -> (gz_direct g = -1 \/ gz_junk g = 0) ->
  ~ (gz_junk g = 0 /\ gz_avail_in g = 0) -> forall gh,
  GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS ZHooksD.G0) g gh = look2_commit g (ZHooksS.hooksS ZHooksD.G0) gh.
Proof.
  intros g S DJ NJA gh. unfold GzReadFuel.rd_look, GzReadM.gz_look_m, GzReadM.gz_look_alloc.
  rewrite (proj2 (Z.eqb_neq _ _) S). cbn [negb].
  rewrite sbind_sret. cbv beta iota zeta.
  assert (E1 : (gz_direct g =? -1) || (gz_junk g =? 0) = true).
  { destruct DJ as [D | J]; [rewrite D; reflexivity | rewrite J; apply orb_true_r]. }
  assert (E2 : (gz_junk g =? 0) && (gz_avail_in g =? 0) = false).
  { destruct (Z.eqb_spec (gz_junk g) 0); destruct (Z.eqb_spec (gz_avail_in g) 0); try reflexivity.
    exfalso. tauto. }
  rewrite E1, E2. reflexivity.
Qed.

 
Local Definition look2_k (ra : Z * gzst) (hk : ZHooksS.gzhooks ZHooksS.zgS) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  let '(rc, g2) := ra in
  if rc =? -1 then ZIface.sret (-1, g2)
  else if gz_avail_in g2 =? 0 then ZIface.sret (0, g2)
  else look2_commit g2 hk.

Local Lemma look2a_split : forall g, gz_size g <> 0 -> gz_junk g = 0 -> gz_avail_in g = 0 -> forall gh,
  GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS ZHooksD.G0) g gh =
  ZIface.sbind (GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g)
    (fun ra => look2_k ra (ZHooksS.hooksS ZHooksD.G0)) gh.
Proof.
  intros g S J A gh. unfold GzReadFuel.rd_look, GzReadM.gz_look_m, GzReadM.gz_look_alloc.
  rewrite (proj2 (Z.eqb_neq _ _) S). cbn [negb].
  rewrite sbind_sret. cbv beta iota zeta.
  assert (E1 : (gz_direct g =? -1) || (gz_junk g =? 0) = true) by (rewrite J; apply orb_true_r).
  assert (E2 : (gz_junk g =? 0) && (gz_avail_in g =? 0) = true) by (rewrite J, A; reflexivity).
  rewrite E1, E2. reflexivity.
Qed.

Local Lemma look3_k_lfr : forall ra, GzRunFacts.gz_lfr ZHooksD.G0 (look3_k ra).
Proof.
  intros [rc g2]. apply GzReadLfrS.lfr_of_lf. unfold look3_k. cbv beta iota zeta.
  repeat (match goal with |- context [if ?c then _ else _] => destruct c end);
    first [apply GzReadLfrS.lf_ret
          | apply GzReadLfrS.lf_bind; [apply GzReadLfrS.inf_reset_lf | intros g3; apply GzReadLfrS.lf_ret]].
Qed.

Local Lemma look3_k_runL : forall g ra kept, GzReadRunPf.ravail g ra kept -> 0 < gz_size g ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (look3_k ra) kept (fun _ _ => True).
Proof.
  intros g [rc g2] kept (P & IL & SS & SZ & _) S0. cbn [snd] in P, IL, SS, SZ. unfold look3_k. cbv beta iota zeta.
  destruct (rc =? -1); [apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]|].
  destruct ((gz_avail_in g2 =? 0) || (negb (gz_again g2 =? 0) && (gz_avail_in g2 <? 4)));
    [apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]|].
  destruct ((3 <? gz_avail_in g2) && GzReadM.gz_magic4 (GzReadM.gz_in_bytes g2));
    [|apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]].
  apply (GzRunFacts.gz_runL_weaken 0 0 0 0 ZHooksD.G0 _ kept (GzReadRunPf.rlook g)); [lia | lia | intros; exact I |].
  apply (GzReadRunPf.look_commit_runL ZHooksD.G0 0 (fun x => gz_set_direct 0 (gz_set_junk 0 (gz_set_how GZIP x)))
           g g2 kept); [lia | intros; reflexivity | intros; reflexivity | intros x H; exact H | exact P | exact SS
           | exact IL | lia].
Qed.

 
Local Lemma look3_k_tot : forall g ra kept gh, GzReadRunPf.ravail g ra kept -> 0 < gz_size g ->
  SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists b gh2, look3_k ra (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (b, gh2)
                /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh.
Proof.
  intros g ra kept gh HR S0 SW.
  destruct (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ (look3_k_runL g ra kept HR S0) gh SW)
    as (b & gh2 & es & E & _ & S2 & C2 & _).
  exists b, gh2. exact (conj E (conj S2 C2)).
Qed.

 
Local Lemma look2_k_lfr : forall ra, GzRunFacts.gz_lfr ZHooksD.G0 (look2_k ra).
Proof.
  intros [rc g2]. apply GzReadLfrS.lfr_of_lf. unfold look2_k, look2_commit. cbv beta iota zeta.
  repeat (match goal with |- context [if ?c then _ else _] => destruct c end);
    first [apply GzReadLfrS.lf_ret
          | apply GzReadLfrS.lf_bind; [apply GzReadLfrS.inf_reset_lf | intros g3; apply GzReadLfrS.lf_ret]].
Qed.

Local Lemma look2_k_runL : forall g ra kept, GzReadRunPf.ravail g ra kept -> 0 < gz_size g ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (look2_k ra) kept (fun _ _ => True).
Proof.
  intros g [rc g2] kept (P & IL & SS & SZ & _) S0. cbn [snd] in P, IL, SS, SZ. unfold look2_k. cbv beta iota zeta.
  destruct (rc =? -1); [apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]|].
  destruct (gz_avail_in g2 =? 0); [apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]|].
  unfold look2_commit.
  apply (GzRunFacts.gz_runL_weaken 0 0 0 0 ZHooksD.G0 _ kept (GzReadRunPf.rlook g)); [lia | lia | intros; exact I |].
  apply (GzReadRunPf.look_commit_runL ZHooksD.G0 0
           (fun x => gz_set_direct 0 (gz_set_junk (if gz_junk g2 =? -1 then 0 else 1) (gz_set_how GZIP x)))
           g g2 kept); [lia | intros; reflexivity | intros; reflexivity | intros x H; exact H | exact P | exact SS
           | exact IL | lia].
Qed.

Local Lemma look2_k_tot : forall g ra kept gh, GzReadRunPf.ravail g ra kept -> 0 < gz_size g ->
  SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists b gh2, look2_k ra (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (b, gh2)
                /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh.
Proof.
  intros g ra kept gh HR S0 SW.
  destruct (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ (look2_k_runL g ra kept HR S0) gh SW)
    as (b & gh2 & es & E & _ & S2 & C2 & _).
  exists b, gh2. exact (conj E (conj S2 C2)).
Qed.

 
Local Definition look_k (r0 : bool * gzst) (hk : ZHooksS.gzhooks ZHooksS.zgS) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  let '(ok, g1) := r0 in
  if negb ok then ZIface.sret (-1, g1)
  else if (gz_direct g1 =? -1) || (gz_junk g1 =? 0) then
    if (gz_junk g1 =? 0) && (gz_avail_in g1 =? 0) then
      ZIface.sbind (GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g1) (fun ra => look2_k ra hk)
    else look2_commit g1 hk
  else ZIface.sbind (GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g1) (fun ra => look3_k ra hk).

Local Lemma look_split : forall g gh,
  GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS ZHooksD.G0) g gh =
  ZIface.sbind (GzReadM.gz_look_alloc (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g)
    (fun r => look_k r (ZHooksS.hooksS ZHooksD.G0)) gh.
Proof. intros g gh. reflexivity. Qed.

 
Local Lemma look_k_true : forall g1 gh, gz_size g1 <> 0 ->
  look_k (true, g1) (ZHooksS.hooksS ZHooksD.G0) gh =
  GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS ZHooksD.G0) g1 gh.
Proof.
  intros g1 gh S. unfold GzReadFuel.rd_look, GzReadM.gz_look_m, GzReadM.gz_look_alloc.
  rewrite (proj2 (Z.eqb_neq _ _) S). cbn [negb].
  rewrite sbind_sret. reflexivity.
Qed.

Local Lemma look2_commit_lf : forall g2, GzReadLfrS.lf (look2_commit g2 (ZHooksS.hooksS ZHooksD.G0)).
Proof.
  intros g2. unfold look2_commit.
  apply GzReadLfrS.lf_bind; [apply GzReadLfrS.inf_reset_lf | intros g3; apply GzReadLfrS.lf_ret].
Qed.

Local Lemma look2_k_lf : forall ra, GzReadLfrS.lf (look2_k ra (ZHooksS.hooksS ZHooksD.G0)).
Proof.
  intros [rc g2]. unfold look2_k. cbv beta iota zeta.
  destruct (rc =? -1); [apply GzReadLfrS.lf_ret |].
  destruct (gz_avail_in g2 =? 0); [apply GzReadLfrS.lf_ret | apply look2_commit_lf].
Qed.

Local Lemma look3_k_lf : forall ra, GzReadLfrS.lf (look3_k ra (ZHooksS.hooksS ZHooksD.G0)).
Proof.
  intros [rc g2]. unfold look3_k. cbv beta iota zeta.
  repeat (match goal with |- context [if ?c then _ else _] => destruct c end);
    first [apply GzReadLfrS.lf_ret
          | apply GzReadLfrS.lf_bind; [apply GzReadLfrS.inf_reset_lf | intros g3; apply GzReadLfrS.lf_ret]].
Qed.

Local Lemma look_k_lfr : forall g1, GzRunFacts.gz_lfr ZHooksD.G0 (look_k (true, g1)).
Proof.
  intros g1. apply GzReadLfrS.lfr_of_lf. unfold look_k. cbv beta iota.
  destruct ((gz_direct g1 =? -1) || (gz_junk g1 =? 0)).
  - destruct ((gz_junk g1 =? 0) && (gz_avail_in g1 =? 0)); [| apply look2_commit_lf].
    apply GzReadLfrS.lf_bind;
      [exact (GzReadLfrS.avail_lf StrError.strerror_m (@GzErrorS.gz_error_h) GzReadLfrS.error_h_lf ZHooksD.G0 g1)
      | intros ra; apply look2_k_lf].
  - apply GzReadLfrS.lf_bind;
      [exact (GzReadLfrS.avail_lf StrError.strerror_m (@GzErrorS.gz_error_h) GzReadLfrS.error_h_lf ZHooksD.G0 g1)
      | intros ra; apply look3_k_lf].
Qed.

Local Lemma look_k_tot : forall g1 gh, GzReadRunPf.ilt g1 -> 0 < gz_size g1 ->
  SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists b gh2, look_k (true, g1) (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (b, gh2)
                /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh.
Proof.
  intros g1 gh IL S SW. rewrite (look_k_true g1 gh ltac:(clear - S; lia)).
  destruct (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ (GzReadRunPf.gz_look_runL2 ZHooksD.G0 g1 IL) gh SW)
    as (b & gh2 & es & E & _ & S2 & C2 & _).
  exists b, gh2. exact (conj E (conj S2 C2)).
Qed.



Lemma glk_hd_of_cells : forall (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte),
  length pad1 = 4%nat -> length pad2 = 4%nat ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsS m p
    (GzLookSegP.glk_hd (gz_have g) (if gz_next_live g then oa + gz_next g else nx) (gz_pos g) (gz_mode g) (gz_fd g) pa
       (gz_size g) (gz_want g) ia oa (gz_direct g) (pick (gz_rd g) (gz_junk g) jk) (pick (gz_rd g) (gz_how g) hw)
       (gz_again g) (pick (gz_rd g) (gz_start g) st) (pick (gz_rd g) (gz_eof g) ef) (gz_past g) (gz_level g)
       (gz_strategy g) (pick (negb (gz_rd g)) (gz_reset g) rs) (gz_skip g) (gz_err g) ma pad1 pad2
       (le4 (Z_to_bv 64 (pick (negb (gz_rd g)) (gz_finish g) fn)))).
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 HC.
  destruct (GzLoadWalkKitP.pf_rw_cells_firstn psegsS m p _ 26 HC) as [H1 _]. clear HC.
  unfold gz_cells in H1. cbn [firstn] in H1.
  apply (GzLoadWalkKitP.pf_rw_cells_rebytes psegsS m p _ _ H1).
  - unfold GzLookSegP.glk_hd. cbn [cells_wf cell_wf]. rewrite RehostTac.le4_length14.
    repeat split; first [assumption | reflexivity].
  - unfold GzLookSegP.glk_hd. cbn [cells_bytes cbytes]. reflexivity.
Qed.

 
Local Lemma zliftS_run_eqP : forall {A : Type} (mo mo' : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
    (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st : PState) Q ms,
  mo (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = mo' (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 mo' d) st Q ms ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 mo d) st Q ms.
Proof.
  intros A mo mo' d st Q ms E H. unfold ZHooksS.zliftS in *.
  apply ZcLift.implMD_get_l. apply ZcLift.implMD_get_r in H. cbv beta in *. rewrite E. exact H.
Qed.

 
Local Definition gz_mid (g : gzst) : list N :=
  gz_path_blk g :: (match gz_in g with Some (b, _) => [b] | None => [] end
                    ++ match gz_out g with Some (b, _) => [b] | None => [] end
                    ++ match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end).

Local Lemma blks_mid : forall g, gz_blks g = gz_self g :: gz_mid g ++ gz_strm_blks (gz_strm g).
Proof. intros g. unfold gz_blks, gz_mid. cbn [app]. rewrite !app_assoc. reflexivity. Qed.

Local Lemma owned_mid : forall g, gz_owned g = gz_mid g ++ gz_strm_blks (gz_strm g).
Proof. intros g. unfold gz_owned. rewrite blks_mid. reflexivity. Qed.

Local Lemma nodup_app_disj : forall (l1 l2 : list N) (b : N), List.NoDup (l1 ++ l2) -> In b l1 -> ~ In b l2.
Proof.
  induction l1 as [|x l1 IH]; intros l2 b ND Hb; [destruct Hb |].
  cbn [app] in ND. apply NoDup_cons_iff in ND as [NI ND].
  destruct Hb as [<- | Hb]; [intros H; apply NI; apply in_or_app; right; exact H | exact (IH l2 b ND Hb)].
Qed.

Local Lemma mid_not_strm : forall g b, List.NoDup (gz_blks g) -> In b (gz_mid g) -> ~ In b (gz_strm_blks (gz_strm g)).
Proof.
  intros g b ND Hb. rewrite blks_mid in ND. apply NoDup_cons_iff in ND as [_ ND]. exact (nodup_app_disj _ _ b ND Hb).
Qed.

Local Lemma self_not_strm : forall g, List.NoDup (gz_blks g) -> ~ In (gz_self g) (gz_strm_blks (gz_strm g)).
Proof.
  intros g ND H. rewrite blks_mid in ND. apply NoDup_cons_iff in ND as [NI _]. apply NI. apply in_or_app. right. exact H.
Qed.

Local Lemma mid_blks : forall g b, In b (gz_mid g) -> In b (gz_blks g).
Proof. intros g b H. rewrite blks_mid. right. apply in_or_app. left. exact H. Qed.

Local Lemma mid_owned : forall g b, In b (gz_mid g) -> In b (gz_owned g).
Proof. intros g b H. rewrite owned_mid. apply in_or_app. left. exact H. Qed.

Local Lemma mid_path : forall g, In (gz_path_blk g) (gz_mid g).
Proof. intros g. left. reflexivity. Qed.

Local Lemma mid_in : forall g b s, gz_in g = Some (b, s) -> In b (gz_mid g).
Proof. intros g b s E. unfold gz_mid. right. rewrite E. apply in_or_app. left. left. reflexivity. Qed.

Local Lemma mid_out : forall g b s, gz_out g = Some (b, s) -> In b (gz_mid g).
Proof.
  intros g b s E. unfold gz_mid. right. apply in_or_app. right. rewrite E. apply in_or_app. left. left. reflexivity.
Qed.

Local Lemma mid_msg : forall g b s, gz_msg g = GzMsg b s -> In b (gz_mid g).
Proof.
  intros g b s E. unfold gz_mid. right. apply in_or_app. right. apply in_or_app. right. rewrite E. left. reflexivity.
Qed.

Local Lemma nodup_app_sub : forall (A B B' : list N), List.NoDup (A ++ B) -> List.NoDup B' -> incl B' B ->
  List.NoDup (A ++ B').
Proof.
  induction A as [|a A IH]; intros B B' ND NB' Sub; cbn [app] in *; [exact NB' |].
  apply NoDup_cons_iff in ND as [NA ND]. constructor; [| exact (IH B B' ND NB' Sub)].
  intros H. apply in_app_or in H as [H|H]; apply NA; apply in_or_app; [left; exact H | right; exact (Sub _ H)].
Qed.

 
Local Lemma wr_at_sub : forall (m : mem) a n k n', wr_at psegsS m a n -> 0 <= k -> 0 <= n' -> k + n' <= n ->
  wr_at psegsS m (a + k) n'.
Proof.
  intros m a n k n' (W0 & W1 & W) K0 N0 KN. split; [lia |]. split; [lia |].
  intros i Hi. replace (a + k + i) with (a + (k + i)) by lia. apply W. lia.
Qed.

 
Local Lemma wr_at_cellsP : forall (m : mem) a n, wr_at psegsS m a n -> 0 <= n ->
  exists jw, rw_cells psegsS m a [CB (Z.to_nat n) jw].
Proof.
  intros m a n (W0 & W1 & W) N0.
  set (f := fun i : nat => match mrd psegsS m (wa (a + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end).
  exists (map f (seq 0 (Z.to_nat n))).
  assert (LJ : length (map f (seq 0 (Z.to_nat n))) = Z.to_nat n) by (rewrite length_map, length_seq; reflexivity).
  split; [split |].
  - cbn [cells_wf cell_wf]. split; [exact LJ | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [exact W0 |]. split; [rewrite LJ; lia |].
    intros i Hi. rewrite LJ in Hi.
    assert (E : nth_error (seq 0 (Z.to_nat n)) i = Some i).
    { rewrite (nth_error_nth' _ O) by (rewrite length_seq; exact Hi). rewrite seq_nth by exact Hi. reflexivity. }
    rewrite nth_error_map, E. cbn [option_map]. unfold f.
    destruct (mrd psegsS m (wa (a + Z.of_nat i))) eqn:EM; [reflexivity |].
    exfalso. apply (GzReadFrameP.grf_wv_mrd m (wa (a + Z.of_nat i))); [apply W; lia | exact EM].
  - cbn [cells_size csize]. replace (Z.of_nat (Z.to_nat n + 0)) with n by lia.
    split; [exact W0 | split; [exact W1 | exact W]].
Qed.

 
Local Lemma rhinv_reset : forall g dv jv, GzReadM.gz_rhinv g -> (exists z st, gz_strm g = GzInf z st) ->
  GzReadM.gz_rhinv (gz_set_direct dv (gz_set_junk jv (gz_set_how GZIP g))).
Proof.
  intros g dv jv H HS.
  destruct H as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19).
  assert (N2 : GZIP = LOOK \/ GZIP = COPY \/ GZIP = GZIP) by (right; right; reflexivity).
  exact (conj R1 (conj N2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
          (conj (fun _ => HS) (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 R19)))))))))))))))))).
Qed.

 
Local Lemma reset_seq : forall (g2 : gzst) (z : ZIface.zstrm) (s : InflateState.inflate_state) {B : Type}
    (K : gzst -> B) (d1 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st1 : PState)
    (Q0 : (InflateState.inflate_state * ZIface.zstrm * Z) * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState ->
          machine_state -> Prop)
    (QP : B * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop) (ms : machine_state),
  gz_strm g2 = GzInf z s -> List.NoDup (gz_blks g2) ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
  incl (gz_blks g2) (map fst (DState.d_blocks d1)) -> List.NoDup (map fst (DState.d_blocks d1)) ->
  Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d1) (DState.d_blocks d1) ->
  0 <= DState.d_alloc_n d1 -> DState.d_alloc_n d1 < 2^32 ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                  (fun hk => InflateSync.inflateResetH_m (ZHooksS.gh_z hk) s z) d1) st1 Q0 ms ->
  (forall res d3 st3 ms3 gh1,
     GzReadM.gz_inf_reset (ZHooksS.hooksS ZHooksD.G0) g2 (ZHooksS.gs0 d1)
       = Prog.MRet (gz_set_strm (GzInf (snd (fst res)) (fst (fst res))) g2, gh1) ->
     DslZlibS.zt_errno (DState.d_t d3) = ZHooksS.gs_errno gh1 ->
     DslZlibS.zt_sys (DState.d_t d3) = ZHooksS.gs_sys gh1 ->
     DState.d_alloc_n d3 = DState.d_alloc_n d1 ->
     DState.d_sched32 d3 = DState.d_sched32 d1 -> DState.d_cfg d3 = DState.d_cfg d1 ->
     SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d3)) ->
     GzKeepSeqP.gz_oldkeep d1 d3 ->
     Q0 (res, d3) st3 ms3 ->
     evt psegsS (QP (K (gz_set_strm (GzInf (snd (fst res)) (fst (fst res))) g2), d3) st3) ms3) ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                  (fun hk => ZIface.sbind (GzReadM.gz_inf_reset hk g2) (fun g3 => ZIface.sret (K g3))) d1) st1 QP ms.
Proof.
  intros g2 z s B K d1 st1 Q0 QP ms ES ND SW INC NDd LT AN0 AN1 HI HK.
  set (Q1 := fun (r : gzst * DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st : PState) (ms1 : machine_state) =>
               exists res, fst r = gz_set_strm (GzInf (snd (fst res)) (fst (fst res))) g2 /\ Q0 (res, snd r) st ms1).
  assert (HW : forall b, InflateState.is_window_blk s = Some b -> In b (gz_blks g2)).
  { assert (EB : gz_blks g2 = gz_self g2 :: gz_mid g2 ++ InflateState.is_self_blk s
                                   :: gz_oblk (InflateState.is_window_blk s))
      by (rewrite blks_mid, ES; reflexivity).
    intros b EW. rewrite EB, EW. right. apply in_or_app. right. right. left. reflexivity. }
  assert (INNER : implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzReadM.gz_inf_reset hk g2) d1)
                    st1 Q1 ms).
  { unfold GzReadM.gz_inf_reset. rewrite ES.
    eapply (callee_seq_keU psegsS (fun hk => InflateSync.inflateResetH_m (ZHooksS.gh_z hk) s z) _
              (fun _ => 0) 0 0 (gz_blks g2) (GzReadRunPf.rresetH s (gz_blks g2)) d1 st1 Q0 Q1 ms
              (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ (GzReadRunPf.resetH_runL ZHooksD.G0 s z (gz_blks g2) HW))
              ltac:(intros; lia) _ _ SW ND INC NDd LT AN0 ltac:(lia) HI).
    { intros [[st' z'] rc] es d2 st2 ms2 gh1 _ _ _ _ _ _ _ _ _ _ _ HQ0.
      apply (GzLoadWalkKitP.pf_implM_ret _ _ (gz_set_strm (GzInf z' st') g2) d2 st2 Q1 ms2 eq_refl).
      apply evt_done. exists (st', z', rc). split; [reflexivity | exact HQ0]. }
    Unshelve.
    - intros [[st' z'] rc]. apply GzReadLfrS.lfr_of_lf. cbv beta iota. apply GzReadLfrS.lf_ret.
    - intros [[st' z'] rc] kept gh _ _. exists (gz_set_strm (GzInf z' st') g2), gh.
      split; [reflexivity | split; reflexivity]. }
  eapply (callee_seq_keU psegsS (fun hk => GzReadM.gz_inf_reset hk g2) (fun g3 _ => ZIface.sret (K g3))
            (fun _ => 0) 0 0 (gz_blks g2) (GzReadRunPf.rreset g2) d1 st1 Q1 QP ms
            (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _
               (GzReadRunPf.gz_inf_reset_runL ZHooksD.G0 g2 (gz_blks g2) (Permutation_refl _)))
            ltac:(intros; lia) _ _ SW ND INC NDd LT AN0 ltac:(lia) INNER).
  { intros g3 es d3 st3 ms3 gh1 Erun Eerr Esys _ _ Ent Ean Esc Ecf SW3 OKP HQ1.
    destruct HQ1 as (res & Eg3 & HQ0). cbn [fst snd] in Eg3, HQ0. subst g3.
    apply (GzLoadWalkKitP.pf_implM_ret _ _ (K (gz_set_strm (GzInf (snd (fst res)) (fst (fst res))) g2)) d3 st3 QP ms3
             eq_refl).
    assert (AN3 : DState.d_alloc_n d3 = DState.d_alloc_n d1).
    { cbv beta in Ent. rewrite Ean. unfold GzRunFacts.gz_tick_end.
      transitivity (DState.d_alloc_n d1 + Z.of_nat (GzRunS.gz_ntick es)); [apply ZLiftFacts.ticks_eq; lia | lia]. }
    exact (HK res d3 st3 ms3 gh1 Erun Eerr Esys AN3 Esc Ecf SW3 OKP HQ0). }
  Unshelve.
  - intros g3. apply GzReadLfrS.lfr_of_lf. apply GzReadLfrS.lf_ret.
  - intros g3 kept gh _ _. exists (K g3), gh. split; [reflexivity | split; reflexivity].
Qed.

Section GzLookP.
  Context {rc : runConstT}.
   
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
   
  Variable str_out : Z -> Z -> Prop.
  

  Variables GZLOOK_D GZAVAIL_D D_gzerr TMALLOC_STACK_S FREE_STACK_S IINIT2_STACK_S IINIT2_TICKS_S
            IRESET_STACK_S MEMCPY_STACK_S : Z.
   
  Hypothesis HD_MALLOC : 0 <= TMALLOC_STACK_S /\ 32 + TMALLOC_STACK_S <= GZLOOK_D.
  Hypothesis HD_FREE : 0 <= FREE_STACK_S /\ 32 + FREE_STACK_S <= GZLOOK_D.
  Hypothesis HD_IINIT2 : 0 <= IINIT2_STACK_S /\ 32 + IINIT2_STACK_S <= GZLOOK_D.
  Hypothesis HD_IRESET : 0 <= IRESET_STACK_S /\ 32 + IRESET_STACK_S <= GZLOOK_D.
  Hypothesis HD_MEMCPY : 0 <= MEMCPY_STACK_S /\ 32 + MEMCPY_STACK_S <= GZLOOK_D.
  Hypothesis HD_AVAIL : 0 <= GZAVAIL_D /\ 32 + GZAVAIL_D <= GZLOOK_D.
  Hypothesis HD_GZERR : 0 <= D_gzerr /\ 32 + D_gzerr <= GZLOOK_D.
   
  Hypothesis HD_LOOK64 : 64 <= GZLOOK_D.
  

  Hypothesis HT_IINIT2 : 0 <= IINIT2_TICKS_S <= 1.
   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc psegsS prelro0S.
  Hypothesis GZ_TLS_BELOW : @GzDpostSeqP.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RHEAP_HSTORE : GzCallP.GZ_RHEAP_HSTORE psegsS RHEAP.
  Hypothesis GZ_RPRES_X : GzCallP.GZ_RPRES_X psegsS rpresS.
  Hypothesis GZ_RAUXV_HSTORE : GzCallP.GZ_RAUXV_HSTORE psegsS RHEAP rauxv_okS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrPS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_SHIFT : GzDpostSeqP.GZ_RPRES_SHIFT rpresS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_RCLIENT_MONO : GzCallP.GZ_RCLIENT_MONO rclientS.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsS gz_infrep.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsS rpresS.
  Hypothesis BMAP_IN : GzCallP.BMAP_IN bmapS.
  Hypothesis GZ_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis GZ_BMAP_KEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES AddrPS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT AddrPS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RHEAP_TLS : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
   
  Hypothesis GZ_RHEAP_DISJ : @GzCallP.GZ_RHEAP_DISJ RHEAP.
   
  Hypothesis GZ_RCLIENT_BLK : GzCstoreP.GZ_RCLIENT_BLK rclientS.
   
  Hypothesis GZ_RHEAP_POS : GzCallP.GZ_RHEAP_POS RHEAP.
   
  Hypothesis GZ_INFREP_WR : forall m L pv z s, gz_infrep m L pv z s -> wr_at psegsS m pv 112.
   
  Hypothesis GZ_RPRES_RESTRICT : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis GZ_RCLIENT_FRESH : GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS.
   
  Hypothesis GZ_BMAP_HEAD0 : GzBmapHead.GZ_BMAP_HEAD bmapS.
   
  Hypothesis GZ_STR_OUT_RO0 : GZ_STR_OUT_RO_lawS.GZ_STR_OUT_RO str_out.
  Hypothesis GZ_RHEAP_NOT_RO0 : GzRheapRoP.GZ_RHEAP_NOT_RO psegsS RHEAP.
   
  Hypothesis GZ_RHEAP_ALIGN8 : forall (st : PState) (LB : list block) (m : mem) (k : block),
    RHEAP st LB m -> In k LB -> blk_addr k mod 8 = 0.
  

  Hypothesis GZ_BMAP_INJ : forall (bl : list (N * (bptr * Z))) (LBL : list block) (x y : N) (k : block),
    lbl_relS bl LBL -> List.NoDup (map fst bl) -> List.NoDup (map blk_id LBL) ->
    bmapS bl LBL x = Some k -> bmapS bl LBL y = Some k -> x = y.
  Hypothesis GZ_LBL_NAMED0 : GzBmapLawsP.GZ_LBL_NAMED lbl_relS bmapS.
   
  Hypothesis GZ_RHEAP_WR : forall (st : PState) (LB : list block) (m : mem) (a : Z),
    RHEAP st LB m -> GzCallP.gz_in_blks LB a -> wview psegsS m (wa a) <> None.
   
  Hypothesis HMALLOC : @GzMallocCalleeS.malloc_spec_zS_stmt rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                         sched_fp rauxv_okS RATPS prelro0S AddrPS.f_tramp_malloc TMALLOC_STACK_S.
  Hypothesis HIINIT2 : @GzReadCalleeS.iinit2_gz_spec_zS_stmt rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                         sched_fp rauxv_okS RATPS prelro0S bmapS gz_infrep AddrPS.f_inflateInit2_ AddrPS.a_gz_look_1
                         IINIT2_STACK_S IINIT2_TICKS_S.
  Hypothesis HFREE : @GzCloseCalleeS.free_spec_zS_stmt rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                       rauxv_okS RATPS prelro0S bmapS AddrPS.f_free FREE_STACK_S.
   
  Hypothesis HIRESET : @GzReadCalleeNS.ireset_gz_spec_zS_stmtN rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS
                         sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS gz_infrep AddrPS.f_inflateReset IRESET_STACK_S.
  Hypothesis HAVAIL : @GzReadPW2C.gz_avail_stmtPW2 rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                        rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep gz_infrep AddrPS.f_gz_avail GZAVAIL_D.
   
  Hypothesis HMEMCPY : @GzReadCalleeMNB.memcpy_gz_spec_S_stmtNB rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS
                         sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS AddrPS.f_memcpy MEMCPY_STACK_S.
  Hypothesis HGERR : @GzOpenS.gz_error_spec_s_stmtD rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                       rauxv_okS str_out RATPS prelro0S rclientS AddrPS.f_gz_error bmapS gz_defrep gz_infrep D_gzerr.

  Local Lemma cpre_weaken : forall (D T D' T' : Z) (m : word -> option byte) (st : PState)
      (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LB LBL : list block) (ra ra' sp tp : word) (fc : bv 32)
      (lo B : Z),
    GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D T m st d LB LBL
      ra sp tp fc lo B ->
    D' <= D -> T' <= T -> bv_unsigned ra' mod 2 = 0 ->
    GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D' T' m st d LB LBL
      ra' sp tp fc lo B.
  Proof using.
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre.
    intros D T D' T' m st d LB LBL ra ra' sp tp fc lo B
      [(HRH & HLR & HND & HRA & HSPB & HSYS & HERR & HSCH & HATOP & HBRK)
       (HTP & HSP16 & HRA2 & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)] HD HT Hra'.
    unfold TrampSysStmt.sys_pre, TrampSysStmt.errno_pre in *.
    destruct HSYS as (HSC & HSTK & HLO & HMI & HWIN & HTP164). destruct HERR as (HEC & HEW1 & HEW2).
    split.
    - refine (conj HRH (conj HLR (conj HND (conj HRA (conj HSPB (conj (conj HSC (conj HSTK (conj _ (conj HMI
               (conj _ HTP164))))) (conj (conj HEC (conj _ HEW2)) (conj HSCH (conj HATOP HBRK))))))))); lia.
    - refine (conj HTP (conj HSP16 (conj Hra' (conj HFRM (conj HB47 (conj HPRE (conj HLOC (conj HS32 (conj HAN0
               (conj _ (conj HCFG HIDS))))))))))); lia.
  Qed.

  Local Lemma zpre_next_prU : forall (D T D2 T2 : Z) (m : word -> option byte) (st : PState)
      (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LB LBL : list block) (ra ra2 sp tp : word) (fc : bv 32)
      (lo B : Z) (X : Z -> Prop) (st' : PState) (d' : DState.dstate bptr DslZlibS.zt DslZlibS.zobj)
      (m' : word -> option byte) (LBL' : list block) (fc' : bv 32),
    GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D T m st d LB LBL
      ra sp tp fc lo B ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X lo
      m st' d' m' LBL' fc' B ->
    prelro0S m' ->
    (forall i, 0 <= i < 8 -> ~ X (bv_unsigned tp - 48 + i)) ->
    D2 <= D -> bv_unsigned ra2 mod 2 = 0 ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_alloc_n d' + T2 < 2^31 ->
    GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D2 T2 m' st' d' LB
      LBL' ra2 sp tp fc' lo B.
  Proof using GZ_RPRES_CLIENT GZ_TLS_CLIENT.
    unfold GzCallP.gz_call_pre, GzCallP.gz_call_post, GzCallP.gz_dpre, GzCallP.gz_xpre, GzCallP.gz_dpost,
      GzCallP.gz_xpost.
    intros D TICKS D2 TICKS2 m st d LB LBL ra ra2 sp tp fc lo B X st' d' m' LBL' fc'
      [(HRH & HLR & HND & HRA & HSPB & HSYS & HERR & HSCH & HATOP & HBRK)
       (HTP & HSP16 & HRA2 & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)]
      ((HMI' & HSTK' & HRA' & HRH' & HLR' & HRP & HSC' & HERR' & HSCH' & HKEEP) & (HFRM' & HBRK') & HND' & HIDS')
      HPRE' HXT HD2 Hra2 HS32' HCFG' HAN HANT2.
    subst tp.
    unfold TrampSysStmt.sys_pre, TrampSysStmt.errno_pre in *.
    destruct HSYS as (HSC & HSTK & HLO & HMI & HWIN & HTP164).
    destruct HERR as (HEC & HEW1 & HEW2).
    assert (HLOC' : GzCallP.gz_locale_ok psegsS m' (Z_to_bv 64 RATPS)).
    { destruct HLOC as (H48 & L & c & HL & Hc & Hrom).
      split; [exact H48|].
      pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 RATPS)) as Htp.
      change (bv_modulus 64) with (2 ^ 64) in Htp.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_at_bound _ _ _ _ Hc) as [HcA HcB].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.csize]
        in HcB.
      destruct (GzDpostSeqP.gzpn_ro_c8_rom psegsS m' (bv_unsigned L + 40) ltac:(lia) ltac:(lia) Hrom) as [c' Hc'].
      exists L, c'. split; [|split; [exact Hc'|exact Hrom]].
      apply (GzDpostSeqP.gzpn_ro_cells_agree psegsS m m' _ _ HL).
      intros i Hi. cbn in Hi.
      destruct (GZ_TLS_CLIENT (LB ++ LBL) (bv_unsigned sp) (Z.of_nat i) ltac:(lia)) as [Hcl Hxs].
      refine (proj1 (GZ_RPRES_CLIENT (LB ++ LBL) (bv_unsigned sp) _ m m' _ HRP _ Hcl _)); [lia|].
      intros [HXa | HXs]; [exact (HXT (Z.of_nat i) ltac:(lia) HXa) | exact (Hxs HXs)]. }
    split.
    - refine (conj HRH' (conj HLR' (conj HND' (conj HRA' (conj HSPB (conj _ (conj _ (conj HSCH' (conj HATOP HBRK')))))))))
      .
      + refine (conj HSC' (conj HSTK' (conj _ (conj HMI' (conj _ HTP164))))); lia.
      + refine (conj HERR' (conj _ HEW2)). lia.
    - refine (conj eq_refl (conj HSP16 (conj Hra2 (conj HFRM' (conj HB47 (conj HPRE' (conj HLOC'
               (conj _ (conj _ (conj HANT2 (conj _ HIDS'))))))))))).
      + rewrite HS32'. exact HS32.
      + lia.
      + rewrite HCFG'. exact HCFG.
  Qed.

  Local Lemma lkeep_transS : forall (d d1 d2 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL LBL1 LBL2 : list block),
    GzCallP.gz_lkeep bmapS d d1 LBL LBL1 -> GzCallP.gz_lkeep bmapS d1 d2 LBL1 LBL2 -> GzKeepSeqP.gz_oldkeep d1 d2 ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
    DState.d_alloc_n d <= DState.d_alloc_n d1 ->
    lbl_relS (DState.d_blocks d) LBL -> lbl_relS (DState.d_blocks d1) LBL1 -> List.NoDup (map blk_id LBL1) ->
    GzCallP.gz_lkeep bmapS d d2 LBL LBL2.
  Proof using GZ_BMAP_KEEP.
    intros d d1 d2 LBL LBL1 LBL2 K1 K2 OK LT TM R R1 ND1 x e k L0 L2 M0.
    assert (Xlt : Z.of_N x < DState.d_alloc_n d1).
    { pose proof (GzKeepSeqP.lookup_some_mem_k _ x e L0) as Hm. rewrite Forall_forall in LT.
      pose proof (LT _ Hm) as H. cbn in H. lia. }
    pose proof (OK x e Xlt L2) as L1.
    pose proof (K1 x e k L0 L1 M0) as I1.
    assert (M1 : bmapS (DState.d_blocks d1) LBL1 x = Some k).
    { apply (GZ_BMAP_KEEP (DState.d_blocks d) LBL (DState.d_blocks d1) LBL1 x k R R1 ND1 M0); [| exact I1].
      rewrite L0, L1. reflexivity. }
    exact (K2 x e k L1 L2 M1).
  Qed.

   
  Local Lemma frame_kept : forall (LB LBL : list block) (SP : Z) (X : Z -> Prop) (m m' : mem) (cs : list cell) (st : PState),
    RHEAP st (LB ++ LBL) m -> ATOP <= SP + -32 -> SP <= 2 ^ 64 ->
    rpresS (LB ++ LBL) (SP + -32) X m m' ->
    (forall a, SP + -32 <= a < SP -> ~ X a) ->
    Z.of_nat (cells_size cs) = 32 ->
    rw_cells psegsS m (SP + -32) cs -> rw_cells psegsS m' (SP + -32) cs.
  Proof using GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE.
    intros LB LBL SP X m m' cs st HR HA HS RP HX HC C.
    assert (MG : DrvAgree.magree psegsS (fun a => SP + -32 <= a < SP) m m').
    { intros a Ha Hpa.
      apply (GZ_RPRES_CLIENT (LB ++ LBL) (SP + -32) X m m' a RP Ha); [apply GZ_RCLIENT_ABOVE; lia | exact (HX a Hpa)]. }
    apply (DrvAgree.rw_cells_magree psegsS _ m m' _ _ MG C). intros a Ha. lia.
  Qed.

  Local Lemma gzfp_below : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z) (g : gzst) a,
    RHEAP st LB m -> gz_in_heap L g LB -> p + 248 <= ATOP -> gzfp L p g a -> a < ATOP.
  Proof using GZ_RHEAP_BELOW.
    intros st LB m L p g a HR (_ & HIN & _) HPB [H | (b & k & Hb & _ & Hk & H)]; [lia|].
    destruct (HIN b Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
    pose proof (GZ_RHEAP_BELOW st LB m k HR Hin) as (_ & _ & HB). lia.
  Qed.

   
  Local Lemma blks_disj : forall (st : PState) (LBx : list block) (m : mem) (L : N -> option block) (g : gzst) b1 b2 k1 k2,
    RHEAP st LBx m -> gz_in_heap L g LBx -> In b1 (gz_blks g) -> In b2 (gz_blks g) -> b1 <> b2 ->
    L b1 = Some k1 -> L b2 = Some k2 ->
    blk_addr k1 + blk_size k1 <= blk_addr k2 \/ blk_addr k2 + blk_size k2 <= blk_addr k1.
  Proof using GZ_RHEAP_DISJ.
    intros st LBx m L g b1 b2 k1 k2 HR (_ & HIN & UN) I1 I2 NE E1 E2.
    destruct (HIN b1 I1) as (k1' & E1' & IK1). rewrite E1 in E1'. injection E1' as <-.
    destruct (HIN b2 I2) as (k2' & E2' & IK2). rewrite E2 in E2'. injection E2' as <-.
    apply (GZ_RHEAP_DISJ st LBx m k1 k2 HR IK1 IK2).
    intros EI. exact (NE (UN b1 b2 k1 k2 I1 I2 E1 E2 EI)).
  Qed.

  Local Lemma owned_blks : forall g b, In b (gz_owned g) -> In b (gz_blks g).
  Proof using. intros g b H. unfold gz_owned in H. unfold gz_blks in *. cbn [tl app] in *. right. exact H. Qed.

   
  Local Lemma out_apart : forall (st : PState) (LBx : list block) (m : mem) (L : N -> option block) (g : gzst)
      bo oo oa n b k a,
    RHEAP st LBx m -> gz_in_heap L g LBx -> gz_out g = Some (bo, oo) -> blk_is L bo oa (Z.of_nat (length oo)) ->
    n <= Z.of_nat (length oo) ->
    In b (gz_owned g) -> b <> bo -> L b = Some k -> blk_addr k <= a < blk_addr k + blk_size k -> ~ (oa <= a < oa + n).
  Proof using GZ_RHEAP_DISJ.
    intros st LBx m L g bo oo oa n b k a HR HIH EO (ko & Eko & Ao & So) Hn Ib NE Ek Ha.
    destruct (blks_disj st LBx m L g b bo k ko HR HIH (owned_blks g b Ib) (owned_blks g bo (in_owned_out g bo oo EO))
                NE Ek Eko); lia.
  Qed.

   
  Local Lemma nodup_ne : forall (l : list N) x y, List.NoDup l -> forall i j, (i < j)%nat -> nth_error l i = Some x ->
    nth_error l j = Some y -> x <> y.
  Proof using.
    intros l x y ND i j Hij Ei Ej Exy. subst y.
    pose proof (proj1 (NoDup_nth_error l) ND i j ltac:(apply nth_error_Some; rewrite Ei; discriminate)) as H.
    rewrite Ei, Ej in H. specialize (H eq_refl). lia.
  Qed.

   
  Local Lemma copy_rep : forall (m2 m4 : mem) (L : N -> option block) (p : Z) (g2 : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
      (bi bo : N) (ii oo : list Z) (q : Z) (st : PState) (LBx : list block),
    blk_is L (gz_self g2) p 248 ->
    rw_cells psegsS m2 p (gz_cells g2 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_ranges g2 -> gzrest psegsS gz_defrep gz_infrep m2 L p g2 pa ma ia oa -> gz_apart L g2 p ->
    GzReadM.gz_rhinv g2 -> GzReadRun.gz_rdWB g2 -> gz_have g2 = 0 -> gz_in g2 = Some (bi, ii) ->
    gz_out g2 = Some (bo, oo) -> gz_next_in g2 = GpBuf q -> 0 < gz_avail_in g2 ->
    gz_pos g2 + gz_skip g2 + gz_avail_in g2 <= GZ_OFF_MAX ->
    RHEAP st LBx m2 -> gz_in_heap L g2 LBx ->
    DrvAgree.magree psegsS (fun a => (p <= a < p + 248 /\ ~ (p <= a < p + 4) /\ ~ (p + 8 <= a < p + 16)
                                        /\ ~ (p + 72 <= a < p + 76) /\ ~ (p + 144 <= a < p + 148))
                                      \/ (gz_blks_fp L (gz_owned g2) a /\ ~ (oa <= a < oa + gz_avail_in g2))) m2 m4 ->
    wmono psegsS m2 m4 ->
    rw_cells psegsS m4 p [C4 (Z_to_bv 64 (gz_avail_in g2))] -> rw_cells psegsS m4 (p + 8) [C8 (Z_to_bv 64 oa)] ->
    rw_cells psegsS m4 (p + 72) [C4 (Z_to_bv 64 1)] -> rw_cells psegsS m4 (p + 144) [C4 (Z_to_bv 64 0)] ->
    rw_cells psegsS m4 oa [CB (Z.to_nat (gz_avail_in g2)) (zbytes (GzReadM.gz_in_bytes g2))] ->
    GzReadP.rep psegsS gz_defrep gz_infrep m4 L p (copy_st g2).
  Proof.
    intros m2 m4 L p g2 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 bi bo ii oo q st LBx
      HS HC L1 L2 L3 L4 HRG HREST HAP Hrh Hwb HHV EI EO ENI A0 PB HR HIH MG WM C0 C8 C72 C144 CO.
    pose proof Hrh as (HMODE & _ & HSZC & _ & _ & HAI & HQ & _ & _ & _ & _ & _ & HSTRM & _ & HSZM & _).
    destruct HSZC as [(S0 & IN0 & _) | (S0 & bi' & ii' & bo' & oo' & EI' & LI & EO' & LO)];
      [rewrite EI in IN0; discriminate|].
    rewrite EI in EI'. injection EI' as <- <-. rewrite EO in EO'. injection EO' as <- <-.
    destruct (HQ A0) as (q' & ENI' & Q0 & QS). rewrite ENI in ENI'. injection ENI' as <-.
    destruct (HSTRM S0) as (z & sst & ES).
    set (ain := gz_avail_in g2) in *.
    assert (EBS : GzReadM.gz_in_bytes g2 = firstn (Z.to_nat ain) (skipn (Z.to_nat q) ii))
      by (unfold GzReadM.gz_in_bytes; rewrite EI, ENI; reflexivity).
    set (bs := GzReadM.gz_in_bytes g2) in *.
    assert (LBS : length bs = Z.to_nat ain).
    { rewrite EBS, length_firstn, length_skipn. lia. }
    set (gC := gz_set_how COPY (gz_set_avail_in 0 (gz_set_x ain 0 (gz_pos g2)
                 (gz_set_out (Some (bo, GzReadM.write_at oo O bs)) g2)))).
    assert (EC : copy_st g2 = gC) by (unfold copy_st, gC; rewrite EO; reflexivity).
    rewrite EC.
    pose proof (rw_cells_bound psegsS _ _ _ HC) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    pose proof HIH as (NDs & HIN & _).
    assert (ND : List.NoDup (gz_blks g2)) by exact (proj1 (NoDup_ListNoDup _) NDs).
     
    destruct HREST as (Hpb & Hpc & Hmsg & Hbuf & Hst).
    assert (BUF : gz_bufs g2 = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; lia).
    destruct (Hbuf BUF) as [Hbi Hbo].
    rewrite EI in Hbi. rewrite EO in Hbo.
    assert (ELI : gz_in_live g2 = (q, q + ain)).
    { unfold gz_in_live. rewrite ENI. rewrite (proj2 (Z.eqb_neq _ _) (ltac:(lia) : ain <> 0)). reflexivity. }
    assert (ELO : gz_out_live g2 = (0, 0)).
    { unfold gz_out_live. rewrite HMODE, HHV. reflexivity. }
    rewrite ELI in Hbi. rewrite ELO in Hbo. cbn [fst snd] in Hbi, Hbo.
    destruct Hbo as (HOB & _ & _ & jo1 & jo2 & CO2).
    assert (LOO : Z.of_nat (length oo) = 2 * gz_size g2) by exact LO.
    assert (OUTX : forall b k a, In b (gz_owned g2) -> b <> bo -> L b = Some k ->
                     blk_addr k <= a < blk_addr k + blk_size k -> ~ (oa <= a < oa + ain))
      by (intros b k a Ib NE Ek Ha; exact (out_apart st LBx m2 L g2 bo oo oa ain b k a HR HIH EO HOB
                                             ltac:(lia) Ib NE Ek Ha)).
     
    assert (EBL : gz_blks g2 = gz_self g2 :: gz_path_blk g2 :: bi :: bo
                    :: ((match gz_msg g2 with GzMsg b _ => [b] | GzNoMsg => [] end) ++ gz_strm_blks (gz_strm g2))).
    { unfold gz_blks. rewrite EI, EO. reflexivity. }
    assert (NPB : gz_path_blk g2 <> bo).
    { rewrite EBL in ND. exact (nodup_ne _ _ _ ND 1 3 ltac:(lia) eq_refl eq_refl). }
    assert (NIB : bi <> bo).
    { rewrite EBL in ND. exact (nodup_ne _ _ _ ND 2 3 ltac:(lia) eq_refl eq_refl). }
    assert (NRB : forall b, In b ((match gz_msg g2 with GzMsg b _ => [b] | GzNoMsg => [] end)
                                   ++ gz_strm_blks (gz_strm g2)) -> b <> bo).
    { intros b Ib Eb. subst b. rewrite EBL in ND.
      apply NoDup_cons_iff in ND as [_ ND]. apply NoDup_cons_iff in ND as [_ ND].
      apply NoDup_cons_iff in ND as [_ ND]. apply NoDup_cons_iff in ND as [NI _]. exact (NI Ib). }
     
    assert (MGS : forall a, p <= a < p + 248 -> ~ (p <= a < p + 4) -> ~ (p + 8 <= a < p + 16) ->
                    ~ (p + 72 <= a < p + 76) -> ~ (p + 144 <= a < p + 148) ->
                    m4 (wa a) = m2 (wa a)).
    { intros a Ha H0 H8 H72 H144. apply (MG a ltac:(lia)). left. tauto. }
    assert (MGO : forall b k a, In b (gz_owned g2) -> b <> bo -> L b = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
                    m4 (wa a) = m2 (wa a)).
    { intros b k a Ib NE Ek Ha. destruct (HIN b (owned_blks g2 b Ib)) as (k' & Ek' & Ik').
      rewrite Ek in Ek'. injection Ek' as <-.
      pose proof (GZ_RHEAP_BELOW st LBx m2 k HR Ik') as (K0 & K1 & K2).
      apply (MG a ltac:(pose proof (@ATOP_hi rc); lia)). right.
      split; [exists b, k; exact (conj Ib (conj Ek Ha)) | exact (OUTX b k a Ib NE Ek Ha)]. }
     
    set (OLD := gz_cells g2 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in *.
    set (NEW := gz_cells gC pa ma ia oa nx st0 jk hw ef rs fn (ia + q) no ao pad1 pad2 zr1 zr2).
    assert (MGS' : DrvAgree.magree psegsS (fun a => p <= a < p + 248 /\ ~ (p <= a < p + 4) /\ ~ (p + 8 <= a < p + 16)
                                                /\ ~ (p + 72 <= a < p + 76) /\ ~ (p + 144 <= a < p + 148)) m2 m4).
    { intros a Ha Hp. apply (MG a Ha). left. exact Hp. }
    assert (RD : gz_rd gC = true) by (unfold gz_rd; cbn; rewrite HMODE; reflexivity).
    assert (NL : gz_next_live gC = true).
    { unfold gz_next_live. rewrite RD. cbn [gz_have gC gz_set_how gz_set_avail_in gz_set_x gz_set_pos gz_set_next
                                            gz_set_have gz_set_out]. apply Z.ltb_lt. lia. }
    assert (P0 : rw_cells psegsS m4 p (firstn 1 NEW)) by exact C0.
    assert (P1 : rw_cells psegsS m4 (p + 4) (firstn 1 (skipn 1 NEW))).
    { refine (cells_keep _ m2 m4 _ _ MGS' _ (cells_piece m2 p OLD 1 1 HC)). cbn. intros a Ha. lia. }
    assert (P2 : rw_cells psegsS m4 (p + 8) (firstn 1 (skipn 2 NEW))).
    { unfold NEW. cbn [gz_cells firstn skipn]. rewrite NL. cbn [gz_next gC gz_set_how gz_set_avail_in gz_set_x gz_set_pos
                                                               gz_set_next gz_set_have gz_set_out].
      rewrite Z.add_0_r. exact C8. }
    assert (P3 : rw_cells psegsS m4 (p + 16) (firstn 10 (skipn 3 NEW))).
    { refine (cells_keep _ m2 m4 _ _ MGS' _ (cells_piece m2 p OLD 3 10 HC)). cbn. intros a Ha. lia. }
    assert (P4 : rw_cells psegsS m4 (p + 72) (firstn 1 (skipn 13 NEW))).
    { unfold NEW. cbn [gz_cells firstn skipn]. unfold pick. rewrite RD. exact C72. }
    assert (P5 : rw_cells psegsS m4 (p + 76) (firstn 12 (skipn 14 NEW))).
    { refine (cells_keep _ m2 m4 _ _ MGS' _ (cells_piece m2 p OLD 14 12 HC)). cbn. intros a Ha. lia. }
    assert (P6 : rw_cells psegsS m4 (p + 136) (firstn 1 (skipn 26 NEW))).
    { pose proof (cells_piece m2 p OLD 26 1 HC) as C26. unfold OLD in C26. cbn [gz_cells firstn skipn] in C26.
      rewrite (proj2 (Z.eqb_neq _ _) (ltac:(lia) : ain <> 0)), ENI in C26. cbn [gz_ptr_val] in C26.
      refine (cells_keep _ m2 m4 _ _ MGS' _ C26). cbn. intros a Ha. lia. }
    assert (P7 : rw_cells psegsS m4 (p + 144) (firstn 1 (skipn 27 NEW))) by exact C144.
    assert (P8 : rw_cells psegsS m4 (p + 148) (skipn 28 NEW)).
    { refine (cells_keep _ m2 m4 _ _ MGS' _ (cells_piece m2 p OLD 28 4 HC)). cbn. intros a Ha. lia. }
    assert (CNEW : rw_cells psegsS m4 p NEW).
    { change NEW with (firstn 1 NEW ++ firstn 1 (skipn 1 NEW) ++ firstn 1 (skipn 2 NEW) ++ firstn 10 (skipn 3 NEW)
                       ++ firstn 1 (skipn 13 NEW) ++ firstn 12 (skipn 14 NEW) ++ firstn 1 (skipn 26 NEW)
                       ++ firstn 1 (skipn 27 NEW) ++ skipn 28 NEW).
      refine (join_at _ _ (p + 4) _ _ P0 ltac:(reflexivity) _).
      refine (join_at _ _ (p + 8) _ _ P1 ltac:(cbn; lia) _).
      refine (join_at _ _ (p + 16) _ _ P2 ltac:(cbn; lia) _).
      refine (join_at _ _ (p + 72) _ _ P3 ltac:(cbn; lia) _).
      refine (join_at _ _ (p + 76) _ _ P4 ltac:(cbn; lia) _).
      refine (join_at _ _ (p + 136) _ _ P5 ltac:(cbn; lia) _).
      refine (join_at _ _ (p + 144) _ _ P6 ltac:(cbn; lia) _).
      exact (join_at _ _ (p + 148) _ _ P7 ltac:(cbn; lia) P8). }
    assert (EBC : gz_blks gC = gz_blks g2) by (unfold gz_blks; rewrite EO; reflexivity).
    assert (EOW : gz_owned gC = gz_owned g2) by (unfold gz_owned; rewrite EBC; reflexivity).
    assert (MGB : forall b k (P : Z -> Prop), In b (gz_owned g2) -> b <> bo -> L b = Some k ->
                    (forall a, P a -> blk_addr k <= a < blk_addr k + blk_size k) -> DrvAgree.magree psegsS P m2 m4).
    { intros b k P Ib NE Ek HP a _ Ha. split; [exact (MGO b k a Ib NE Ek (HP a Ha)) | apply WM]. }
    assert (FBS : Forall (fun c => 0 <= c < 256) bs).
    { destruct Hwb as (_ & Wi). rewrite EI in Wi. rewrite EBS. apply Forall_forall. intros x Hx.
      apply (proj1 (Forall_forall _ _) Wi). rewrite <- (firstn_skipn (Z.to_nat q) ii). apply in_or_app. right.
      rewrite <- (firstn_skipn (Z.to_nat ain) (skipn (Z.to_nat q) ii)). apply in_or_app. left. exact Hx. }
    exists pa, ma, ia, oa, nx, st0, jk, hw, ef, rs, fn, (ia + q), no, ao, pad1, pad2, zr1, zr2.
    split; [exact HS |]. split; [exact CNEW |].
    do 4 (split; [assumption |]).
    split.
    {  
      destruct HRG as (Rhv & Rps & Rmd & Rfd & Rsz & Rwt & Rdr & Rjk & Rhw & Rag & Rst & Ref & Rpt & Rlv & Rsg & Rrs & Rfn
                       & Rsk & Rer & Rai & Rao & Rbo & Rpb).
      refine (conj _ (conj Rps (conj Rmd (conj Rfd (conj Rsz (conj Rwt (conj Rdr (conj Rjk (conj _ (conj Rag (conj Rst
               (conj Ref (conj Rpt (conj Rlv (conj Rsg (conj Rrs (conj Rfn (conj Rsk (conj Rer (conj _ (conj Rao
               (conj _ _)))))))))))))))))))))).
      - change (gz_have gC) with ain. unfold gz_u32. lia.
      - change (gz_how gC) with COPY. unfold gz_s32, COPY. lia.
      - change (gz_avail_in gC) with 0. unfold gz_u32. lia.
      - destruct Rbo as (Bp & Bm & Bi & Bo). rewrite EO in Bo.
        split; [exact Bp |]. split; [exact Bm |]. split; [exact Bi |].
        cbn [gC gz_set_how gz_set_avail_in gz_set_x gz_set_pos gz_set_next gz_set_have gz_set_out gz_out].
        exact (GzReadRunPf.write_at_Forall _ bs oo O Bo FBS).
      - unfold gz_posbound in *. change (gz_skip gC) with (gz_skip g2). change (gz_pos gC) with (gz_pos g2).
        change (gz_have gC) with ain. rewrite HHV in Rpb. lia. }
    split.
    {  
      split; [exact Hpb |].
      split.
      { destruct Hpb as (kp & Ekp & Ap & Sp).
        refine (cells_keep _ m2 m4 _ _ (MGB (gz_path_blk g2) kp _ (in_owned_path g2) NPB Ekp _) _ Hpc);
          [| intros a Ha; exact Ha].
        intros a Ha. cbn [cells_size csize] in Ha. lia. }
      split.
      { unfold msg_ok in *. change (gz_msg gC) with (gz_msg g2). change (gz_err gC) with (gz_err g2).
        destruct (gz_msg g2) as [| b s] eqn:EM; [exact Hmsg |].
        destruct Hmsg as (He & (km & Ekm & Am & Sm) & Hmc).
        split; [exact He |]. split; [exists km; exact (conj Ekm (conj Am Sm)) |].
        assert (NM : b <> bo) by (apply NRB; try rewrite EM; apply in_or_app; left; cbn; left; reflexivity).
        refine (cells_keep _ m2 m4 _ _ (MGB b km _ (in_owned_msg g2 b s EM) NM Ekm _) _ Hmc); [| intros a Ha; exact Ha].
        intros a Ha. cbn [cells_size csize] in Ha. lia. }
      split.
      { intros _. split.
        -  
          assert (ELIC : gz_in_live gC = (0, 0)).
          { unfold gz_in_live. change (gz_next_in gC) with (gz_next_in g2). rewrite ENI. reflexivity. }
          rewrite ELIC. change (gz_in gC) with (gz_in g2). rewrite EI.
          pose proof (buf_ok_empty psegsS m2 L _ _ _ _ Hbi) as Hbi0.
          apply (buf_ok_agree psegsS m2 m4 L _ _ _ _ Hbi0 WM).
          intros b s k a E Hk Hr. injection E as <- <-. exact (MGO bi k a (in_owned_in g2 bi ii EI) NIB Hk Hr).
        -  
          assert (ELOC : gz_out_live gC = (0, 0 + ain)).
          { unfold gz_out_live. change (gz_mode gC) with (gz_mode g2). rewrite HMODE. cbn [Z.eqb].
            cbn [gC gz_set_how gz_set_avail_in gz_set_x gz_set_pos gz_set_next gz_set_have gz_set_out gz_have gz_next].
            rewrite (proj2 (Z.ltb_lt _ _) (ltac:(lia) : 0 < ain)). reflexivity. }
          rewrite ELOC.
          cbn [gC gz_set_how gz_set_avail_in gz_set_x gz_set_pos gz_set_next gz_set_have gz_set_out gz_out buf_ok fst snd].
          rewrite (GzReadFacts.write_at_length oo O bs).
          destruct HOB as (ko & Eko & Ao & So).
          split; [exists ko; exact (conj Eko (conj Ao So)) |].
          split; [lia |]. split; [lia |].
           
          pose proof CO2 as CO3. cbn [Z.to_nat Z.sub] in CO3.
          destruct (GzLoadWalkKitP.pf_rw_cells_split2 psegsS m2 oa [CB 0 jo1; CB 0 (zbytes (gz_slice oo 0 0))] _ CO3) as [_ CT].
          cbn [cells_size csize Nat.add] in CT.
          pose proof CT as [[CW _] _]. cbn [cells_wf cell_wf] in CW. destruct CW as (LJ & _).
          rewrite Nat.sub_0_r in LJ, CT.
          assert (CT2 : rw_cells psegsS m2 (oa + Z.of_nat 0)
                          [CB (Z.to_nat ain) (firstn (Z.to_nat ain) jo2);
                           CB (length oo - Z.to_nat ain) (skipn (Z.to_nat ain) jo2)]).
          { apply (GzLoadWalkKitP.pf_rw_cells_rebytes psegsS m2 _ _ _ CT).
            - cbn [cells_wf cell_wf]. rewrite length_firstn, length_skipn, LJ.
              split; [lia | split; [lia | exact I]].
            - cbn [cells_bytes cbytes]. rewrite !app_nil_r, firstn_skipn. reflexivity. }
          destruct (GzLoadWalkKitP.pf_rw_cells_split2 psegsS m2 _ [CB (Z.to_nat ain) (firstn (Z.to_nat ain) jo2)] _ CT2) as [_ CT3].
          cbn [cells_size csize Nat.add] in CT3.
          replace (oa + Z.of_nat 0 + Z.of_nat (Z.to_nat ain + 0)) with (oa + ain) in CT3 by lia.
          assert (CT4 : rw_cells psegsS m4 (oa + ain)
                          [CB (length oo - Z.to_nat ain) (skipn (Z.to_nat ain) jo2)]).
          { refine (cells_keep (fun a => oa + ain <= a < oa + Z.of_nat (length oo)) m2 m4 _ _ _ _ CT3).
            - intros a Ha Hr. split; [| apply WM].
              apply (MG a Ha). right. split; [| lia].
              exists bo, ko. split; [exact (in_owned_out g2 bo oo EO) |]. split; [exact Eko | lia].
            - intros a Ha. cbn [cells_size csize] in Ha. lia. }
          assert (ESL : gz_slice (GzReadM.write_at oo O bs) 0 (0 + ain) = bs).
          { replace (0 + ain) with (Z.of_nat (O + length bs)) by lia.
            rewrite (GzReadFacts.write_at_slice0 oo O bs ltac:(lia)). reflexivity. }
          exists [], (skipn (Z.to_nat ain) jo2).
          rewrite ESL. replace (Z.to_nat (0 + ain - 0)) with (Z.to_nat ain) by lia.
          replace (Z.to_nat 0) with O by reflexivity. replace (Z.to_nat (0 + ain)) with (Z.to_nat ain) by lia.
          assert (CO0 : rw_cells psegsS m4 oa [CB 0 []; CB (Z.to_nat ain) (zbytes bs)]).
          { apply (GzLoadWalkKitP.pf_rw_cells_rebytes psegsS m4 _ _ _ CO).
            - cbn [cells_wf cell_wf]. unfold zbytes. rewrite length_map, LBS.
              split; [reflexivity | split; [reflexivity | exact I]].
            - reflexivity. }
          exact (join_at _ _ (oa + ain) [CB 0 []; CB (Z.to_nat ain) (zbytes bs)] _ CO0 ltac:(cbn; lia) CT4). }
       
      unfold gz_strm_ok in *. change (gz_strm gC) with (gz_strm g2). rewrite ES in Hst |- *.
      apply (FIH m2 m4 L L (p + 136) z sst Hst (fun _ _ => eq_refl) WM).
      intros a [Hz | (b & k & Hb & Hk & Hr)].
      + unfold gz_zs_kept in Hz. apply MGS; lia.
      + assert (Ib : In b (gz_strm_blks (gz_strm g2))) by (rewrite ES; exact Hb).
        apply (MGO b k a (in_owned_strm g2 b Ib) ltac:(apply NRB; apply in_or_app; right; exact Ib) Hk Hr). }
    split; [intros E; exfalso; change (gz_bufs g2 = false) in E; congruence |].
    split; [left; exact HMODE |].
    intros b k Hb Hk. rewrite EOW in Hb. exact (HAP b k Hb Hk).
  Qed.

  Local Lemma mg_weak : forall (P P' : Z -> Prop) m m', DrvAgree.magree psegsS P m m' -> (forall a, P' a -> P a) ->
    DrvAgree.magree psegsS P' m m'.
  Proof using. intros P P' m m' MG HP a Ha Hp. exact (MG a Ha (HP a Hp)). Qed.

   
  Local Lemma cpost_mono : forall (sp tp : word) (LB LBL : list block) (X X' : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (m' : mem) (LBL' : list block) (fc' : bv 32) (B : Z),
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X lo m
      st' d' m' LBL' fc' B ->
    (forall a, X a -> X' a) ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X' lo m
      st' d' m' LBL' fc' B.
  Proof using GZ_RPRES_WEAKEN.
    intros sp tp LB LBL X X' lo m st' d' m' LBL' fc' B ((MI & ST & RX & RH & LR & RP & SC & EC & SR & KP) & XP) HX.
    refine (conj (conj MI (conj ST (conj RX (conj RH (conj LR (conj _ (conj SC (conj EC (conj SR _))))))))) XP).
    - apply (GZ_RPRES_WEAKEN (LB ++ LBL) (LB ++ LBL) (bv_unsigned sp) (bv_unsigned sp) _ _ m m' RP (Z.le_refl _)
               (fun b H => H)).
      intros a [H | H]; [left; exact (HX a H) | right; exact H].
    - intros k Hk. destruct (KP k Hk) as [H | H]; [left; exact H | right; intros a Ha; exact (HX a (H a Ha))].
  Qed.

   
  Local Lemma cpost_restrict : forall (sp tp : word) (LB LBL : list block) (X X' : Z -> Prop) (lo : Z) (m : mem)
      (st' : PState) (d' : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (m' : mem) (LBL' : list block) (fc' : bv 32)
      (B : Z),
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X lo m
      st' d' m' LBL' fc' B ->
    (forall a, X a -> rclientS (LB ++ LBL) (bv_unsigned sp) a -> X' a) ->
    (forall k, In k LBL -> (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a) ->
       forall a, blk_addr k <= a < blk_addr k + blk_size k -> X' a) ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X' lo m
      st' d' m' LBL' fc' B.
  Proof using GZ_RPRES_RESTRICT.
    intros sp tp LB LBL X X' lo m st' d' m' LBL' fc' B ((MI & ST & RX & RH & LR & RP & SC & EC & SR & KP) & XP) HX HK.
    refine (conj (conj MI (conj ST (conj RX (conj RH (conj LR (conj _ (conj SC (conj EC (conj SR _))))))))) XP).
    - apply (GZ_RPRES_RESTRICT (LB ++ LBL) (bv_unsigned sp) _ _ m m' RP).
      intros a [H | H] Hc; [left; exact (HX a H Hc) | right; exact H].
    - intros k Hk. destruct (KP k Hk) as [H | H]; [left; exact H | right; exact (HK k Hk H)].
  Qed.

  

  Local Lemma alloc_post_join : forall (SP lo B : Z) (tp : word) (LB : list block) (p : Z) (g0 g1 : gzst)
      (m0 m1 m3 : mem) (st1 st3 : PState) (d0 d1 d3 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj)
      (LBL0 LBL1 LBL3 : list block) (fc1 fc3 : bv 32),
    p + 248 <= ATOP -> ATOP <= SP + -32 -> SP < 2 ^ 64 ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
      (Z_to_bv 64 (SP + -32)) tp LB LBL0
      (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0 st1 d1 m1 LBL1 fc1 B ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
      (Z_to_bv 64 (SP + -32)) tp LB LBL1
      (fun a => gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a \/ GzReadP.no_buf a) lo m1 st3 d3 m3 LBL3 fc3 B ->
    gz_self g1 = gz_self g0 ->
    GzReadPW2.blk_mkeep g0 g1 (bmapS (DState.d_blocks d0) LBL0) (bmapS (DState.d_blocks d1) LBL1) ->
    (forall b k a, In b (gz_blks g1) -> ~ In b (gz_blks g0) -> bmapS (DState.d_blocks d1) LBL1 b = Some k ->
       blk_addr k <= a < blk_addr k + blk_size k -> ~ GzCallP.gz_in_blks (LB ++ LBL0) a) ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
      (Z_to_bv 64 (SP + -32)) tp LB LBL0
      (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0 st3 d3 m3 LBL3 fc3 B.
  Proof.
    intros SP lo B tp LB p g0 g1 m0 m1 m3 st1 st3 d0 d1 d3 LBL0 LBL1 LBL3 fc1 fc3 HPB HSPA HSP64 P0 P1 ESF MK FRESH.
    assert (USP : bv_unsigned (Z_to_bv 64 (SP + -32)) = SP + -32)
      by (apply ulit; pose proof (@ATOP_lo rc) as AL; clear - AL HSPA HSP64; lia).
    pose proof P0 as ((_ & _ & _ & HR1 & _) & _).
    destruct P0 as (DP0 & XP0). destruct P1 as (DP1 & XP1).
    pose proof DP0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & KP0).
    pose proof (GzDpostSeqP.gz_dpost_trans psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                  rauxv_okS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST (Z_to_bv 64 (SP + -32)) tp LB LBL0
                  LBL1 LBL3 _ _ lo B m0 m1 m3 st1 st3 d1 d3 DP0 DP1 KP0) as DP.
     
    assert (FR : forall a, gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a ->
                   gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a
                   \/ (~ GzCallP.gz_in_blks (LB ++ LBL0) a /\ GzCallP.gz_in_blks (LB ++ LBL1) a /\ a < SP + -32)).
    { intros a [Hs | (b & k & Ib & Nb & Ek & Hr)]; [left; left; exact Hs |].
      destruct (in_dec N.eq_dec b (gz_blks g0)) as [I0 | N0].
      - left. right. exists b, k. split; [exact I0 |]. split; [rewrite <- ESF; exact Nb |].
        split; [transitivity (bmapS (DState.d_blocks d1) LBL1 b); [symmetry; exact (MK b I0 Ib) | exact Ek] | exact Hr].
      - right. split; [exact (FRESH b k a Ib N0 Ek Hr) |].
        assert (Ik : In k (LB ++ LBL1)) by (apply in_or_app; right; exact (BMAP_IN _ _ b k Ek)).
        split; [exists k; split; [exact Ik | exact Hr] |].
        pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k HR1 Ik) as (_ & _ & K2). clear - K2 Hr HSPA. lia. }
    refine (cpost_restrict _ _ _ _ _ _ _ _ _ _ _ _ _ _ (conj DP XP1) _ _).
    - intros a Ha Hc. destruct Ha as [Ha | [Ha | Hn]]; [exact Ha | | right; exact Hn].
      destruct (FR a Ha) as [Hf | (Hnin & Hin & Hlt)]; [left; exact Hf |].
      exfalso. rewrite USP in Hc. exact (GZ_RCLIENT_FRESH st1 (LB ++ LBL0) (LB ++ LBL1) m1 (SP + -32) a HR1 Hin Hnin Hlt Hc).
    - intros k Hk Hall a Ha. destruct (Hall a Ha) as [H0 | [H1 | Hn]]; [exact H0 | | right; exact Hn].
      destruct (FR a H1) as [Hf | (Hnin & _)]; [left; exact Hf |].
      exfalso. apply Hnin. exists k. split; [apply in_or_app; right; exact Hk | exact Ha].
  Qed.

   
  Local Lemma cpost_fold : forall (D T SP lo B : Z) (m0 m2 m' : mem) (st0 st2 : PState)
      (d0 d2 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LB LBL0 LBL2 : list block) (raX tp : word)
      (fc0 fc2 : bv 32) (X : Z -> Prop),
    0 <= D -> ATOP <= SP + -32 -> SP < 2 ^ 64 ->
    GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D T m0 st0 d0 LB LBL0
      raX (Z_to_bv 64 (SP + -32)) tp fc0 lo B ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
      (Z_to_bv 64 (SP + -32)) tp LB LBL0 X lo m0 st2 d2 m2 LBL2 fc2 B ->
    (forall x : word, ~ (X (bv_unsigned x) /\ GzCallP.gz_in_blks (LB ++ LBL2) (bv_unsigned x)) -> m' x = m2 x) ->
    wmono psegsS m2 m' -> mem_inv psegsS m' ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
      (Z_to_bv 64 (SP + -32)) tp LB LBL0 X lo m0 st2 d2 m' LBL2 fc2 B.
  Proof.
    intros D T SP lo B m0 m2 m' st0 st2 d0 d2 LB LBL0 LBL2 raX tp fc0 fc2 X HD HSPA HSP64 PRE POST AG WM MI.
    pose proof (@ATOP_lo rc) as AL.
    assert (USP : bv_unsigned (Z_to_bv 64 (SP + -32)) = SP + -32) by (apply ulit; clear - AL HSPA HSP64; lia).
    eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
              rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
              GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
              D T m0 st0 d0 LB LBL0 raX (Z_to_bv 64 (SP + -32)) (Z_to_bv 64 (SP + -32)) tp fc0 fc2 lo B m0 m2 m' X X
              st2 d2 LBL2 PRE);
      [ rewrite USP; clear - HD; lia | intros; reflexivity | exact (wmono_refl psegsS m0) | exact POST
      | intros x _ Hn; exact (AG x Hn) | exact WM | exact MI | | intros a Ha; left; exact Ha ].
    rewrite USP. clear - HSPA HSP64 AL. split; [lia | split; [lia | intros a Ha; lia]].
  Qed.

   
  Local Lemma cb4_c4P : forall (m : mem) (A : Z) (bs : list byte), length bs = 4%nat ->
    rw_cells psegsS m A [CB 4 bs] -> rw_cells psegsS m A [C4 (Z_to_bv 64 (bytes_le_to_Z bs))].
  Proof.
    intros m A bs Hl C. apply (GzLoadWalkKitP.pf_rw_cells_rebytes psegsS m A _ _ C); [cbn; tauto|].
    cbn [cells_bytes cbytes]. f_equal. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le4.
    pose proof (GzDpostSeqP.gzpn_bytes_le_bound bs) as Hb. rewrite Hl in Hb. change (8 * Z.of_nat 4) with 32 in Hb.
    rewrite Z_to_bv_unsigned. change (bv_wrap 64 ?x) with (x mod 2 ^ 64). rewrite Z.mod_small by lia.
    pose proof (GzDpostSeqP.gzpn_le_bytes_inv bs) as E. rewrite Hl in E. exact E.
  Qed.

  Local Lemma buf_ok_keep : forall (P : Z -> Prop) (m m' : mem) (L L' : N -> option block) o a lo hi,
    buf_ok psegsS m L o a lo hi -> (forall b s, o = Some (b, s) -> L' b = L b) -> DrvAgree.magree psegsS P m m' ->
    (forall b s k x, o = Some (b, s) -> L b = Some k -> blk_addr k <= x < blk_addr k + blk_size k -> P x) ->
    buf_ok psegsS m' L' o a lo hi.
  Proof.
    intros P m m' L L' [[b s]|] a lo hi H HL MG HP; [| exact I].
    destruct H as ((k & Ek & Ak & Sk) & B0 & B1 & j1 & j2 & C).
    split; [exists k; rewrite (HL b s eq_refl); exact (conj Ek (conj Ak Sk)) |].
    split; [exact B0 |]. split; [exact B1 |]. exists j1, j2.
    refine (cells_keep P m m' _ _ MG _ C). intros x Hx. apply (HP b s k x eq_refl Ek).
    cbn [cells_size csize] in Hx. rewrite Ak. lia.
  Qed.

  

  Local Lemma reset_rep : forall (m2 m4 : mem) (L1 L3 : N -> option block) (p : Z) (g2 : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
      (z' : ZIface.zstrm) (s' : InflateState.inflate_state) (dv jv hv : Z) (jw : list byte),
    blk_is L1 (gz_self g2) p 248 ->
    rw_cells psegsS m2 p (gz_cells g2 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_ranges g2 -> gzrest psegsS gz_defrep gz_infrep m2 L1 p g2 pa ma ia oa ->
    (gz_bufs g2 = false -> gz_in g2 = None /\ gz_out g2 = None) -> gz_apart L1 g2 p ->
    gz_mode g2 = GZ_READ -> List.NoDup (gz_blks g2) ->
    (forall b, In b (gz_inf_blks s') -> In b (gz_strm_blks (gz_strm g2))) ->
    (forall b, In b (gz_blks g2) -> ~ In b (gz_strm_blks (gz_strm g2)) -> L3 b = L1 b) ->
    (forall b, In b (gz_inf_blks s') -> L3 b = L1 b) ->
    DrvAgree.magree psegsS (fun a => (p <= a < p + 148 /\ ~ (p + 64 <= a < p + 76))
                                     \/ (exists b k, In b (gz_owned g2) /\ ~ In b (gz_strm_blks (gz_strm g2))
                                                     /\ L1 b = Some k /\ blk_addr k <= a < blk_addr k + blk_size k)) m2 m4 ->
    rw_cells psegsS m4 (p + 64) [C4 (Z_to_bv 64 dv)] -> rw_cells psegsS m4 (p + 68) [C4 (Z_to_bv 64 jv)] ->
    rw_cells psegsS m4 (p + 72) [C4 (Z_to_bv 64 hv)] -> rw_cells psegsS m4 (p + 148) [CB 100 jw] ->
    -2^31 <= dv < 2^31 -> -2^31 <= jv < 2^31 -> -2^31 <= hv < 2^31 ->
    gz_infrep m4 L3 (p + 136) z' s' ->
    GzReadP.rep psegsS gz_defrep gz_infrep m4 L3 p
      (gz_set_direct dv (gz_set_junk jv (gz_set_how hv (gz_set_strm (GzInf z' s') g2)))).
  Proof.
    intros m2 m4 L1 L3 p g2 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 z' s' dv jv hv jw
      HS HC L1' L2' L3' L4' HRG HREST HBF HAP HMODE ND HSB HL3 HL3s MG C64 C68 C72 CW RD RJ RH IR4.
    remember (gz_set_direct dv (gz_set_junk jv (gz_set_how hv (gz_set_strm (GzInf z' s') g2)))) as g4 eqn:E4.
     
    pose proof CW as [[CWw _] _]. cbn [cells_wf cell_wf] in CWw. destruct CWw as (LJW & _).
    set (zr1' := firstn 12 jw). set (b8 := firstn 8 (skipn 12 jw)). set (b4 := firstn 4 (skipn 20 jw)).
    set (zr2' := skipn 24 jw).
    assert (LB8 : length b8 = 8%nat) by (unfold b8; rewrite length_firstn, length_skipn; lia).
    assert (LB4 : length b4 = 4%nat) by (unfold b4; rewrite length_firstn, length_skipn; lia).
    assert (CW2 : rw_cells psegsS m4 (p + 148) [CB 12 zr1'; CB 8 b8; CB 4 b4; CB 76 zr2']).
    { apply (GzLoadWalkKitP.pf_rw_cells_rebytes psegsS m4 _ _ _ CW).
      - cbn [cells_wf cell_wf]. unfold zr1', zr2'. rewrite length_firstn, length_skipn.
        split; [lia | split; [exact LB8 | split; [exact LB4 | split; [lia | exact I]]]].
      - cbn [cells_bytes cbytes]. rewrite !app_nil_r. unfold zr1', b8, b4, zr2'.
        replace (skipn 24 jw) with (skipn 4 (skipn 20 jw)) by (rewrite skipn_skipn; reflexivity).
        rewrite firstn_skipn.
        replace (skipn 20 jw) with (skipn 8 (skipn 12 jw)) by (rewrite skipn_skipn; reflexivity).
        rewrite firstn_skipn. apply firstn_skipn. }
    set (w8 := le_bytes_to_word b8).
    set (no' := bv_unsigned w8). set (ao' := bytes_le_to_Z b4).
    assert (CWN : rw_cells psegsS m4 (p + 148) [CB 12 zr1'; c8 no'; c4 ao'; CB 76 zr2']).
    { destruct (GzLoadWalkKitP.pf_rw_cells_split2 psegsS m4 _ [CB 12 zr1'] _ CW2) as [Q0 Q1].
      cbn [cells_size csize] in Q1.
      destruct (GzLoadWalkKitP.pf_rw_cells_split2 psegsS m4 _ [CB 8 b8] _ Q1) as [Q2 Q3].
      cbn [cells_size csize] in Q3.
      destruct (GzLoadWalkKitP.pf_rw_cells_split2 psegsS m4 _ [CB 4 b4] _ Q3) as [Q4 Q5].
      cbn [cells_size csize] in Q5.
      assert (Q2' : rw_cells psegsS m4 (p + 148 + Z.of_nat (12 + 0)) [c8 no']).
      { apply (GzLoadWalkKitP.pf_rw_cells_rebytes psegsS m4 _ _ _ Q2); [cbn [cells_wf cell_wf c8]; tauto |].
        cbn [cells_bytes cbytes c8]. unfold no'. rewrite Z_to_bv_bv_unsigned. unfold w8.
        rewrite (GzDpostSeqP.gzpn_le8_inv b8 LB8). reflexivity. }
      pose proof (cb4_c4P m4 _ b4 LB4 Q4) as Q4'.
      refine (join_at _ _ _ [CB 12 zr1'] _ Q0 eq_refl _).
      refine (join_at _ _ (p + 148 + Z.of_nat (12 + 0) + Z.of_nat (8 + 0)) [c8 no'] _ Q2' ltac:(cbn; lia) _).
      refine (join_at _ _ (p + 148 + Z.of_nat (12 + 0) + Z.of_nat (8 + 0) + Z.of_nat (4 + 0)) [c4 ao'] _ Q4'
                ltac:(cbn; lia) _).
      exact Q5. }
    assert (LZ1 : length zr1' = 12%nat) by (unfold zr1'; rewrite length_firstn; lia).
    assert (LZ2 : length zr2' = 76%nat) by (unfold zr2'; rewrite length_skipn; lia).
     
    assert (ESF4 : gz_self g4 = gz_self g2) by (rewrite E4; reflexivity).
    assert (EPB4 : gz_path_blk g4 = gz_path_blk g2) by (rewrite E4; reflexivity).
    assert (EP4 : gz_path g4 = gz_path g2) by (rewrite E4; reflexivity).
    assert (EMS4 : gz_msg g4 = gz_msg g2) by (rewrite E4; reflexivity).
    assert (EER4 : gz_err g4 = gz_err g2) by (rewrite E4; reflexivity).
    assert (EI4 : gz_in g4 = gz_in g2) by (rewrite E4; reflexivity).
    assert (EO4 : gz_out g4 = gz_out g2) by (rewrite E4; reflexivity).
    assert (EIL4 : gz_in_live g4 = gz_in_live g2) by (rewrite E4; reflexivity).
    assert (EM4 : gz_mode g4 = gz_mode g2) by (rewrite E4; reflexivity).
    assert (EOL4 : gz_out_live g4 = gz_out_live g2).
    { unfold gz_out_live. rewrite EM4, HMODE, Z.eqb_refl. rewrite E4. reflexivity. }
    assert (EBF4 : gz_bufs g4 = gz_bufs g2) by (rewrite E4; reflexivity).
    assert (ES4 : gz_strm g4 = GzInf z' s') by (rewrite E4; reflexivity).
    assert (EMID4 : gz_mid g4 = gz_mid g2) by (rewrite E4; reflexivity).
    assert (RD2 : gz_rd g2 = true) by (unfold gz_rd; rewrite HMODE; apply Z.eqb_refl).
    assert (RD4 : gz_rd g4 = true) by (rewrite E4; exact RD2).
    assert (NL4 : gz_next_live g4 = gz_next_live g2).
    { unfold gz_next_live. rewrite RD4, RD2. rewrite E4. reflexivity. }
     
    assert (HLM : forall b, In b (gz_mid g2) -> L3 b = L1 b)
      by (intros b Hb; exact (HL3 b (mid_blks g2 b Hb) (mid_not_strm g2 b ND Hb))).
    assert (BLK : forall b a n, In b (gz_mid g2) -> blk_is L1 b a n -> blk_is L3 b a n).
    { intros b a n Hb (k & Ek & Ak & Sk). exists k. rewrite (HLM b Hb). exact (conj Ek (conj Ak Sk)). }
    assert (MGM : forall b k a, In b (gz_mid g2) -> L1 b = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
                    (p <= a < p + 148 /\ ~ (p + 64 <= a < p + 76))
                    \/ (exists b k, In b (gz_owned g2) /\ ~ In b (gz_strm_blks (gz_strm g2)) /\ L1 b = Some k
                                    /\ blk_addr k <= a < blk_addr k + blk_size k)).
    { intros b k a Hb Ek Ha. right. exists b, k. split; [exact (mid_owned g2 b Hb) |].
      split; [exact (mid_not_strm g2 b ND Hb) | exact (conj Ek Ha)]. }
    assert (MGS : DrvAgree.magree psegsS (fun a => p <= a < p + 148 /\ ~ (p + 64 <= a < p + 76)) m2 m4)
      by exact (mg_weak _ _ m2 m4 MG (fun a H => or_introl H)).
     
    set (OLD := gz_cells g2 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
    set (NEW := gz_cells g4 pa ma ia oa nx st0 jk hw ef rs fn ni no' ao' pad1 pad2 zr1' zr2').
    assert (EQA : firstn 11 NEW = firstn 11 OLD).
    { unfold NEW, OLD. cbn [gz_cells firstn]. rewrite NL4, E4. reflexivity. }
    assert (EQC : firstn 3 (skipn 11 NEW) = [c4 dv; c4 jv; c4 hv]).
    { unfold NEW. cbn [gz_cells firstn skipn]. unfold pick. rewrite RD4, E4. reflexivity. }
    assert (EQB : firstn 14 (skipn 14 NEW) = firstn 14 (skipn 14 OLD)).
    { unfold NEW, OLD. cbn [gz_cells firstn skipn]. rewrite E4. reflexivity. }
    assert (EQD : skipn 28 NEW = [CB 12 zr1'; c8 no'; c4 ao'; CB 76 zr2']).
    { unfold NEW. cbn [gz_cells skipn]. rewrite E4. reflexivity. }
    assert (P0 : rw_cells psegsS m4 p (firstn 11 OLD)).
    { pose proof (cells_piece m2 p OLD 0 11 HC) as Q. change (Z.of_nat (cells_size (firstn 0 OLD))) with 0 in Q.
      rewrite Z.add_0_r in Q. refine (cells_keep _ m2 m4 _ _ MGS _ Q). cbn. intros a Ha. lia. }
    assert (P1 : rw_cells psegsS m4 (p + 64) [c4 dv; c4 jv; c4 hv]).
    { refine (join_at _ _ (p + 68) [c4 dv] _ C64 ltac:(cbn; lia) _).
      exact (join_at _ _ (p + 72) [c4 jv] _ C68 ltac:(cbn; lia) C72). }
    assert (P2 : rw_cells psegsS m4 (p + 76) (firstn 14 (skipn 14 OLD))).
    { refine (cells_keep _ m2 m4 _ _ MGS _ (cells_piece m2 p OLD 14 14 HC)). cbn. intros a Ha. lia. }
    assert (CNEW : rw_cells psegsS m4 p NEW).
    { change NEW with (firstn 11 NEW ++ firstn 3 (skipn 11 NEW) ++ firstn 14 (skipn 14 NEW) ++ skipn 28 NEW).
      rewrite EQA, EQC, EQB, EQD.
      refine (join_at _ _ (p + 64) _ _ P0 ltac:(cbn; lia) _).
      refine (join_at _ _ (p + 76) _ _ P1 ltac:(cbn; lia) _).
      exact (join_at _ _ (p + 148) _ _ P2 ltac:(cbn; lia) CWN). }
    exists pa, ma, ia, oa, nx, st0, jk, hw, ef, rs, fn, ni, no', ao', pad1, pad2, zr1', zr2'.
    split.
    { destruct HS as (k & Ek & Ak & Sk). exists k. rewrite ESF4.
      rewrite (HL3 (gz_self g2) ltac:(rewrite blks_mid; left; reflexivity) (self_not_strm g2 ND)).
      exact (conj Ek (conj Ak Sk)). }
    split; [exact CNEW |].
    split; [exact L1' |]. split; [exact L2' |]. split; [exact LZ1 |]. split; [exact LZ2 |].
    split.
    {  
      rewrite E4.
      destruct HRG as (Rhv & Rps & Rmd & Rfd & Rsz & Rwt & Rdr & Rjk & Rhw & Rag & Rst & Ref & Rpt & Rlv & Rsg & Rrs & Rfn
                       & Rsk & Rer & Rai & Rao & Rbo & Rpb).
      exact (conj Rhv (conj Rps (conj Rmd (conj Rfd (conj Rsz (conj Rwt (conj RD (conj RJ (conj RH (conj Rag (conj Rst
               (conj Ref (conj Rpt (conj Rlv (conj Rsg (conj Rrs (conj Rfn (conj Rsk (conj Rer (conj Rai (conj Rao
               (conj Rbo Rpb)))))))))))))))))))))). }
    split.
    {  
      destruct HREST as (Hpb & Hpc & Hmsg & Hbuf & Hst).
      unfold gzrest. rewrite EPB4, EP4.
      split; [exact (BLK _ _ _ (mid_path g2) Hpb) |].
      split.
      { destruct Hpb as (kp & Ekp & Ap & Sp). refine (cells_keep _ m2 m4 _ _ MG _ Hpc).
        intros a Ha. cbn [cells_size csize] in Ha. apply (MGM _ kp a (mid_path g2) Ekp). lia. }
      split.
      { unfold msg_ok in *. rewrite EMS4, EER4. destruct (gz_msg g2) as [| b s] eqn:EM; [exact Hmsg |].
        destruct Hmsg as (He & Hbk & Hmc). split; [exact He |].
        split; [exact (BLK b ma _ (mid_msg g2 b s EM) Hbk) |].
        destruct Hbk as (km & Ekm & Am & Sm). refine (cells_keep _ m2 m4 _ _ MG _ Hmc).
        intros a Ha. cbn [cells_size csize] in Ha. apply (MGM b km a (mid_msg g2 b s EM) Ekm). lia. }
      split.
      { rewrite EBF4. intros BF. destruct (Hbuf BF) as [Hbi Hbo]. rewrite EI4, EO4, EIL4, EOL4. split.
        - exact (buf_ok_keep _ m2 m4 L1 L3 _ _ _ _ Hbi (fun b s E => HLM b (mid_in g2 b s E)) MG
                   (fun b s k x E Ek Hx => MGM b k x (mid_in g2 b s E) Ek Hx)).
        - exact (buf_ok_keep _ m2 m4 L1 L3 _ _ _ _ Hbo (fun b s E => HLM b (mid_out g2 b s E)) MG
                   (fun b s k x E Ek Hx => MGM b k x (mid_out g2 b s E) Ek Hx)). }
      unfold gz_strm_ok. rewrite ES4. exact IR4. }
    split; [rewrite EBF4, EI4, EO4; exact HBF |].
    split; [left; rewrite EM4; exact HMODE |].
    assert (EOW4 : gz_owned g4 = gz_mid g2 ++ gz_inf_blks s') by (rewrite owned_mid, EMID4, ES4; reflexivity).
    intros b k Hb Hk. rewrite EOW4 in Hb. apply in_app_or in Hb as [Hb | Hb].
    - rewrite (HLM b Hb) in Hk. exact (HAP b k (mid_owned g2 b Hb) Hk).
    - rewrite (HL3s b Hb) in Hk. apply (HAP b k); [| exact Hk].
      rewrite owned_mid. apply in_or_app. right. exact (HSB b Hb).
  Qed.

  

  Local Definition hq_at (p SP lo B : Z) (r1 r8 r9 gp tp : word) (LB : list block) (g0 : gzst) (m0 : mem)
      (d0 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL0 : list block)
      (s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (QP : (Z * gzst) * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop) : Prop :=
    forall (v : Z) (g3 : gzst) (d3 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st3 : PState) (m3 : mem)
           (LBL3 : list block) (F3 : bvmap 5 word) (fc3 : bv 32)
           (w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 : word),
      GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
        (Z_to_bv 64 (SP + -32)) tp LB LBL0
        (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0 st3 d3 m3 LBL3 fc3 B ->
      mem_inv psegsS m3 -> stk psegsS m3 (SP + -32) SP ->
      GzCallP.gz_lkeep bmapS d0 d3 LBL0 LBL3 -> GzKeepSeqP.gz_oldkeep d0 d3 ->
      @GzReadPW2.rd_hpostW2 psegsS gz_defrep gz_infrep _ snd p (v, g3) m3 (bmapS (DState.d_blocks d3) LBL3) ->
      GzReadPW2.blk_mkeep g0 g3 (bmapS (DState.d_blocks d0) LBL0) (bmapS (DState.d_blocks d3) LBL3) ->
      GzReadRun.gz_msgok g3 -> GzReadRun.gz_rdWB g3 ->
      gz_in_heap (bmapS (DState.d_blocks d3) LBL3) g3 (LB ++ LBL3) ->
      GzReadPW2.rd_f2s g3 d3 ->
      QP ((v, g3), d3) st3
        (MS (mkR r1 (Z_to_bv 64 SP) gp tp w5 w6 w7 r8 r9 (Z_to_bv 64 v) w11 w12 w13 w14 w15 w16 w17 s2 s3 s4 s5 s6 s7 s8
                 s9 s10 s11 w28 w29 w30 w31) F3 (ret_pc r1) fc3 None m3 (seg_rom psegsS)).

  

  Local Lemma reset_end : forall (p SP lo B T0 RETPC jv : Z) (r1 r8 r9 gp tp raX : word) (j : list byte)
      (LB : list block) (g0 g2 : gzst) (m0 m2 : mem) (st0 st1 : PState)
      (d0 d1 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL0 LBL1 : list block) (F' : bvmap 5 word)
      (fc0 fc' : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (QP : (Z * gzst) * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop),
    0 < p -> p + 248 <= ATOP -> ATOP <= SP + -32 -> SP < 2 ^ 64 ->
    0 <= RETPC < 2 ^ 64 -> RETPC mod 2 = 0 -> -2^31 <= jv < 2^31 ->
    GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
      (GZLOOK_D - 32) T0 m0 st0 d0 LB LBL0 raX (Z_to_bv 64 (SP + -32)) tp fc0 lo B ->
    GzReadP.rep psegsS gz_defrep gz_infrep m0 (bmapS (DState.d_blocks d0) LBL0) p g0 ->
    gz_in_heap (bmapS (DState.d_blocks d0) LBL0) g0 (LB ++ LBL0) ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
      (Z_to_bv 64 (SP + -32)) tp LB LBL0
      (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0 st1 d1 m2 LBL1 fc' B ->
    GzCallP.gz_lkeep bmapS d0 d1 LBL0 LBL1 -> GzKeepSeqP.gz_oldkeep d0 d1 ->
    GzReadPW2.blk_mkeep g0 g2 (bmapS (DState.d_blocks d0) LBL0) (bmapS (DState.d_blocks d1) LBL1) ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g2 (LB ++ LBL1) ->
    gz_strm g2 = gz_strm g0 ->
    DState.d_sched32 d1 = DState.d_sched32 d0 -> DState.d_cfg d1 = DState.d_cfg d0 ->
    DState.d_alloc_n d0 <= DState.d_alloc_n d1 -> DState.d_alloc_n d1 < 2 ^ 31 ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
    GzReadP.rep psegsS gz_defrep gz_infrep m2 (bmapS (DState.d_blocks d1) LBL1) p g2 ->
    GzReadM.gz_rhinv g2 -> GzReadRun.gz_wq g2 -> GzReadRun.gz_ui g2 -> GzReadRun.gz_msgok g2 ->
    GzReadRun.gz_rdWB g2 -> GzReadPW2.rd_f2s g2 d1 -> 0 < gz_size g2 ->
    (forall a, SP + -32 <= a < SP -> ~ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp tp a) ->
    rw_cells psegsS m2 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
     
    (forall (m3 : mem) (F3 : bvmap 5 word) (fc3 : bv 32) (x0 x1 x2 y0 y1 y2 y3 y4 y5 y6 y7 x3 x4 x5 x6 : word),
       DrvAgree.magree psegsS (fun a => p <= a < p + 136) m2 m3 ->
       rw_cells psegsS m3 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] -> stk psegsS m3 lo (SP + -32) ->
       mem_inv psegsS m3 ->
       evt psegsS (GzLookSegP.glk_ret lo [(p + 64, p + 76)] 0
                     (fun m' => rw_cells psegsS m' (p + 64)
                                  [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 jv); C4 (Z_to_bv 64 GZIP)])
                     r1 (Z_to_bv 64 SP) gp tp r8 r9 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F3 fc3 m3)
         (MS (mkR (Z_to_bv 64 RETPC) (Z_to_bv 64 (SP + -32)) gp tp x0 x1 x2 (Z_to_bv 64 p) (Z_to_bv 64 (p + 136))
                  y0 y1 y2 y3 y4 y5 y6 y7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x3 x4 x5 x6)
             F3 (Z_to_bv 64 RETPC) fc3 None m3 (seg_rom psegsS))) ->
     
    hq_at p SP lo B r1 r8 r9 gp tp LB g0 m0 d0 LBL0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 QP ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                    (fun hk => ZIface.sbind (GzReadM.gz_inf_reset hk g2)
                                 (fun g3 => ZIface.sret (0, gz_set_direct 0 (gz_set_junk jv (gz_set_how GZIP g3))))) d1)
      st1 QP
      (MS (mkR (Z_to_bv 64 RETPC) (Z_to_bv 64 (SP + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (p + 136))
               (Z_to_bv 64 (p + 136)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F' (Z_to_bv 64 AddrPS.f_inflateReset) fc' None m2 (seg_rom psegsS)).
  Proof.
    intros p SP lo B T0 RETPC jv r1 r8 r9 gp tp raX j LB g0 g2 m0 m2 st0 st1 d0 d1 LBL0 LBL1 F' fc0 fc'
      t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 QP
      HP0 HPB HSPA HSP64 HRPC HRE2 HJV CPRE Hrep Hheap Hcp Hlk OKP Hmk Hih EST2 Esc Ecf ANle ANlt SW1
      Hrep2 Hrh2 Hwq2 Hui2 Hmok2 Hwb2 F2S S0' HFX FR2 RETB HQ.
    set (L0 := bmapS (DState.d_blocks d0) LBL0) in *.
    set (L1 := bmapS (DState.d_blocks d1) LBL1) in *.
    pose proof CPRE as CP0.
    destruct CP0 as ((HR & HL0 & ND0 & _ & _ & (_ & ST0 & HLOD & MI0 & _ & _) & _ & _ & HATOP & _)
                     & (_ & _ & _ & _ & _ & _ & _ & _ & AN0 & BUD0 & _ & IDS0)).
    destruct IDS0 as (LT0 & _).
    pose proof Hheap as (NDg & HINg & _).
    assert (NDown : List.NoDup (gz_blks g0)) by exact (proj1 (NoDup_ListNoDup _) NDg).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (USP : bv_unsigned (Z_to_bv 64 (SP + -32)) = SP + -32) by (apply ulit; clear - ALO HSPA HSP64; lia).
    assert (HPB64 : p + 248 <= 2 ^ 64) by (clear - HPB HSPA HSP64; lia).
    pose proof Hcp as Hcp0.
    destruct Hcp0 as ((MI2 & ST2 & _ & HR2 & LR2 & RP2 & _) & _).
    rewrite USP in ST2, RP2.
    pose proof Hrep2 as Hrep2'. unfold GzReadP.rep, gzrep in Hrep2'.
    destruct Hrep2' as (pa2 & ma2 & ia2 & oa2 & nx2 & st02 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & q12 & q22
                        & z12 & z22 & Hself2 & HCL2 & LQ1 & LQ2 & LZ1 & LZ2 & HRG2 & HREST2 & HBF2 & HMD2 & HAP2).
    pose proof Hrh2 as (HMODE2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSTR13 & _ & _ & _ & HCAR2 & _).
     
    destruct (HSTR13 S0') as (z & s & ES).
    assert (ND2 : List.NoDup (gz_blks g2)) by exact (proj1 (NoDup_ListNoDup _) (proj1 Hih)).
    assert (Etp : tp = Z_to_bv 64 RATPS) by (destruct CPRE as (_ & E & _); exact E).
    assert (HSELF0 : blk_is L0 (gz_self g0) p 248).
    { pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
      destruct Hrep0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS0 & _). exact HS0. }
    assert (CPI : GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                    IRESET_STACK_S 0 m2 st1 d1 LB LBL1 (Z_to_bv 64 RETPC) (Z_to_bv 64 (SP + -32)) tp fc' lo B).
    { apply (GzDpostSeqP.gz_call_pre_next psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
               rauxv_okS RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
               (GZLOOK_D - 32) T0 IRESET_STACK_S 0 m0 st0 d0 LB LBL0
               raX (Z_to_bv 64 RETPC) (Z_to_bv 64 (SP + -32)) tp fc0 lo B
               (fun a => gzfp L0 p g0 a \/ GzReadP.no_buf a) st1 d1 m2 LBL1 fc' CPRE Hcp).
      - intros a [Ha | []]. exact (fp_in_blks L0 p g0 (LB ++ LBL0) a Hheap HSELF0 Ha).
      - intros i Hi [Hxi | []].
        apply (GZ_RHEAP_TLS st0 (LB ++ LBL0) m0 (bv_unsigned tp - 48 + i) HR
                 (fp_in_blks L0 p g0 (LB ++ LBL0) _ Hheap HSELF0 Hxi)).
        rewrite <- Etp. clear - Hi. lia.
      - clear - HD_IRESET. lia.
      - rewrite (ulit RETPC HRPC). exact HRE2.
      - exact Esc.
      - exact Ecf.
      - exact ANle.
      - clear - ANlt. lia. }
    pose proof CPI as ((_ & _ & ND1 & _) & (_ & _ & _ & _ & _ & _ & _ & _ & AN01 & _ & _ & IDS1)).
    destruct IDS1 as (LT1 & _).
    assert (INC1 : incl (gz_blks g2) (map fst (DState.d_blocks d1))).
    { intros b0 Ib0. destruct Hih as (_ & HINh & _). destruct (HINh b0 Ib0) as (k & Ek & _).
      exact (GzKeepSeqP.lookup_some_in_k _ b0 _ (GZ_BMAP_LOOKUP _ _ b0 k LR2 Ek)). }
    pose proof HREST2 as (_ & _ & _ & _ & HST2). unfold gz_strm_ok in HST2. rewrite ES in HST2.
    destruct (HCAR2 z s ES) as (_ & CQ & CW & _).
    assert (INS : forall b, In b (gz_inf_blks s) -> In b (gz_blks g2)).
    { intros b Hb. rewrite blks_mid, ES. right. apply in_or_app. right. exact Hb. }
    assert (NDs : List.NoDup (gz_inf_blks s)).
    { pose proof ND2 as N. rewrite blks_mid, ES in N. apply NoDup_cons_iff in N as [_ N].
      exact (NoDup_app_remove_l _ _ N). }
    assert (IDS : GzCloseCalleeS.ids_listed bmapS d1 LBL1 (gz_inf_blks s)).
    { split; [exact (proj2 (NoDup_ListNoDup _) NDs) |]. intros b Hb. destruct Hih as (_ & HINh & _).
      destruct (HINh b (INS b Hb)) as (k & Ek & _).
      split; [rewrite (GZ_BMAP_LOOKUP _ _ b k LR2 Ek); discriminate |].
      exists k. split; [exact Ek | exact (BMAP_IN _ _ b k Ek)]. }
    assert (SIL : GzReadCalleeS.strm_in_listed bmapS d1 LBL1 (p + 136) (gz_inf_blks s)).
    { pose proof Hself2 as (ks & Eks & Aks & Sks). exists ks.
      split; [exact (BMAP_IN _ _ _ ks Eks) |].
      split; [clear - Aks Sks; lia |]. split; [unfold GzReadCalleeS.ZSTRM_SIZE_R; clear - Aks Sks; lia |].
      intros b Hb Eb. destruct Hih as (_ & _ & INJh).
      assert (E : b = gz_self g2)
        by exact (INJh b (gz_self g2) ks ks (INS b Hb) ltac:(rewrite blks_mid; left; reflexivity) Eb Eks eq_refl).
      apply (self_not_strm g2 ND2). rewrite <- E, ES. exact Hb. }
    assert (U136 : bv_unsigned (Z_to_bv 64 (p + 136)) = p + 136) by (apply ulit; clear - HP0 HPB64; lia).
    pose proof (HIRESET (Z_to_bv 64 RETPC) (Z_to_bv 64 (SP + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                  (Z_to_bv 64 (p + 136)) (Z_to_bv 64 (p + 136)) a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F' fc' m2 st1 d1 LB LBL1 (p + 136) z s lo B
                  U136 HST2 CQ CW IDS SIL CPI) as HIR.
    apply (reset_seq g2 z s (fun g3 => (0, gz_set_direct 0 (gz_set_junk jv (gz_set_how GZIP g3)))) d1 st1 _ QP _
             ES ND2 SW1 INC1 ND1 LT1 AN01 ltac:(clear - ANlt; lia) HIR).
    intros [[s' z'] rcv] d3 st3 ms3 gh3 Erun3 Eerr3 Esys3 AN3 Esc3 Ecf3 SW3 OKP3 HQ0.
    cbn [fst snd] in Erun3 |- *.
    unfold GzReadCalleeS.callee_postR in HQ0. cbv beta iota in HQ0.
    destruct HQ0 as (t0'' & t1'' & t2'' & e1 & e2 & e3 & e4 & e5 & e6 & e7 & t3'' & t4'' & t5'' & t6'' & F'' & fc''
                     & m3 & LBL3 & Ems3 & Hcp3 & HR3).
    destruct HR3 as (fr & Efr & FRP & PRM & IR3 & CQ3).
    subst ms3.
    set (g3 := gz_set_strm (GzInf z' s') g2) in *.
    set (g4 := gz_set_direct 0 (gz_set_junk jv (gz_set_how GZIP g3))) in *.
    set (L3m := bmapS (DState.d_blocks d3) LBL3) in *.
    rewrite (ret_pc_even RETPC); [| clear - HRPC; lia | exact HRE2].
    pose proof Hcp3 as ((MI3 & ST3 & _ & HR3 & LR3 & RP3 & _) & _).
    rewrite USP in ST3, RP3.
    pose proof Hih as (_ & HINh & INJh).
     
    destruct FRP as (FP1 & FP2 & FP3 & FP4).
    assert (FRS : forall b, In b fr -> In b (gz_inf_blks s)).
    { intros b Hb. apply (Permutation_in b (Permutation_sym PRM)). apply in_or_app. left. exact Hb. }
    assert (S'S : forall b, In b (gz_inf_blks s') -> In b (gz_inf_blks s)).
    { intros b Hb. apply (Permutation_in b (Permutation_sym PRM)). apply in_or_app. right. exact Hb. }
    assert (NDfr : List.NoDup (fr ++ gz_inf_blks s')) by exact (Permutation_NoDup PRM NDs).
    assert (FRD : forall b, In b (gz_inf_blks s') -> ~ In b fr).
    { intros b Hb Hf. exact (nodup_app_disj fr _ b NDfr Hf Hb). }
    assert (HL3 : forall b, In b (gz_blks g2) -> ~ In b fr -> L3m b = L1 b).
    { intros b Hb Hn. destruct (HINh b Hb) as (k & Ek & _). rewrite Ek. exact (FP4 b k Hn Ek). }
    assert (NSF : ~ In (gz_self g2) fr).
    { intros Hf. apply (self_not_strm g2 ND2). rewrite ES. exact (FRS _ Hf). }
    assert (KL3 : forall b k, In b (gz_blks g2) -> ~ In b fr -> L1 b = Some k -> In k (LB ++ LBL3)).
    { intros b k Hb Hn Ek. destruct (HINh b Hb) as (k' & Ek' & Ik'). rewrite Ek in Ek'. injection Ek' as <-.
      apply in_app_or in Ik' as [I | I]; [apply in_or_app; left; exact I |].
      apply in_or_app. right. apply (FP3 k I). intros b' Hb' Eb'. apply Hn.
      assert (E : b' = b) by exact (INJh b' b k k (INS b' (FRS b' Hb')) Hb Eb' Ek eq_refl).
      rewrite <- E. exact Hb'. }
    assert (NDB1 : List.NoDup (map blk_id LBL1)).
    { pose proof (GZ_RHEAP_NODUP st1 (LB ++ LBL1) m2 HR2) as N. rewrite map_app in N.
      exact (NoDup_app_remove_l _ _ N). }
    assert (LK13 : GzCallP.gz_lkeep bmapS d1 d3 LBL1 LBL3).
    { intros x e k Lx1 Lx3 Ek.
      assert (NX : ~ In x fr).
      { intros Hxf. rewrite FP2 in Lx3.
        assert (EX : existsb (N.eqb x) fr = true)
          by (apply existsb_exists; exists x; split; [exact Hxf | apply N.eqb_refl]).
        rewrite EX in Lx3. discriminate Lx3. }
      apply (FP3 k (BMAP_IN _ _ x k Ek)). intros b Hb Eb. apply NX.
      rewrite <- (GZ_BMAP_INJ _ _ b x k LR2 ND1 NDB1 Eb Ek). exact Hb. }
    assert (SELF2' : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL1) a).
    { intros a Ha. pose proof Hself2 as (ks & Eks & Aks & Sks).
      destruct (HINh (gz_self g2) ltac:(unfold gz_blks; left; reflexivity)) as (ks' & Eks' & Iks).
      rewrite Eks in Eks'. injection Eks' as <-. exists ks. split; [exact Iks | clear - Ha Aks Sks; lia]. }
    assert (SELF3 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL3) a).
    { intros a Ha. pose proof Hself2 as (ks & Eks & Aks & Sks).
      exists ks.
      split; [exact (KL3 (gz_self g2) ks ltac:(unfold gz_blks; left; reflexivity) NSF Eks) | clear - Ha Aks Sks; lia]. }
     
    assert (NXS3 : forall a, GzCallP.gz_in_blks (LB ++ LBL1) a ->
                     ~ (((p + 136 + 12 <= a < p + 136 + GzReadCalleeS.ZSTRM_SIZE_R)
                         \/ gz_blks_fp L1 (gz_inf_blks s) a)
                        \/ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp tp a) ->
                     0 <= a < 2 ^ 64 -> m3 (wa a) = m2 (wa a) /\
                       (wview psegsS m2 (wa a) <> None -> wview psegsS m3 (wa a) <> None)).
    { intros a Hb Hn Ha.
      exact (GZ_RPRES_CLIENT (LB ++ LBL1) (SP + -32) _ m2 m3 a RP3 Ha (GZ_RCLIENT_BLK _ _ _ Hb) Hn). }
    assert (MG23 : DrvAgree.magree psegsS
                     (fun a => p <= a < p + 148
                               \/ (exists b k, In b (gz_owned g2) /\ ~ In b (gz_strm_blks (gz_strm g2))
                                               /\ L1 b = Some k /\ blk_addr k <= a < blk_addr k + blk_size k))
                     m2 m3).
    { intros a Ha Hp.
      assert (Hb : GzCallP.gz_in_blks (LB ++ LBL1) a).
      { destruct Hp as [Hp | (b & k & Ib & _ & Ek & Hr)]; [apply SELF2'; clear - Hp; lia |].
        destruct (HINh b (owned_blks g2 b Ib)) as (k' & Ek' & Ik'). rewrite Ek in Ek'. injection Ek' as <-.
        exists k. split; [exact Ik' | exact Hr]. }
      apply (NXS3 a Hb); [| exact Ha].
      intros [[Hw | (b & k & Hb' & Ek & Hr)] | Hxs].
      - unfold GzReadCalleeS.ZSTRM_SIZE_R in Hw.
        destruct Hp as [Hp | (b & k & Ib & _ & Ek & Hr)]; [clear - Hw Hp; lia |].
        pose proof (HAP2 b k Ib Ek) as AP. clear - Hw Hr AP. lia.
      - assert (Is : In b (gz_strm_blks (gz_strm g2))) by (rewrite ES; exact Hb').
        destruct Hp as [Hp | (bb & kk & Ibb & Nsb & Ekb & Hrb)].
        + pose proof (HAP2 b k (in_owned_strm g2 b Is) Ek) as AP. clear - Hp Hr AP. lia.
        + assert (NE : b <> bb) by (intros E; apply Nsb; rewrite <- E; exact Is).
          pose proof (blks_disj st1 (LB ++ LBL1) m2 L1 g2 b bb k kk HR2 Hih
                        (owned_blks g2 b (in_owned_strm g2 b Is)) (owned_blks g2 bb Ibb) NE Ek Ekb) as DJ.
          clear - Hr Hrb DJ. lia.
      - revert Hxs. rewrite Etp. exact (GZ_HEAP_APART_XSYS st1 (LB ++ LBL1) m2 a HR2 Hb). }
    assert (FR3 : rw_cells psegsS m3 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
    { refine (frame_kept LB LBL1 SP _ m2 m3 [CB 8 j; C8 r9; C8 r8; C8 r1] st1 HR2 HSPA ltac:(clear - HSP64; lia) RP3 _
                eq_refl FR2).
      intros a Ha [[Hw | (b & k & Hb & Ek & Hr)] | Hxs].
      - unfold GzReadCalleeS.ZSTRM_SIZE_R in Hw. clear - Hw Ha HSPA HPB. lia.
      - change (L1 b = Some k) in Ek.
        destruct (HINh b (INS b Hb)) as (k' & Ek' & Ik'). rewrite Ek in Ek'. injection Ek' as <-.
        pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m2 k HR2 Ik') as (K0 & _ & K2).
        clear - Hr K2 Ha HSPA. lia.
      - exact (HFX a Ha Hxs). }
     
    assert (MGH : DrvAgree.magree psegsS (fun a => p <= a < p + 136) m2 m3).
    { apply (mg_weak _ _ m2 m3 MG23). intros a H. left. clear - H. lia. }
    eapply evt_cut; [eapply (RETB m3 F'' fc''); [exact MGH | exact FR3 | exact ST3 | exact MI3] |].
    intros ms4 (w0 & w1 & w2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & w3 & w4 & w5 & w6 & m4 & Ems4 & MU4 & WM4 & MI4
                & STf & C3).
    subst ms4. apply evt_done.
    assert (MU4o : forall x, ~ (p + 64 <= x < p + 76) -> 0 <= x < 2 ^ 64 -> m4 (wa x) = m3 (wa x)).
    { intros x H1 Hb. apply MU4. rewrite wa_unsigned by exact Hb. cbn [Frame.outside]. exact (conj H1 I). }
    pose proof (cells_field m4 (p + 64) _ 0 C3) as C64z.
    pose proof (cells_field m4 (p + 64) _ 1 C3) as C68z.
    pose proof (cells_field m4 (p + 64) _ 2 C3) as C72'.
    cbn [firstn skipn] in C64z, C68z, C72'.
    match type of C64z with rw_cells _ _ ?a _ => replace a with (p + 64) in C64z by (cbn; clear; lia) end.
    match type of C68z with rw_cells _ _ ?a _ => replace a with (p + 68) in C68z by (cbn; clear; lia) end.
    match type of C72' with rw_cells _ _ ?a _ => replace a with (p + 72) in C72' by (cbn; clear; lia) end.
    assert (FR4 : rw_cells psegsS m4 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
    { refine (cells_keep (fun a => SP + -32 <= a < SP) m3 m4 _ _ _ _ FR3).
      - intros a Ha Hr. split; [apply MU4o; [clear - Hr HSPA HPB; lia | exact Ha] | apply WM4].
      - intros a Ha. cbn [cells_size csize Nat.add] in Ha. clear - Ha. lia. }
    assert (SK4 : stk psegsS m4 (SP + -32) SP).
    { pose proof (Frame.stk_of_rw_cells psegsS m4 _ _ FR4) as SK. cbn [cells_size csize Nat.add] in SK.
      replace (SP + -32 + Z.of_nat 32) with SP in SK by (clear; lia). exact SK. }
     
    assert (ESg0 : gz_strm g0 = GzInf z s) by (rewrite <- EST2; exact ES).
    assert (CPA : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                    rauxv_okS (Z_to_bv 64 (SP + -32)) tp LB LBL0 (fun a => gzfp L0 p g0 a \/ GzReadP.no_buf a)
                    lo m0 st3 d3 m3 LBL3 fc'' B).
    { pose proof Hcp as (DP2 & XP2). pose proof Hcp3 as (DP3 & XP3).
      pose proof DP2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & KP2).
      pose proof (GzDpostSeqP.gz_dpost_trans psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                    rauxv_okS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST (Z_to_bv 64 (SP + -32)) tp LB LBL0
                    LBL1 LBL3 _ _ lo B m0 m2 m3 st1 st3 d1 d3 DP2 DP3 KP2) as DP.
      refine (cpost_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ (conj DP XP3) _).
      intros a [Ha | [Hw | (b & k & Hb & Ek & Hr)]]; [exact Ha | |].
      - unfold GzReadCalleeS.ZSTRM_SIZE_R in Hw. left. left. clear - Hw. lia.
      - change (L1 b = Some k) in Ek.
        assert (I0 : In b (gz_blks g0)).
        { rewrite blks_mid, ESg0. right. apply in_or_app. right. exact Hb. }
        left. right. exists b, k. split; [exact I0 |].
        split; [intros E; apply (self_not_strm g0 NDown); rewrite <- E, ESg0; exact Hb |].
        split; [transitivity (L1 b); [symmetry; exact (Hmk b I0 (INS b Hb)) | exact Ek] | exact Hr]. }
    assert (CPF : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                    rauxv_okS (Z_to_bv 64 (SP + -32)) tp LB LBL0 (fun a => gzfp L0 p g0 a \/ GzReadP.no_buf a)
                    lo m0 st3 d3 m4 LBL3 fc'' B).
    { eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE
                GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                _ _ m0 st0 d0 LB LBL0 raX (Z_to_bv 64 (SP + -32))
                (Z_to_bv 64 (SP + -32)) tp fc0 fc'' lo B m0 m3 m4 _ _ st3 d3 LBL3 CPRE);
        [ rewrite USP; clear - HD_LOOK64; lia | intros; reflexivity | exact (wmono_refl psegsS m0) | exact CPA | | exact WM4
        | exact MI4 | | intros a Ha; left; exact Ha ].
      - intros x _ Hn. apply MU4. cbn [Frame.outside].
        split; [| exact I]. intros Hxw; apply Hn; split; [left; left; clear - Hxw; lia | apply SELF3; clear - Hxw; lia].
      - rewrite USP. clear - HSPA HSP64 ALO.
        split; [lia | split; [lia | intros a Ha; lia]]. }
     
    assert (LK03 : GzCallP.gz_lkeep bmapS d0 d3 LBL0 LBL3).
    { exact (lkeep_transS d0 d1 d3 LBL0 LBL1 LBL3 Hlk LK13 OKP3 LT0 ANle HL0 LR2 NDB1). }
    assert (OK03 : GzKeepSeqP.gz_oldkeep d0 d3).
    { intros x e Hxa H3. apply OKP; [exact Hxa |]. apply OKP3; [clear - Hxa ANle; lia | exact H3]. }
     
    assert (BL4 : forall b, In b (gz_blks g4) -> In b (gz_blks g2) /\ ~ In b fr).
    { intros b Hb. rewrite blks_mid in Hb.
      change (In b (gz_self g2 :: gz_mid g2 ++ gz_inf_blks s')) in Hb.
      destruct Hb as [<- | Hb].
      - split; [rewrite blks_mid; left; reflexivity | exact NSF].
      - apply in_app_or in Hb as [Hb | Hb].
        + split; [exact (mid_blks g2 b Hb) |]. intros Hf. apply (mid_not_strm g2 b ND2 Hb). rewrite ES.
          exact (FRS b Hf).
        + split; [exact (INS b (S'S b Hb)) | exact (FRD b Hb)]. }
    assert (NDs' : List.NoDup (gz_inf_blks s')) by exact (NoDup_app_remove_l _ _ NDfr).
    assert (IH4 : gz_in_heap L3m g4 (LB ++ LBL3)).
    { split; [| split].
      - apply (proj2 (NoDup_ListNoDup _)). rewrite blks_mid.
        change (List.NoDup ((gz_self g2 :: gz_mid g2) ++ gz_inf_blks s')).
        pose proof ND2 as N. rewrite blks_mid, ES in N.
        exact (nodup_app_sub (gz_self g2 :: gz_mid g2) _ _ N NDs' S'S).
      - intros b Hb. destruct (BL4 b Hb) as [I2 Nf]. destruct (HINh b I2) as (k & Ek & _).
        exists k. split; [rewrite (HL3 b I2 Nf); exact Ek | exact (KL3 b k I2 Nf Ek)].
      - intros b1' b2' k1 k2 I1 I2 E1' E2' Eid.
        destruct (BL4 b1' I1) as [I1' N1]. destruct (BL4 b2' I2) as [I2' N2].
        rewrite (HL3 b1' I1' N1) in E1'. rewrite (HL3 b2' I2' N2) in E2'.
        exact (INJh b1' b2' k1 k2 I1' I2' E1' E2' Eid). }
    assert (MK4 : GzReadPW2.blk_mkeep g0 g4 L0 L3m).
    { intros b I0 I4. destruct (BL4 b I4) as [I2 Nf]. rewrite (HL3 b I2 Nf). exact (Hmk b I0 I2). }
     
    destruct (GzReadRunPf.reset_facts GzReadUiPf.gz_resetH_ui ZHooksD.G0 g2 (ZHooksS.gs0 d1) g3 gh3 Hrh2
                (conj Hwb2 (conj Hwq2 Hui2)) (ex_intro _ z (ex_intro _ s ES)) Erun3) as (RH3 & RW3 & _).
    assert (FKR : fkeep (gz_fd g2) (GzReadM.gz_inf_reset (ZHooksS.hooksS ZHooksD.G0) g2)).
    { unfold GzReadM.gz_inf_reset. rewrite ES. cbv beta iota. apply fk_bind; [apply resetH_fk |].
      intros [[st' z''] rc']. cbv beta iota. apply fk_ret. }
    assert (EKR : GzRdErrno.ekeep (GzReadM.gz_inf_reset (ZHooksS.hooksS ZHooksD.G0) g2)).
    { unfold GzReadM.gz_inf_reset. rewrite ES. cbv beta iota. apply GzRdErrno.ek_bind;
        [apply GzRdErrno.resetH_ek |].
      intros [[st' z''] rc']. cbv beta iota. apply GzRdErrno.ek_ret. }
    assert (F2S4 : GzReadPW2.rd_f2s g4 d3).
    { split; [| split; [exact SW3 |]].
      - unfold GzReadPW2.rd_f2. rewrite Esys3. exact (FKR (ZHooksS.gs0 d1) g3 gh3 (proj1 F2S) Erun3).
      - rewrite Eerr3. exact (EKR (ZHooksS.gs0 d1) g3 gh3 (proj2 (proj2 F2S)) Erun3). }
     
    assert (IR4 : gz_infrep m4 L3m (p + 136) z' s').
    { apply (FIH m3 m4 L3m L3m (p + 136) z' s' IR3 (fun _ _ => eq_refl) WM4).
      intros a [Hz | (b & k & Hb & Ek & Hr)].
      - unfold gz_zs_kept in Hz. apply MU4o; clear - Hz HPB64 HP0; lia.
      - assert (I2 : In b (gz_blks g2)) by exact (INS b (S'S b Hb)).
        rewrite (HL3 b I2 (FRD b Hb)) in Ek.
        assert (Is : In b (gz_strm_blks (gz_strm g2))) by (rewrite ES; exact (S'S b Hb)).
        pose proof (HAP2 b k (in_owned_strm g2 b Is) Ek) as AP.
        destruct (HINh b I2) as (k' & Ek' & Ik'). rewrite Ek in Ek'. injection Ek' as <-.
        pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m2 k HR2 Ik') as (K0 & _ & K2).
        apply MU4o; clear - Hr AP K0 K2 AHI; lia. }
    destruct (wr_at_cellsP m4 (p + 148) 100
                ltac:(pose proof (wr_at_sub m4 (p + 136) 112 12 100 (GZ_INFREP_WR _ _ _ _ _ IR4)
                                    ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia)) as W;
                      replace (p + 136 + 12) with (p + 148) in W by (clear; lia); exact W)
                ltac:(clear; lia)) as (jw4 & CW4).
    assert (MG24 : DrvAgree.magree psegsS
                     (fun a => (p <= a < p + 148 /\ ~ (p + 64 <= a < p + 76))
                               \/ (exists b k, In b (gz_owned g2) /\ ~ In b (gz_strm_blks (gz_strm g2))
                                               /\ L1 b = Some k /\ blk_addr k <= a < blk_addr k + blk_size k))
                     m2 m4).
    { intros a Ha Hp.
      destruct (MG23 a Ha ltac:(destruct Hp as [[Hp _] | Hp]; [left; exact Hp | right; exact Hp]))
        as [E3 W3].
      split.
      - rewrite <- E3. apply MU4o; [| exact Ha].
        destruct Hp as [(_ & Hn) | (b & k & Ib & _ & Ek & Hr)]; [clear - Hn; lia |].
        pose proof (HAP2 b k Ib Ek) as AP. clear - Hr AP. lia.
      - intros Hw. apply WM4. exact (W3 Hw). }
    assert (REP4 : GzReadP.rep psegsS gz_defrep gz_infrep m4 L3m p g4).
    { exact (reset_rep m2 m4 L1 L3m p g2 pa2 ma2 ia2 oa2 nx2 st02 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q12 q22 z12 z22
               z' s' 0 jv GZIP jw4 Hself2 HCL2 LQ1 LQ2 LZ1 LZ2 HRG2 HREST2 HBF2 HAP2 HMODE2 ND2
               ltac:(intros b Hb; rewrite ES; exact (S'S b Hb))
               ltac:(intros b Hb Hn; apply (HL3 b Hb); intros Hf; apply Hn; rewrite ES; exact (FRS b Hf))
               ltac:(intros b Hb; exact (HL3 b (INS b (S'S b Hb)) (FRD b Hb)))
               MG24 C64z C68z C72' CW4 ltac:(clear; lia) HJV ltac:(unfold GZIP; clear; lia) IR4). }
    apply (HQ 0 g4 d3 st3 m4 LBL3 F'' fc''); [exact CPF | exact MI4 | exact SK4 | exact LK03 | exact OK03 | | exact MK4
           | exact Hmok2 | exact (proj1 RW3) | exact IH4 | exact F2S4].
    split; [split; [exact REP4 | exact (rhinv_reset g3 0 jv RH3 (ex_intro _ z' (ex_intro _ s' eq_refl)))] |].
    split; [exact (proj1 (proj2 RW3)) |]. split; [exact (proj2 (proj2 RW3)) |].
    intros E. change (GZIP = COPY) in E. unfold GZIP, COPY in E. discriminate E.
  Qed.

  

  Local Lemma look3_call : forall (p SP lo B T0 : Z) (r1 r8 r9 gp tp : word) (j : list byte) (LB : list block) (g0 : gzst)
      (m0 : mem) (st0 : PState) (d0 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL0 : list block)
      (F0 : bvmap 5 word) (fc0 : bv 32)
      (v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31 : word)
      (QP : (Z * gzst) * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop),
    0 < p -> p + 248 <= ATOP -> ATOP <= SP + -32 -> SP < 2 ^ 64 ->
    1 <= T0 <= GzReadP.GZLOOK_TICKS_S ->
    GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
      (GZLOOK_D - 32) T0 m0 st0 d0 LB LBL0 (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL)
      (Z_to_bv 64 (SP + -32)) tp fc0 lo B ->
    GzReadP.rep psegsS gz_defrep gz_infrep m0 (bmapS (DState.d_blocks d0) LBL0) p g0 ->
    gz_in_heap (bmapS (DState.d_blocks d0) LBL0) g0 (LB ++ LBL0) ->
    GzReadM.gz_rhinv g0 -> GzReadRun.gz_msgok g0 -> GzReadRun.gz_wq g0 -> GzReadRun.gz_ui g0 ->
    GzReadRun.gz_rdWB g0 ->
    gz_how g0 = LOOK -> 0 < gz_size g0 -> gz_have g0 = 0 ->
    GzBoundS.gz_lowU g0 -> GzBoundS.gz_sum g0 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP ->
    GzReadPW2.rd_f2s g0 d0 ->
    (forall a, SP + -32 <= a < SP -> ~ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp tp a) ->
    rw_cells psegsS m0 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
    hq_at p SP lo B r1 r8 r9 gp tp LB g0 m0 d0 LBL0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 QP ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                   (fun hk => ZIface.sbind (GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g0)
                                (fun a => look3_k a hk)) d0) st0 QP
      (MS (mkR (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL) (Z_to_bv 64 (SP + -32)) gp tp v5 v6 v7 (Z_to_bv 64 p)
               (Z_to_bv 64 (p + 136)) (Z_to_bv 64 p) v11 v12 v13 v14 v15 v16 v17 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 v28 v29 v30 v31)
          F0 (Z_to_bv 64 AddrPS.f_gz_avail) fc0 None m0 (seg_rom psegsS)).
  Proof.
    intros p SP lo B T0 r1 r8 r9 gp tp j LB g0 m0 st0 d0 LBL0 F0 fc0
      v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31 QP
      HP0 HPB HSPA HSP64 HT0 CPRE Hrep Hheap Hrh Hmok Hwq Hui Hwb0 Hhow HSZ HHV0 HLOW0 HSUM0 Hd HFX FR0 HQ.
    set (L0 := bmapS (DState.d_blocks d0) LBL0) in *.
    pose proof CPRE as CP0.
    destruct CP0 as ((HR & HL0 & ND0 & _ & _ & (_ & ST0 & HLOD & MI0 & _ & _) & _ & _ & HATOP & _)
                     & (_ & _ & _ & _ & _ & _ & _ & _ & AN0 & BUD0 & _ & IDS0)).
    destruct IDS0 as (LT0 & _).
    pose proof Hheap as (NDg & HINg & _).
    assert (NDown : List.NoDup (gz_blks g0)) by exact (proj1 (NoDup_ListNoDup _) NDg).
    assert (INCLown : incl (gz_blks g0) (map fst (DState.d_blocks d0))).
    { intros b0 Ib0. destruct (HINg b0 Ib0) as (k & Ek & _).
      exact (GzKeepSeqP.lookup_some_in_k _ b0 _ (GZ_BMAP_LOOKUP _ _ b0 k HL0 Ek)). }
    pose proof Hd as (Hf2 & HSW & HER0).
    assert (IL0 : GzReadRunPf.ilt g0) by exact (GzReadRunPf.ilt_of_rhinvE g0 (conj Hrh Hmok)).
    unfold GzReadP.GZLOOK_TICKS_S in HT0.
    assert (USP : bv_unsigned (Z_to_bv 64 (SP + -32)) = SP + -32) by (apply ulit; pose proof (@ATOP_lo rc); lia).
    eapply (callee_seq_keU psegsS
              (fun hk => GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g0) look3_k
              GzReadRunPf.n_rc 1 1 (gz_blks g0)
              (fun r kept => GzReadRunPf.ravail g0 r kept /\ GzReadM.gz_rhinv (snd r) /\ GzReadRun.gz_rdW (snd r))
              d0 st0 _ QP _
              (GzReadRunPf.avail_runLdW ZHooksD.G0 g0 (gz_blks g0) IL0 Hrh (conj Hwb0 (conj Hwq Hui)) HSZ
                 (Permutation_refl _))
              ltac:(intros a; unfold GzReadRunPf.n_rc; destruct (fst a =? -1); lia)
              look3_k_lfr (fun a kept gh HRa SWg => look3_k_tot g0 a kept gh (proj1 HRa) HSZ SWg)
              HSW NDown INCLown ND0 LT0 AN0 ltac:(clear - BUD0 HT0; lia)).
    -  
      pose proof (HAVAIL p g0 v11 v12) as HA1.
      unfold GzReadPW2.rdo_contractBKDH in HA1.
      eapply HA1; clear HA1.
      + split; [apply ulit; lia | split; reflexivity].
      + exact (cpre_weaken _ _ GZAVAIL_D GzReadP.GZAVAIL_TICKS_S m0 st0 d0 LB LBL0
                 (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL) (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL) (Z_to_bv 64 (SP + -32)) tp fc0 lo B CPRE
                 ltac:(clear - HD_AVAIL; lia) ltac:(unfold GzReadP.GZAVAIL_TICKS_S; clear - HT0; lia)
                 ltac:(vm_compute; reflexivity)).
      + exact Hrep.
      + exact Hheap.
      + split; [exact Hrh |]. split; [exact HSZ |].
        split; [exact Hwq |]. split; [exact Hui |]. rewrite Hhow. unfold LOOK, COPY. lia.
      + exact I.
      + exact I.
      + intros a [].
      + intros a [].
    -  
      intros [r0 g2] es d1 st1 ms1 gh1 Erun Eerr Esys (RW & RH2r & RDW2) EVO Ent Ean Esc Ecf SW1 OKP HQ1.
      cbv beta iota in HQ1.
      destruct HQ1 as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m2 & LBL1
                       & Ems & Hcp & Hlk & Hih & _ & Hhp & Hmk & Hcur2 & Hob2).
       
      assert (Hmok2 : GzReadRun.gz_msgok g2) by (destruct RW as (_ & (MO & _) & _); exact MO).
      assert (Hwb2 : GzReadRun.gz_rdWB g2) by (destruct RDW2 as (WB & _); exact WB).
      subst ms1. cbn [fst snd] in *.
      set (L1 := bmapS (DState.d_blocks d1) LBL1) in *.
      pose proof (avail_rc g0 _ _ _ Erun) as RC. cbn [fst] in RC.
      pose proof (avail_rk g0 _ _ _ Erun) as FPS2. unfold fps in FPS2. cbn [snd] in FPS2.
      destruct FPS2 as (FD2 & POS2 & SKP2).
      assert (F2S : GzReadPW2.rd_f2s g2 d1).
      { split; [| split; [exact SW1 |]].
        - unfold GzReadPW2.rd_f2. rewrite FD2, Esys.
          exact (avail_fk g0 (ZHooksS.gs0 d0) (r0, g2) gh1 Hf2 Erun).
        - rewrite Eerr. exact (GzRdErrno.avail_ek ZHooksD.G0 g0 (ZHooksS.gs0 d0) (r0, g2) gh1 HER0 Erun). }
      pose proof Hcp as Hcp0.
      destruct Hcp0 as ((MI2 & ST2 & _ & HR2 & LR2 & RP2 & _) & _).
      rewrite USP in ST2, RP2.
      assert (FR2 : rw_cells psegsS m2 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
      { refine (frame_kept LB LBL0 SP _ m0 m2 [CB 8 j; C8 r9; C8 r8; C8 r1] st0 HR HSPA ltac:(lia) RP2 _ eq_refl FR0).
        intros a Ha [[Hfp | []] | Hxs]; [| exact (HFX a Ha Hxs)].
        pose proof (gzfp_below st0 (LB ++ LBL0) m0 L0 p g0 a HR Hheap HPB Hfp). lia. }
      assert (SK2 : stk psegsS m2 (SP + -32) SP).
      { pose proof (Frame.stk_of_rw_cells psegsS m2 _ _ FR2) as SK. cbn [cells_size csize Nat.add] in SK.
        replace (SP + -32 + Z.of_nat 32) with SP in SK by lia. exact SK. }
      rewrite (ret_pc_even GzLookSegP.PC_GLK_AVAIL); [| unfold GzLookSegP.PC_GLK_AVAIL; lia | reflexivity].
      pose proof Hhp as Hhp0. destruct Hhp0 as ((Hrep2 & Hrh2) & Hwq2 & Hui2 & Hcpy2).
      cbn [snd] in Hrep2, Hrh2, Hwq2, Hui2, Hcpy2.
      assert (ESP : bv_unsigned (Z_to_bv 64 SP) = SP) by (apply ulit; pose proof (@ATOP_lo rc); lia).
       
      assert (EQRET : forall (v : Z) (Pm : mem -> Prop) (ms' : machine_state),
                 GzLookSegP.glk_ret lo [] v Pm r1 (Z_to_bv 64 SP) gp tp r8 r9 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F' fc' m2
                   ms' ->
                 evt psegsS (QP ((v, g2), d1) st1) ms').
      { intros v Pm ms' (w0 & w1 & w2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 & m' & Ems & MU' & WM' & MI'
                         & ST' & _).
        subst ms'. apply evt_done.
        assert (EQm : forall x, m' x = m2 x) by (intros x; exact (MU' x I)).
        apply (HQ v g2 d1 st1 m' LBL1 F' fc').
        - exact (cpost_fold (GZLOOK_D - 32) T0 SP lo B m0 m2 m' st0 st1 d0 d1 LB LBL0 LBL1 _ tp fc0 fc' _
                   ltac:(clear - HD_LOOK64; lia) HSPA HSP64 CPRE Hcp (fun x _ => EQm x) WM' MI').
        - exact MI'.
        - apply (Frame.stk_transport psegsS _ m2 m' (SP + -32) SP SK2 MU' WM'). intros x _. left. exact I.
        - exact Hlk.
        - exact OKP.
        - unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost. cbn [snd].
          split; [split; [| exact Hrh2] | exact (conj Hwq2 (conj Hui2 Hcpy2))].
          exact (gzrep_agree psegsS gz_defrep gz_infrep m2 m' L1 L1 p g2 FDH FIH Hrep2 WM' (fun _ _ => eq_refl)
                   (fun a _ => EQm (wa a))).
        - exact Hmk.
        - exact Hmok2.
        - exact Hwb2.
        - exact Hih.
        - exact F2S. }
       
      pose proof Hrep2 as Hrep2'. unfold GzReadP.rep, gzrep in Hrep2'.
      destruct Hrep2' as (pa2 & ma2 & ia2 & oa2 & nx2 & st02 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & q12 & q22
                          & z12 & z22 & Hself2 & HCL2 & LQ1 & LQ2 & LZ1 & LZ2 & HRG2 & HREST2 & HBF2 & HMD2 & HAP2).
      destruct (GzLoadWalkKitP.pf_rw_cells_firstn psegsS m2 p _ 26 HCL2) as [HD26 HT2].
      unfold gz_cells in HT2. cbn [firstn skipn] in HT2.
      change (p + Z.of_nat (cells_size _)) with (p + 136) in HT2.
      assert (L1z : length (firstn 4 z12) = 4%nat) by (rewrite length_firstn; clear - LZ1; lia).
      assert (L2z : length (skipn 4 z12) = 8%nat) by (rewrite length_skipn; clear - LZ1; lia).
      assert (L3z : length (firstn 4 z22) = 4%nat) by (rewrite length_firstn; clear - LZ2; lia).
      assert (L4z : length (firstn 8 (skipn 4 z22)) = 8%nat) by (rewrite length_firstn, length_skipn; clear - LZ2; lia).
      assert (L5z : length (skipn 12 z22) = 64%nat) by (rewrite length_skipn; clear - LZ2; lia).
      rewrite <- (firstn_skipn 4 z12) in HT2. rewrite (GzLoadWalkKitP.pf_split3 z22) in HT2.
      destruct (GzLoadWalkKitP.pf_zs_of_cells psegsS m2 (p + 136) _ _ _ _ _ _ _ _ _ L1z L2z L3z L4z L5z HT2)
        as [ZS2 R642].
       
      replace (Z_to_bv 64 (SP + -32)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32)) by (rewrite ESP; reflexivity).
      pose proof CPRE as ((_ & _ & _ & _ & HSPB0 & (_ & _ & HLO1 & _) & _) & (_ & _ & _ & _ & HB47 & _)).
      assert (SPX : lo <= bv_unsigned (Z_to_bv 64 SP) - 64 /\ bv_unsigned (Z_to_bv 64 SP) < 2 ^ 63).
      { rewrite ESP. rewrite USP in HLO1, HSPB0. clear - HLO1 HSPB0 HB47 HD_LOOK64. lia. }
      destruct RC as [RC | RC]; subst r0.
      +  
        apply (GzLoadWalkKitP.pf_implM_ret _ _ (-1, g2) d1 st1 QP _); [reflexivity |].
        eapply evt_cut.
        { eapply (GzLookSegP.glk_after_avail p lo _ _ _ _ _ _ (-1) _ _ j r1 (Z_to_bv 64 SP)).
          - rewrite ESP. exact FR2.
          - rewrite ESP. exact ST2.
          - exact (proj1 SPX).
          - exact (proj2 SPX).
          - exact ZS2.
          - right. reflexivity.
          - exact MI2. }
        intros ms' Hms'. exact (EQRET (-1) _ ms' Hms').
      +  
        destruct (Z.eq_dec (gz_avail_in g2) 0) as [AI0 | AIN0].
        *  
          apply (GzLoadWalkKitP.pf_implM_ret _ _ (0, g2) d1 st1 QP _);
            [unfold look3_k; cbv beta iota; rewrite AI0; reflexivity |].
          eapply evt_cut.
          { eapply (GzLookSegP.glk_after_avail p lo _ _ _ _ _ _ 0 _ _ j r1 (Z_to_bv 64 SP)).
            - rewrite ESP. exact FR2.
            - rewrite ESP. exact ST2.
            - exact (proj1 SPX).
            - exact (proj2 SPX).
            - exact ZS2.
            - left. split; [reflexivity | exact AI0].
            - exact MI2. }
          intros ms' Hms'. exact (EQRET 0 _ ms' Hms').
        *  
          pose proof (glk_hd_of_cells m2 p g2 pa2 ma2 ia2 oa2 nx2 st02 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q12 q22 z12 z22
                        LQ1 LQ2 HCL2) as GH2.
          pose proof Hrh2 as (_ & _ & _ & _ & _ & HAI2 & _ & _ & HAG2 & _ & _ & _ & _ & _ & HSZM2 & _).
          assert (AG32 : - 2 ^ 31 <= gz_again g2 < 2 ^ 31) by (clear - HAG2; lia).
           
          match goal with |- ?G => assert (MAGIC : (4 <= gz_avail_in g2 \/ gz_again g2 = 0) -> G) end.
          { intros HMG.
            pose proof RW as (PK2 & IL2 & SS2 & SZ2 & EOU2 & EST2 & EIN2 & EHV2 & EHW2 & _).
            cbn [snd] in PK2, IL2, SS2, SZ2, EOU2, EST2, EIN2, EHV2, EHW2.
            pose proof Hrh2 as (HMODE2 & _ & HSZC2 & _ & _ & _ & HQ2 & _).
            assert (A0 : 0 < gz_avail_in g2) by (clear - AIN0 HAI2; lia).
            destruct HSZC2 as [(S0' & IN0 & _) | (S0' & bi & ii & bo & oo & EI & LI & EO & LO)];
              [clear - S0' SZ2 HSZ; lia |].
            destruct (HQ2 A0) as (q & ENI & Q0 & QS).
            set (ain := gz_avail_in g2) in *.
            assert (HV2 : gz_have g2 = 0) by (rewrite EHV2; exact HHV0).
            assert (BUF2 : gz_bufs g2 = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; clear - S0'; lia).
            pose proof HREST2 as (_ & _ & _ & HBUF2 & _).
            destruct (HBUF2 BUF2) as [HBI HBO].
            assert (ELI : gz_in_live g2 = (q, q + ain)).
            { unfold gz_in_live. rewrite ENI. rewrite (proj2 (Z.eqb_neq _ _) (ltac:(clear - A0; lia) : ain <> 0)).
              reflexivity. }
            rewrite EI, ELI in HBI. cbn [fst snd buf_ok] in HBI.
            destruct HBI as ((ki & Eki & Aki & Ski) & _ & _ & ji1 & ji2 & CI).
             
            assert (CSRC : rw_cells psegsS m2 (ia2 + q) [CB (Z.to_nat ain) (zbytes (GzReadM.gz_in_bytes g2))]).
            { destruct (GzLoadWalkKitP.pf_rw_cells_split2 psegsS m2 ia2 [CB (Z.to_nat q) ji1] _ CI) as [_ C1].
              cbn [cells_size csize Nat.add] in C1.
              destruct (GzLoadWalkKitP.pf_rw_cells_split2 psegsS m2 _
                          [CB (Z.to_nat (q + ain - q)) (zbytes (gz_slice ii q (q + ain)))] _ C1) as [C2 _].
              replace (ia2 + Z.of_nat (Z.to_nat q + 0)) with (ia2 + q) in C2 by (clear - Q0; lia).
              unfold GzReadM.gz_in_bytes. rewrite EI, ENI. unfold gz_slice in C2.
              replace (Z.to_nat (q + ain - q)) with (Z.to_nat ain) in C2 by (clear; f_equal; lia). exact C2. }
             
            assert (COPYP : forall y0 y1 y2 y3 : byte,
                      (4 <= ain -> ov_read_bytes psegsS m2 (wa (ia2 + q)) 1 = Some [y0]
                                   /\ ov_read_bytes psegsS m2 (wa (ia2 + q + 1)) 1 = Some [y1]
                                   /\ ov_read_bytes psegsS m2 (wa (ia2 + q + 2)) 1 = Some [y2]
                                   /\ ov_read_bytes psegsS m2 (wa (ia2 + q + 3)) 1 = Some [y3]
                                   /\ ~ (bv_unsigned y0 = 31 /\ bv_unsigned y1 = 139 /\ bv_unsigned y2 = 8
                                         /\ bv_unsigned y3 < 32)) ->
                      evt psegsS (QP ((0, copy_st g2), d1) st1)
                        (MS (mkR (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL) (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32))
                                 gp tp t0' t1' t2' (Z_to_bv 64 p) (Z_to_bv 64 (p + 136)) (GzReadP.wz 0) b1 b2 b3 b4 b5 b6 b7
                                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                            F' (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL) fc' None m2 (seg_rom psegsS))).
            { intros y0 y1 y2 y3 HBY.
               
              assert (NIq : (if ain =? 0 then ni2 else gz_ptr_val ia2 (gz_next_in g2)) = ia2 + q)
                by (rewrite (proj2 (Z.eqb_neq _ _) (ltac:(clear - A0; lia) : ain <> 0)), ENI; reflexivity).
              pose proof ZS2 as ZS2q. rewrite NIq in ZS2q.
               
              eapply evt_cut.
              { eapply GzLookSegGP.glkg_avail_magic with (A := p) (sp := Z_to_bv 64 SP).
                - exact GH2.
                - exact ZS2q.
                - clear - A0 HAI2 HSZM2. lia.
                - exact HMG.
                - exact AG32.
                - exact MI2. }
              intros msm (ram & u0 & u1 & u2 & ua0 & ua1 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & Emsm).
              subst msm.
               
              eapply evt_cut.
              { eapply GzLookSegGP.glkg_nogzip with (A := p) (lo := lo) (j := j) (ra := r1) (sp := Z_to_bv 64 SP)
                  (b0 := y0) (b1 := y1) (b2 := y2) (b3 := y3).
                - unfold RehostTac.GZ_STATE_SIZE.
                  pose proof CPRE as ((_ & _ & _ & _ & _ & _ & _ & _ & HATOP0 & _) & _). clear - HPB HATOP0. lia.
                - rewrite ESP. exact FR2.
                - rewrite ESP. exact ST2.
                - exact (proj1 SPX).
                - exact (proj2 SPX).
                - exact GH2.
                - exact ZS2q.
                - clear - A0 HAI2 HSZM2. lia.
                - exact HBY.
                - exact MI2. }
              intros msc HMC.
               
              assert (ELO : gz_out_live g2 = (0, 0)) by (unfold gz_out_live; rewrite HMODE2, HV2; reflexivity).
              rewrite EO, ELO in HBO. cbn [fst snd buf_ok] in HBO.
              destruct HBO as ((ko & Eko & Ako & Sko) & _ & _ & jo1 & jo2 & CO2).
              pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m2 ki HR2
                            ltac:(destruct Hih as (_ & HIN2 & _); destruct (HIN2 bi (owned_blks g2 bi (in_owned_in g2 bi ii EI)))
                                    as (k' & Ek' & Ik'); rewrite Eki in Ek'; injection Ek' as <-; exact Ik')) as (KI0 & _ & KI2).
              pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m2 ko HR2
                            ltac:(destruct Hih as (_ & HIN2 & _); destruct (HIN2 bo (owned_blks g2 bo (in_owned_out g2 bo oo EO)))
                                    as (k' & Ek' & Ik'); rewrite Eko in Ek'; injection Ek' as <-; exact Ik')) as (KO0 & _ & KO2).
              pose proof (@ATOP_hi rc) as AHI.
              assert (IKO : In ko (LB ++ LBL1)).
              { destruct Hih as (_ & HIN2 & _). destruct (HIN2 bo (owned_blks g2 bo (in_owned_out g2 bo oo EO)))
                  as (k' & Ek' & Ik'). rewrite Eko in Ek'. injection Ek' as <-. exact Ik'. }
              assert (ND2 : List.NoDup (gz_blks g2)) by exact (proj1 (NoDup_ListNoDup _) (proj1 Hih)).
              assert (NIB : bi <> bo).
              { assert (EBL : gz_blks g2 = gz_self g2 :: gz_path_blk g2 :: bi :: bo
                                :: ((match gz_msg g2 with GzMsg b _ => [b] | GzNoMsg => [] end) ++ gz_strm_blks (gz_strm g2)))
                  by (unfold gz_blks; rewrite EI, EO; reflexivity).
                rewrite EBL in ND2. exact (nodup_ne _ _ _ ND2 2 3 ltac:(lia) eq_refl eq_refl). }
              assert (SELF2 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL1) a).
              { intros a Ha. destruct Hself2 as (ks & Eks & Aks & Sks). destruct Hih as (_ & HIN2 & _).
                destruct (HIN2 (gz_self g2) ltac:(unfold gz_blks; left; reflexivity)) as (ks' & Eks' & Iks).
                rewrite Eks in Eks'. injection Eks' as <-. exists ks. split; [exact Iks | clear - Ha Aks Sks; lia]. }
              assert (OUTAP : blk_addr ko + blk_size ko <= p \/ p + 248 <= blk_addr ko)
                by exact (HAP2 bo ko (in_owned_out g2 bo oo EO) Eko).
              assert (INAP : blk_addr ki + blk_size ki <= p \/ p + 248 <= blk_addr ki)
                by exact (HAP2 bi ki (in_owned_in g2 bi ii EI) Eki).
              assert (IODJ : blk_addr ki + blk_size ki <= blk_addr ko \/ blk_addr ko + blk_size ko <= blk_addr ki)
                by exact (blks_disj st1 (LB ++ LBL1) m2 L1 g2 bi bo ki ko HR2 Hih (owned_blks g2 bi (in_owned_in g2 bi ii EI))
                            (owned_blks g2 bo (in_owned_out g2 bo oo EO)) NIB Eki Eko).
              assert (Etp : tp = Z_to_bv 64 RATPS) by (destruct CPRE as (_ & E & _); exact E).
               
              assert (CDST : rw_cells psegsS m2 oa2 [CB (Z.to_nat ain) (firstn (Z.to_nat ain) jo2)]).
              { destruct (GzLoadWalkKitP.pf_rw_cells_split2 psegsS m2 oa2 [CB (Z.to_nat 0) jo1; CB (Z.to_nat (0 - 0)) (zbytes (gz_slice oo 0 0))]
                            _ CO2) as [_ CT].
                cbn [cells_size csize Nat.add Z.to_nat Z.sub] in CT. rewrite Nat.sub_0_r in CT.
                replace (oa2 + Z.of_nat 0) with oa2 in CT by lia.
                pose proof CT as [[CW _] _]. cbn [cells_wf cell_wf] in CW. destruct CW as (LJ & _).
                assert (CT2 : rw_cells psegsS m2 oa2
                                [CB (Z.to_nat ain) (firstn (Z.to_nat ain) jo2);
                                 CB (length oo - Z.to_nat ain) (skipn (Z.to_nat ain) jo2)]).
                { apply (GzLoadWalkKitP.pf_rw_cells_rebytes psegsS m2 _ _ _ CT).
                  - cbn [cells_wf cell_wf]. rewrite length_firstn, length_skipn, LJ.
                    split; [clear - LO HAI2 A0; lia | split; [reflexivity | exact I]].
                  - cbn [cells_bytes cbytes]. rewrite !app_nil_r, firstn_skipn. reflexivity. }
                exact (proj1 (GzLoadWalkKitP.pf_rw_cells_split2 psegsS m2 oa2 [CB (Z.to_nat ain) (firstn (Z.to_nat ain) jo2)] _ CT2)). }
               
              destruct HMC as (w0 & w1 & w2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & m2' & Emsc
                               & (Ea0 & Ea1 & Ea2) & FRM2 & STK2' & (GHm2 & ZSm2) & MU2 & WM2 & MI2').
              subst msc e0 e1 e2.
              assert (MU2o : forall x, ~ (p + 8 <= x < p + 16) -> 0 <= x < 2 ^ 64 -> m2' (wa x) = m2 (wa x)).
              { intros x Hxw Hb. apply MU2. rewrite wa_unsigned by lia. cbn [Frame.outside]. split; [exact Hxw | exact I]. }
               
              assert (CP2' : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                               (Z_to_bv 64 (SP + -32)) tp LB LBL0 (fun a => gzfp L0 p g0 a \/ GzReadP.no_buf a) lo m0 st1 d1
                               m2' LBL1 fc' B).
              { eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                          rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
                          GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                          _ _ m0 st0 d0 LB LBL0 (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL) (Z_to_bv 64 (SP + -32))
                          (Z_to_bv 64 (SP + -32)) tp fc0 fc' lo B m0 m2 m2' _ _ st1 d1 LBL1 CPRE);
                  [ rewrite USP; lia | intros; reflexivity | exact (wmono_refl psegsS m0) | exact Hcp | | exact WM2
                  | exact MI2' | | intros a Ha; left; exact Ha ].
                - intros x _ Hn. apply MU2. cbn [Frame.outside]. split; [| exact I]. intros Hxw. apply Hn.
                  split; [left; left; lia | apply SELF2; lia].
                - rewrite USP. pose proof (@ATOP_lo rc) as AL. clear - HSPA HSP64 AL.
                  split; [lia | split; [lia | intros a Ha; lia]]. }
               
              assert (HSELF0 : blk_is L0 (gz_self g0) p 248).
              { pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
                destruct Hrep0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS0 & _). exact HS0. }
              assert (AN1 : DState.d_alloc_n d1 = DState.d_alloc_n d0 + Z.of_nat (GzRunS.gz_ntick es)).
              { rewrite Ean. unfold GzRunFacts.gz_tick_end. apply ZLiftFacts.ticks_eq; [lia |].
                unfold GzReadRunPf.n_rc in Ent. cbn [fst Z.eqb] in Ent. clear - Ent BUD0 HT0. lia. }
              unfold GzReadRunPf.n_rc in Ent. cbn [fst Z.eqb] in Ent.
              assert (CPM : GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                              MEMCPY_STACK_S 0 m2' st1 d1 LB LBL1 (Z_to_bv 64 GzLookSegGP.PC_GLK_MCPY) (Z_to_bv 64 (SP + -32))
                              tp fc' lo B).
              { apply (GzDpostSeqP.gz_call_pre_next psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                         RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                         (GZLOOK_D - 32) T0 MEMCPY_STACK_S 0 m0 st0 d0 LB LBL0
                         (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL) (Z_to_bv 64 GzLookSegGP.PC_GLK_MCPY) (Z_to_bv 64 (SP + -32))
                         tp fc0 lo B (fun a => gzfp L0 p g0 a \/ GzReadP.no_buf a) st1 d1 m2' LBL1 fc' CPRE CP2').
                - intros a [Ha | []]. exact (fp_in_blks L0 p g0 (LB ++ LBL0) a Hheap HSELF0 Ha).
                - intros i Hi [Hxi | []].
                  apply (GZ_RHEAP_TLS st0 (LB ++ LBL0) m0 (bv_unsigned tp - 48 + i) HR
                           (fp_in_blks L0 p g0 (LB ++ LBL0) _ Hheap HSELF0 Hxi)).
                  rewrite <- Etp. clear - Hi. lia.
                - clear - HD_MEMCPY. lia.
                - vm_compute. reflexivity.
                - exact Esc.
                - exact Ecf.
                - clear - AN1. lia.
                - clear - AN1 Ent BUD0 HT0. lia. }
               
              replace (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32)) with (Z_to_bv 64 (SP + -32))
                by (rewrite ESP; reflexivity).
              assert (U0 : bv_unsigned (Z_to_bv 64 oa2) = oa2) by (apply ulit; clear - Ako KO0 KO2 AHI Sko; lia).
              assert (U1 : bv_unsigned (Z_to_bv 64 (ia2 + q)) = ia2 + q)
                by (apply ulit; clear - Aki KI0 KI2 AHI Ski LI QS Q0 A0; lia).
              assert (U2 : bv_unsigned (Z_to_bv 64 ain) = ain) by (apply ulit; clear - HAI2 HSZM2 A0; lia).
              pose proof (HMEMCPY (Z_to_bv 64 GzLookSegGP.PC_GLK_MCPY) (Z_to_bv 64 (SP + -32)) gp tp w0 w1 w2 (Z_to_bv 64 p)
                            (Z_to_bv 64 (p + 136)) (Z_to_bv 64 oa2) (Z_to_bv 64 (ia2 + q)) (Z_to_bv 64 ain) e3 e4 e5 e6 e7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6 F' fc' m2' st1 d1 LB LBL1
                            (zbytes (GzReadM.gz_in_bytes g2)) (firstn (Z.to_nat ain) jo2) lo B) as HM.
              rewrite U0, U1, U2 in HM.
              refine (evt_cut psegsS _ _ _ (HM _ _ _ _ _ _ CPM) _).
              +  
                assert (C : rw_cells psegsS m2' (ia2 + q) [CB (Z.to_nat ain) (zbytes (GzReadM.gz_in_bytes g2))]).
                { refine (cells_keep (fun a => blk_addr ki <= a < blk_addr ki + blk_size ki) m2 m2' _ _ _ _ CSRC).
                  - intros a Ha Hr. split; [apply MU2o; clear - Hr INAP Ha; lia | apply WM2].
                  - intros a Ha. cbn [cells_size csize] in Ha. clear - Ha Aki Ski LI QS Q0 A0. lia. }
                destruct C as [[_ BA'] _]. cbn [cells_bytes cbytes] in BA'. rewrite app_nil_r in BA'. exact BA'.
              + unfold zbytes. rewrite length_map. unfold GzReadM.gz_in_bytes. rewrite EI, ENI.
                rewrite length_firstn, length_skipn. clear - LI QS Q0 A0. lia.
              + refine (cells_keep (fun a => blk_addr ko <= a < blk_addr ko + blk_size ko) m2 m2' _ _ _ _ CDST).
                * intros a Ha Hr. split; [apply MU2o; clear - Hr OUTAP Ha; lia | apply WM2].
                * intros a Ha. cbn [cells_size csize] in Ha. clear - Ha Ako Sko LO HAI2 A0. lia.
              + clear - IODJ Aki Ski Ako Sko LI LO QS Q0 HAI2 A0. lia.
              + intros x Hxw. split.
                * apply GZ_RCLIENT_BLK. exists ko. split; [exact IKO | clear - Hxw Ako Sko LO HAI2 A0; lia].
                * rewrite Etp. apply (GZ_HEAP_APART_XSYS st1 (LB ++ LBL1) m2 x HR2). exists ko.
                  split; [exact IKO | clear - Hxw Ako Sko LO HAI2 A0; lia].
              +  
                intros x Hxw. exists ko. split; [exact IKO | clear - Hxw Ako Sko LO HAI2 A0; lia].
              +  
                intros ms3 (t0'' & t1'' & t2'' & c1 & c2 & c3 & c4 & c5 & c6 & c7 & t3'' & t4'' & t5'' & t6'' & m3 & Ems3
                            & Hcp3 & Hbs3 & WM3).
                subst ms3.
                rewrite (ret_pc_even GzLookSegGP.PC_GLK_MCPY); [| unfold GzLookSegGP.PC_GLK_MCPY; lia | reflexivity].
                pose proof Hcp3 as ((MI3 & ST3 & _ & HR3 & _ & RP3 & _) & _).
                rewrite USP in ST3, RP3.
                 
                assert (NXS : forall a, GzCallP.gz_in_blks (LB ++ LBL1) a ->
                                ~ ((oa2 <= a < oa2 + ain) \/ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp tp a) ->
                                0 <= a < 2 ^ 64 -> m3 (wa a) = m2' (wa a) /\
                                  (wview psegsS m2' (wa a) <> None -> wview psegsS m3 (wa a) <> None)).
                { intros a Hb Hn Ha.
                  exact (GZ_RPRES_CLIENT (LB ++ LBL1) (SP + -32) _ m2' m3 a RP3 Ha (GZ_RCLIENT_BLK _ _ _ Hb) Hn). }
                assert (MGS3 : DrvAgree.magree psegsS (fun a => p <= a < p + 248) m2' m3).
                { intros a Ha Hp.
                  destruct (NXS a (SELF2 a Hp)) as [E3 W3]; [| exact Ha |].
                  - intros [Ho | Hxs].
                    + clear - Ho Hp OUTAP Ako Sko LO HAI2 A0. lia.
                    + revert Hxs. rewrite Etp. exact (GZ_HEAP_APART_XSYS st1 (LB ++ LBL1) m2 a HR2 (SELF2 a Hp)).
                  - exact (conj E3 W3). }
                assert (MGS23 : DrvAgree.magree psegsS (fun a => p <= a < p + 248 /\ ~ (p + 8 <= a < p + 16)) m2 m3).
                { intros a Ha (Hp & Hn).
                  destruct (MGS3 a Ha Hp) as [E3 W3].
                  split; [rewrite E3; apply MU2o; [exact Hn | exact Ha] | intros Hw; apply W3; apply WM2; exact Hw]. }
                assert (MGO23 : DrvAgree.magree psegsS
                                  (fun a => gz_blks_fp L1 (gz_owned g2) a /\ ~ (oa2 <= a < oa2 + ain)) m2 m3).
                { intros a Ha ((b & k & Ib & Ek & Hr) & Hn).
                  assert (Ik : In k (LB ++ LBL1)).
                  { destruct Hih as (_ & HIN2 & _). destruct (HIN2 b (owned_blks g2 b Ib)) as (k' & Ek' & Ik').
                    rewrite Ek in Ek'. injection Ek' as <-. exact Ik'. }
                  assert (Hb : GzCallP.gz_in_blks (LB ++ LBL1) a) by (exists k; split; [exact Ik | exact Hr]).
                  pose proof (HAP2 b k Ib Ek) as HAPk.
                  destruct (NXS a Hb) as [E2 W2]; [| exact Ha |].
                  - intros [Ho | Hxs]; [exact (Hn Ho) |].
                    revert Hxs. rewrite Etp. exact (GZ_HEAP_APART_XSYS st1 (LB ++ LBL1) m2 a HR2 Hb).
                  - split; [rewrite E2; apply MU2o; [clear - Hr HAPk; lia | exact Ha] | intros Hw; apply W2; apply WM2; exact Hw]. }
                 
                assert (GH3 : rw_cells psegsS m3 p (GzLookSegP.glk_hd (gz_have g2) oa2 (gz_pos g2) (gz_mode g2) (gz_fd g2) pa2
                                (gz_size g2) (gz_want g2) ia2 oa2 (gz_direct g2) (pick (gz_rd g2) (gz_junk g2) jk2)
                                (pick (gz_rd g2) (gz_how g2) hw2) (gz_again g2) (pick (gz_rd g2) (gz_start g2) st02)
                                (pick (gz_rd g2) (gz_eof g2) ef2) (gz_past g2) (gz_level g2) (gz_strategy g2)
                                (pick (negb (gz_rd g2)) (gz_reset g2) rs2) (gz_skip g2) (gz_err g2) ma2 q12 q22
                                (le4 (Z_to_bv 64 (pick (negb (gz_rd g2)) (gz_finish g2) fn2))))).
                { refine (cells_keep _ m2' m3 _ _ MGS3 _ GHm2). intros a Ha.
                  unfold GzLookSegP.glk_hd in Ha. cbn [cells_size csize Nat.add] in Ha. clear - Ha. lia. }
                pose proof ZSm2 as ZS3.
                apply (cells_keep _ m2' m3 _ _ MGS3) in ZS3;
                  [| intros a Ha; unfold RehostTac.zs_head in Ha; cbn [cells_size csize Nat.add] in Ha; clear - Ha; lia].
                destruct FRM2 as (j' & FR2').
                rewrite ESP in FR2'.
                pose proof CP2' as ((_ & _ & _ & HR2' & _) & _).
                assert (FR3 : rw_cells psegsS m3 (SP + -32) [CB 8 j'; C8 r9; C8 r8; C8 r1]).
                { refine (frame_kept LB LBL1 SP _ m2' m3 [CB 8 j'; C8 r9; C8 r8; C8 r1] st1 HR2' HSPA ltac:(lia) RP3 _
                            eq_refl FR2').
                  intros a Ha [Ho | Hxs]; [clear - Ho Ha Ako KO2 HSPA HAI2 LO Sko; lia | exact (HFX a Ha Hxs)]. }
                 
                replace (Z_to_bv 64 (SP + -32)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32))
                  by (rewrite ESP; reflexivity).
                assert (SPXr : lo <= SP - 64 /\ SP < 2 ^ 63) by (rewrite ESP in SPX; exact SPX).
                eapply evt_cut.
                { eapply GzLookSegGP.glkg_copy_ret with (A := p) (lo := lo) (j := j') (ra := r1) (sp := Z_to_bv 64 SP).
                  all: try (rewrite ESP).
                  all: first [ exact FR3 | exact ST3 | exact (proj1 SPXr) | exact (proj2 SPXr) | exact GH3 | exact ZS3
                             | exact MI3 | (clear - HAI2 HSZM2 A0; lia)
                             | (unfold RehostTac.GZ_STATE_SIZE;
                                pose proof CPRE as ((_ & _ & _ & _ & _ & _ & _ & _ & HATOP0 & _) & _);
                                clear - HPB HATOP0; lia) ]. }
                intros ms4 (x0 & x1 & x2 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & x3 & x4 & x5 & x6 & m4 & Ems4 & MU4 & WM4 & MI4
                            & STK4 & (GH4 & ZS4)).
                subst ms4. apply evt_done.
                assert (MU4o : forall x, ~ (p + 72 <= x < p + 76) -> ~ (p <= x < p + 4) -> ~ (p + 144 <= x < p + 148) ->
                                 0 <= x < 2 ^ 64 -> m4 (wa x) = m3 (wa x)).
                { intros x H1 H2 H3 Hb. apply MU4. rewrite wa_unsigned by lia. cbn [Frame.outside].
                  exact (conj H2 (conj H1 (conj H3 I))). }
                 
                assert (FR4 : rw_cells psegsS m4 (SP + -32) [CB 8 j'; C8 r9; C8 r8; C8 r1]).
                { refine (cells_keep (fun a => SP + -32 <= a < SP) m3 m4 _ _ _ _ FR3).
                  - intros a Ha Hr. split; [apply MU4o; try (clear - Hr HSPA HPB; lia); exact Ha | apply WM4].
                  - intros a Ha. cbn [cells_size csize Nat.add] in Ha. clear - Ha. lia. }
                assert (SK4 : stk psegsS m4 (SP + -32) SP).
                { pose proof (Frame.stk_of_rw_cells psegsS m4 _ _ FR4) as SK. cbn [cells_size csize Nat.add] in SK.
                  replace (SP + -32 + Z.of_nat 32) with SP in SK by lia. exact SK. }
                 
                assert (NDs0 : List.NoDup (gz_blks g0)) by exact NDown.
                assert (EOU0 : gz_out g0 = Some (bo, oo)) by (rewrite <- EOU2; exact EO).
                assert (IBO0 : In bo (gz_blks g0)) by exact (owned_blks g0 bo (in_owned_out g0 bo oo EOU0)).
                assert (NSB0 : bo <> gz_self g0).
                { intros E. pose proof NDs0 as ND0'. unfold gz_blks in ND0'. cbn [app] in ND0'.
                  apply NoDup_cons_iff in ND0' as [NI _]. apply NI. rewrite <- E.
                  exact (in_owned_out g0 bo oo EOU0). }
                assert (EL0 : L0 bo = Some ko).
                { transitivity (L1 bo); [symmetry; exact (Hmk bo IBO0 (owned_blks g2 bo (in_owned_out g2 bo oo EO))) | exact Eko]. }
                assert (CP3 : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                                (Z_to_bv 64 (SP + -32)) tp LB LBL0 (fun a => gzfp L0 p g0 a \/ GzReadP.no_buf a) lo m0 st1 d1
                                m3 LBL1 fc' B).
                { destruct CP2' as (DP2 & XP2). destruct Hcp3 as (DP3 & XP3).
                  pose proof DP2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & KP2).
                  pose proof (GzDpostSeqP.gz_dpost_trans psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                rauxv_okS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST (Z_to_bv 64 (SP + -32)) tp LB LBL0 LBL1
                                LBL1 _ _ lo B m0 m2' m3 st1 st1 d1 d1 DP2 DP3 KP2) as DP.
                  refine (cpost_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ (conj DP XP3) _).
                  intros a [Ha | Ha]; [exact Ha |]. left. right. exists bo, ko.
                  split; [exact IBO0 |]. split; [exact NSB0 |]. split; [exact EL0 |].
                  clear - Ha Ako Sko LO HAI2 A0. lia. }
                 
                pose proof (cells_field m4 p _ 0 GH4) as C0'. pose proof (cells_field m4 p _ 2 GH4) as C8_4.
                pose proof (cells_field m4 p _ 13 GH4) as C72'. pose proof (cells_field m4 (p + 136) _ 1 ZS4) as C144'.
                unfold GzLookSegP.glk_hd in C0', C8_4, C72'. unfold RehostTac.zs_head in C144'.
                cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in C0', C8_4, C72', C144'.
                rewrite Z.add_0_r in C0'. replace (p + 136 + 8) with (p + 144) in C144' by (clear; lia).
                change (Z_to_bv 64 GzStateS.COPY) with (Z_to_bv 64 1) in C72'.
                assert (CO4 : rw_cells psegsS m4 oa2 [CB (Z.to_nat ain) (zbytes (GzReadM.gz_in_bytes g2))]).
                { refine (cells_keep (fun a => blk_addr ko <= a < blk_addr ko + blk_size ko) m3 m4 _ _ _ _ Hbs3).
                  - intros a Ha Hr. split; [apply MU4o; try (clear - Hr OUTAP; lia); exact Ha | apply WM4].
                  - intros a Ha. cbn [cells_size csize] in Ha. clear - Ha Ako Sko LO HAI2 A0. lia. }
                assert (MG24 : DrvAgree.magree psegsS
                                 (fun a => (p <= a < p + 248 /\ ~ (p <= a < p + 4) /\ ~ (p + 8 <= a < p + 16)
                                            /\ ~ (p + 72 <= a < p + 76) /\ ~ (p + 144 <= a < p + 148))
                                           \/ (gz_blks_fp L1 (gz_owned g2) a /\ ~ (oa2 <= a < oa2 + gz_avail_in g2))) m2 m4).
                { intros a Ha [(Hp & H0 & H8 & H72 & H144) | (Ho & Hn)].
                  - destruct (MGS23 a Ha (conj Hp H8)) as [E W].
                    split; [rewrite (MU4o a H72 H0 H144 Ha), E; reflexivity | intros Hw; apply WM4; apply W; exact Hw].
                  - destruct (MGO23 a Ha (conj Ho Hn)) as [E W]. destruct Ho as (b & k & Ib & Ek & Hr).
                    pose proof (HAP2 b k Ib Ek) as HAPk.
                    split; [rewrite (MU4o a ltac:(clear - Hr HAPk; lia) ltac:(clear - Hr HAPk; lia)
                                        ltac:(clear - Hr HAPk; lia) Ha), E; reflexivity
                           | intros Hw; apply WM4; apply W; exact Hw]. }
                assert (PB : gz_pos g2 + gz_skip g2 + gz_avail_in g2 <= GZ_OFF_MAX).
                { rewrite POS2, SKP2. unfold GzBoundS.gz_sum, GzBoundS.GZ_BND, GzBoundS.GZ_STEP in HSUM0.
                  unfold GZ_OFF_MAX. clear - HSUM0 HHV0 HAI2 HSZM2. lia. }
                pose proof (copy_rep m2 m4 L1 p g2 pa2 ma2 ia2 oa2 nx2 st02 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q12 q22 z12 z22
                              bi bo ii oo q st1 (LB ++ LBL1) Hself2 HCL2 LQ1 LQ2 LZ1 LZ2 HRG2 HREST2 HAP2 Hrh2 Hwb2 HV2 EI EO ENI
                              A0 PB HR2 Hih MG24 (Frame.wmono_trans psegsS _ _ _ (Frame.wmono_trans psegsS _ _ _ WM2 WM3) WM4)
                              C0' C8_4 C72' C144' CO4) as REP4.
                pose proof (copy_blks g2 bo oo EO) as EBC.
                apply (HQ 0 (copy_st g2) d1 st1 m4 LBL1 F' fc').
                - refine (cpost_fold (GZLOOK_D - 32) T0 SP lo B m0 m3 m4 st0 st1 d0 d1 LB LBL0 LBL1 _ tp fc0 fc' _
                            ltac:(clear - HD_LOOK64; lia) HSPA HSP64 CPRE CP3 _ WM4 MI4).
                  intros x Hn. apply MU4. cbn [Frame.outside].
                  split; [| split; [| split; [| exact I]]]; intros Hw; apply Hn;
                    (split; [left; left; clear - Hw; lia | apply SELF2; clear - Hw; lia]).
                - exact MI4.
                - exact SK4.
                - exact Hlk.
                - exact OKP.
                - split; [split; [exact REP4 | exact (rhinv_copy g2 bo oo Hrh2 EO A0)] |].
                  cbn [snd]. rewrite (copy_st_eq g2 bo oo EO).
                  split; [exact Hwq2 |]. split; [exact Hui2 |]. intros _. reflexivity.
                - intros b0 I0 I3. rewrite EBC in I3. exact (Hmk b0 I0 I3).
                - rewrite (copy_st_eq g2 bo oo EO). exact Hmok2.
                - rewrite (copy_st_eq g2 bo oo EO). exact Hwb2.
                - unfold gz_in_heap in *. rewrite EBC. exact Hih.
                - rewrite (copy_st_eq g2 bo oo EO). exact F2S. }
            destruct (Z_lt_le_dec ain 4) as [A4 | A4].
            -  
              assert (AG0' : gz_again g2 = 0) by (destruct HMG as [H4 | H]; [clear - H4 A4; lia | exact H]).
              apply (GzLoadWalkKitP.pf_implM_ret _ _ (0, copy_st g2) d1 st1 QP _).
              { unfold look3_k. cbv beta iota. fold ain.
                rewrite (proj2 (Z.eqb_neq _ _) (ltac:(clear - A0; lia) : ain <> 0)), AG0',
                        (proj2 (Z.ltb_ge _ _) (ltac:(clear - A4; lia) : ain <= 3)).
                reflexivity. }
              apply (COPYP (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 0)). intros H4. clear - H4 A4. lia.
            -  
              assert (LBS : length (GzReadM.gz_in_bytes g2) = Z.to_nat ain).
              { unfold GzReadM.gz_in_bytes. rewrite EI, ENI. rewrite length_firstn, length_skipn.
                clear - LI QS Q0 A0. lia. }
              destruct (cells_4bytes m2 (ia2 + q) _ _ CSRC LBS ltac:(clear - A4; lia))
                as (c0 & c1 & c2 & c3 & rest & EL & C4B).
              assert (BYT : forall x, In x (GzReadM.gz_in_bytes g2) -> 0 <= x < 256).
              { intros x Hxi. destruct Hwb2 as (_ & Wi). rewrite EI in Wi.
                apply (proj1 (Forall_forall _ _) Wi). unfold GzReadM.gz_in_bytes in Hxi. rewrite EI, ENI in Hxi.
                rewrite <- (firstn_skipn (Z.to_nat q) ii). apply in_or_app. right.
                rewrite <- (firstn_skipn (Z.to_nat ain) (skipn (Z.to_nat q) ii)). apply in_or_app. left. exact Hxi. }
              rewrite EL in BYT.
              pose proof (BYT c0 ltac:(left; reflexivity)) as B0.
              pose proof (BYT c1 ltac:(right; left; reflexivity)) as B1.
              pose proof (BYT c2 ltac:(right; right; left; reflexivity)) as B2.
              pose proof (BYT c3 ltac:(right; right; right; left; reflexivity)) as B3.
               
              pose proof CSRC as [[_ BA] _]. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r, EL in BA.
              assert (LBA : (4 <= length (zbytes (c0 :: c1 :: c2 :: c3 :: rest)))%nat)
                by (unfold zbytes; cbn [map length]; clear; lia).
              pose proof (bytes_at_ov_read psegsS m2 (ia2 + q) _ 0 1 BA ltac:(clear - LBA; lia)) as R0.
              pose proof (bytes_at_ov_read psegsS m2 (ia2 + q) _ 1 1 BA ltac:(clear - LBA; lia)) as R1.
              pose proof (bytes_at_ov_read psegsS m2 (ia2 + q) _ 2 1 BA ltac:(clear - LBA; lia)) as R2.
              pose proof (bytes_at_ov_read psegsS m2 (ia2 + q) _ 3 1 BA ltac:(clear - LBA; lia)) as R3.
              cbn [Z.of_nat zbytes map firstn skipn] in R0, R1, R2, R3. rewrite Z.add_0_r in R0.
              assert (U8 : forall c, 0 <= c < 256 -> bv_unsigned (Z_to_bv 8 c) = c).
              { intros c Hc. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
                apply Z.mod_small. exact Hc. }
              destruct (GzReadM.gz_magic4 (c0 :: c1 :: c2 :: c3 :: rest)) eqn:MG4.
              +  
                apply (zliftS_run_eqP _ (fun hk => ZIface.sbind (GzReadM.gz_inf_reset hk g2)
                         (fun g3 => ZIface.sret (0, gz_set_direct 0 (gz_set_junk 0 (gz_set_how GZIP g3)))))).
                { unfold look3_k. cbv beta iota. fold ain.
                  rewrite (proj2 (Z.eqb_neq _ _) (ltac:(clear - A0; lia) : ain <> 0)),
                          (proj2 (Z.ltb_ge _ _) (ltac:(clear - A4; lia) : 4 <= ain)), andb_false_r, orb_false_r,
                          (proj2 (Z.ltb_lt _ _) (ltac:(clear - A4; lia) : 3 < ain)).
                  rewrite EL, MG4. reflexivity. }
                cbn [GzReadM.gz_magic4] in MG4.
                apply andb_true_iff in MG4 as [MG4 M3]. apply andb_true_iff in MG4 as [MG4 M2].
                apply andb_true_iff in MG4 as [M0 M1].
                apply Z.eqb_eq in M0. apply Z.eqb_eq in M1. apply Z.eqb_eq in M2. apply Z.ltb_lt in M3.
                match goal with |- implM _ ?C _ ?Q _ =>
                  apply (implM_evt psegsS C st1 Q (fun ms1 => implM psegsS C st1 Q ms1)); [| intros ms1 Hm; exact Hm]
                end.
                assert (NIq : (if ain =? 0 then ni2 else gz_ptr_val ia2 (gz_next_in g2)) = ia2 + q)
                  by (rewrite (proj2 (Z.eqb_neq _ _) (ltac:(clear - A0; lia) : ain <> 0)), ENI; reflexivity).
                pose proof ZS2 as ZS2q. rewrite NIq in ZS2q.
                 
                eapply evt_cut.
                { eapply GzLookSegGP.glkg_avail_magic with (A := p) (sp := Z_to_bv 64 SP).
                  - exact GH2.
                  - exact ZS2q.
                  - clear - A0 HAI2 HSZM2. lia.
                  - left. exact A4.
                  - exact AG32.
                  - exact MI2. }
                intros msm (ram & u0 & u1 & u2 & ua0 & ua1 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & Emsm).
                subst msm.
                eapply evt_cut.
                { eapply GzLookSegGP.glkg_gzip with (A := p) (sp := Z_to_bv 64 SP)
                    (b0 := Z_to_bv 8 c0) (b1 := Z_to_bv 8 c1) (b2 := Z_to_bv 8 c2) (b3 := Z_to_bv 8 c3).
                  - exact ZS2q.
                  - clear - A4 HAI2 HSZM2. lia.
                  - exact R0.
                  - exact R1.
                  - exact R2.
                  - exact R3.
                  - rewrite (U8 c0 B0). exact M0.
                  - rewrite (U8 c1 B1). exact M1.
                  - rewrite (U8 c2 B2). exact M2.
                  - rewrite (U8 c3 B3). exact M3.
                  - exact MI2. }
                intros msr (vt0 & vt1 & vt2 & va1 & va2 & va3 & va4 & va5 & va6 & va7 & vt3 & vt4 & vt5 & vt6 & Emsr).
                subst msr. apply evt_done.
                rewrite ESP.
                assert (AN1 : DState.d_alloc_n d1 = DState.d_alloc_n d0 + Z.of_nat (GzRunS.gz_ntick es)).
                { rewrite Ean. unfold GzRunFacts.gz_tick_end. apply ZLiftFacts.ticks_eq; [lia |].
                  unfold GzReadRunPf.n_rc in Ent. cbn [fst Z.eqb] in Ent. clear - Ent BUD0 HT0. lia. }
                unfold GzReadRunPf.n_rc in Ent. cbn [fst Z.eqb] in Ent.
                change (Z_to_bv 64 GzLookSegP.GLK_IRESET) with (Z_to_bv 64 AddrPS.f_inflateReset).
                eapply (reset_end p SP lo B T0 GzLookSegGP.PC_GLK_MRESET 0 r1 r8 r9 gp tp
                          (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL) j LB g0 g2 m0 m2 st0 st1 d0 d1 LBL0 LBL1 F' fc0 fc');
                  [ exact HP0 | exact HPB | exact HSPA | exact HSP64
                  | unfold GzLookSegGP.PC_GLK_MRESET; clear; lia | reflexivity | clear; lia
                  | exact CPRE | exact Hrep | exact Hheap | exact Hcp | exact Hlk | exact OKP | exact Hmk | exact Hih
                  | exact EST2 | exact Esc | exact Ecf | clear - AN1; lia | clear - AN1 Ent BUD0 HT0; lia | exact SW1
                  | exact Hrep2 | exact Hrh2 | exact Hwq2 | exact Hui2 | exact Hmok2 | exact Hwb2 | exact F2S
                  | clear - S0'; lia | exact HFX | exact FR2 | | exact HQ ].
                 
                intros m3 F3 fc3 x0 x1 x2 y0 y1 y2 y3 y4 y5 y6 y7 x3 x4 x5 x6 MGH FR3 ST3 MI3.
                assert (GH3 : rw_cells psegsS m3 p ltac:(match type of GH2 with rw_cells _ _ _ ?cs => exact cs end)).
                { refine (cells_keep _ m2 m3 _ _ MGH _ GH2). intros a Ha.
                  unfold GzLookSegP.glk_hd in Ha. cbn [cells_size csize Nat.add] in Ha. clear - Ha. lia. }
                replace (Z_to_bv 64 (SP + -32)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32))
                  by (rewrite ESP; reflexivity).
                eapply evt_cut.
                { eapply GzLookSegGP.glkg_gzip_ret with (A := p) (lo := lo) (j := j) (ra := r1) (sp := Z_to_bv 64 SP).
                  - unfold RehostTac.GZ_STATE_SIZE.
                    pose proof CPRE as ((_ & _ & _ & _ & _ & _ & _ & _ & HATOP0 & _) & _). clear - HPB HATOP0. lia.
                  - rewrite ESP. exact FR3.
                  - rewrite ESP. exact ST3.
                  - exact (proj1 SPX).
                  - exact (proj2 SPX).
                  - exact GH3.
                  - exact MI3. }
                intros ms' (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & m4 & Ems & MU4 & WM4 & MI4
                            & ST4 & GH4).
                apply evt_done.
                exists w0, w1, w2, e1, e2, e3, e4, e5, e6, e7, w3, w4, w5, w6, m4.
                split; [exact Ems |]. split; [exact MU4 |]. split; [exact WM4 |]. split; [exact MI4 |].
                split; [exact ST4 |].
                pose proof (cells_piece m4 p _ 11 3 GH4) as C3. cbn [firstn skipn GzLookSegP.glk_hd] in C3.
                match type of C3 with rw_cells _ _ ?a _ => replace a with (p + 64) in C3 by (cbn; clear; lia) end.
                exact C3.
              +  
                apply (GzLoadWalkKitP.pf_implM_ret _ _ (0, copy_st g2) d1 st1 QP _).
                { unfold look3_k. cbv beta iota. fold ain.
                  rewrite (proj2 (Z.eqb_neq _ _) (ltac:(clear - A0; lia) : ain <> 0)),
                          (proj2 (Z.ltb_ge _ _) (ltac:(clear - A4; lia) : 4 <= ain)), andb_false_r, orb_false_r,
                          (proj2 (Z.ltb_lt _ _) (ltac:(clear - A4; lia) : 3 < ain)).
                  rewrite EL, MG4. reflexivity. }
                apply (COPYP (Z_to_bv 8 c0) (Z_to_bv 8 c1) (Z_to_bv 8 c2) (Z_to_bv 8 c3)). intros _.
                split; [exact R0 |]. split; [exact R1 |]. split; [exact R2 |]. split; [exact R3 |].
                rewrite (U8 c0 B0), (U8 c1 B1), (U8 c2 B2), (U8 c3 B3).
                intros (E0 & E1 & E2 & E3). cbn [GzReadM.gz_magic4] in MG4.
                rewrite (proj2 (Z.eqb_eq _ _) E0), (proj2 (Z.eqb_eq _ _) E1), (proj2 (Z.eqb_eq _ _) E2),
                        (proj2 (Z.ltb_lt _ _) E3) in MG4.
                discriminate MG4. }
          destruct (Z.eq_dec (gz_again g2) 0) as [AG0 | AGN0];
            [| destruct (Z_lt_le_dec (gz_avail_in g2) 4) as [AI4 | AI4]].
          --  
             apply MAGIC. right. exact AG0.
          --  
             apply (GzLoadWalkKitP.pf_implM_ret _ _ (0, g2) d1 st1 QP _);
               [unfold look3_k; cbv beta iota;
                rewrite (proj2 (Z.eqb_neq _ _) AIN0), (proj2 (Z.eqb_neq _ _) AGN0), (proj2 (Z.ltb_lt _ _) AI4);
                reflexivity |].
             eapply evt_cut.
             { eapply GzLookSegGP.glkg_avail_again with (A := p) (lo := lo) (j := j) (ra := r1) (sp := Z_to_bv 64 SP).
               - rewrite ESP. exact FR2.
               - rewrite ESP. exact ST2.
               - exact (proj1 SPX).
               - exact (proj2 SPX).
               - exact GH2.
               - exact ZS2.
               - clear - AIN0 AI4 HAI2. lia.
               - exact AGN0.
               - exact AG32.
               - exact MI2. }
             intros ms' Hms'. exact (EQRET 0 _ ms' Hms').
          --  
             apply MAGIC. left. exact AI4.
  Qed.

  

  Local Lemma look2_call : forall (p SP lo B T0 : Z) (r1 r8 r9 gp tp : word) (j : list byte) (LB : list block) (g0 : gzst)
      (m0 : mem) (st0 : PState) (d0 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL0 : list block)
      (F0 : bvmap 5 word) (fc0 : bv 32)
      (v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31 : word)
      (QP : (Z * gzst) * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop),
    0 < p -> p + 248 <= ATOP -> ATOP <= SP + -32 -> SP < 2 ^ 64 ->
    1 <= T0 <= GzReadP.GZLOOK_TICKS_S ->
    GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
      (GZLOOK_D - 32) T0 m0 st0 d0 LB LBL0 (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL2)
      (Z_to_bv 64 (SP + -32)) tp fc0 lo B ->
    GzReadP.rep psegsS gz_defrep gz_infrep m0 (bmapS (DState.d_blocks d0) LBL0) p g0 ->
    gz_in_heap (bmapS (DState.d_blocks d0) LBL0) g0 (LB ++ LBL0) ->
    GzReadM.gz_rhinv g0 -> GzReadRun.gz_msgok g0 -> GzReadRun.gz_wq g0 -> GzReadRun.gz_ui g0 ->
    GzReadRun.gz_rdWB g0 ->
    gz_how g0 = LOOK -> 0 < gz_size g0 -> gz_have g0 = 0 ->
    GzBoundS.gz_lowU g0 -> GzBoundS.gz_sum g0 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP ->
    GzReadPW2.rd_f2s g0 d0 ->
    (forall a, SP + -32 <= a < SP -> ~ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp tp a) ->
    rw_cells psegsS m0 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
    hq_at p SP lo B r1 r8 r9 gp tp LB g0 m0 d0 LBL0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 QP ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                   (fun hk => ZIface.sbind (GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g0)
                                (fun a => look2_k a hk)) d0) st0 QP
      (MS (mkR (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL2) (Z_to_bv 64 (SP + -32)) gp tp v5 v6 v7 (Z_to_bv 64 p)
               (Z_to_bv 64 (p + 136)) (Z_to_bv 64 p) v11 v12 v13 v14 v15 v16 v17 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 v28 v29 v30 v31)
          F0 (Z_to_bv 64 AddrPS.f_gz_avail) fc0 None m0 (seg_rom psegsS)).
  Proof.
    intros p SP lo B T0 r1 r8 r9 gp tp j LB g0 m0 st0 d0 LBL0 F0 fc0
      v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31 QP
      HP0 HPB HSPA HSP64 HT0 CPRE Hrep Hheap Hrh Hmok Hwq Hui Hwb0 Hhow HSZ HHV0 HLOW0 HSUM0 Hd HFX FR0 HQ.
    set (L0 := bmapS (DState.d_blocks d0) LBL0) in *.
    pose proof CPRE as CP0.
    destruct CP0 as ((HR & HL0 & ND0 & _ & _ & (_ & ST0 & HLOD & MI0 & _ & _) & _ & _ & HATOP & _)
                     & (_ & _ & _ & _ & _ & _ & _ & _ & AN0 & BUD0 & _ & IDS0)).
    destruct IDS0 as (LT0 & _).
    pose proof Hheap as (NDg & HINg & _).
    assert (NDown : List.NoDup (gz_blks g0)) by exact (proj1 (NoDup_ListNoDup _) NDg).
    assert (INCLown : incl (gz_blks g0) (map fst (DState.d_blocks d0))).
    { intros b0 Ib0. destruct (HINg b0 Ib0) as (k & Ek & _).
      exact (GzKeepSeqP.lookup_some_in_k _ b0 _ (GZ_BMAP_LOOKUP _ _ b0 k HL0 Ek)). }
    pose proof Hd as (Hf2 & HSW & HER0).
    assert (IL0 : GzReadRunPf.ilt g0) by exact (GzReadRunPf.ilt_of_rhinvE g0 (conj Hrh Hmok)).
    unfold GzReadP.GZLOOK_TICKS_S in HT0.
    assert (USP : bv_unsigned (Z_to_bv 64 (SP + -32)) = SP + -32)
      by (apply ulit; pose proof (@ATOP_lo rc) as AL; clear - AL HSPA HSP64; lia).
    eapply (callee_seq_keU psegsS
              (fun hk => GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g0) look2_k
              GzReadRunPf.n_rc 1 1 (gz_blks g0)
              (fun r kept => GzReadRunPf.ravail g0 r kept /\ GzReadM.gz_rhinv (snd r) /\ GzReadRun.gz_rdW (snd r))
              d0 st0 _ QP _
              (GzReadRunPf.avail_runLdW ZHooksD.G0 g0 (gz_blks g0) IL0 Hrh (conj Hwb0 (conj Hwq Hui)) HSZ
                 (Permutation_refl _))
              ltac:(intros a; unfold GzReadRunPf.n_rc; destruct (fst a =? -1); lia)
              look2_k_lfr (fun a kept gh HRa SWg => look2_k_tot g0 a kept gh (proj1 HRa) HSZ SWg)
              HSW NDown INCLown ND0 LT0 AN0 ltac:(clear - BUD0 HT0; lia)).
    -  
      pose proof (HAVAIL p g0 v11 v12) as HA1.
      unfold GzReadPW2.rdo_contractBKDH in HA1.
      eapply HA1; clear HA1.
      + split; [apply ulit; clear - HP0 HPB HSPA HSP64; lia | split; reflexivity].
      + exact (cpre_weaken _ _ GZAVAIL_D GzReadP.GZAVAIL_TICKS_S m0 st0 d0 LB LBL0
                 (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL2) (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL2) (Z_to_bv 64 (SP + -32))
                 tp fc0 lo B CPRE
                 ltac:(clear - HD_AVAIL; lia) ltac:(unfold GzReadP.GZAVAIL_TICKS_S; clear - HT0; lia)
                 ltac:(vm_compute; reflexivity)).
      + exact Hrep.
      + exact Hheap.
      + split; [exact Hrh |]. split; [exact HSZ |].
        split; [exact Hwq |]. split; [exact Hui |]. rewrite Hhow. unfold LOOK, COPY. lia.
      + exact I.
      + exact I.
      + intros a [].
      + intros a [].
    -  
      intros [r0 g2] es d1 st1 ms1 gh1 Erun Eerr Esys (RW & RH2r & RDW2) EVO Ent Ean Esc Ecf SW1 OKP HQ1.
      cbv beta iota in HQ1.
      destruct HQ1 as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m2 & LBL1
                       & Ems & Hcp & Hlk & Hih & _ & Hhp & Hmk & Hcur2 & Hob2).
      assert (Hmok2 : GzReadRun.gz_msgok g2) by (destruct RW as (_ & (MO & _) & _); exact MO).
      assert (Hwb2 : GzReadRun.gz_rdWB g2) by (destruct RDW2 as (WB & _); exact WB).
      subst ms1. cbn [fst snd] in *.
      set (L1 := bmapS (DState.d_blocks d1) LBL1) in *.
      pose proof (avail_rc g0 _ _ _ Erun) as RC. cbn [fst] in RC.
      pose proof (avail_rk g0 _ _ _ Erun) as FPS2. unfold fps in FPS2. cbn [snd] in FPS2.
      destruct FPS2 as (FD2 & POS2 & SKP2).
      assert (F2S : GzReadPW2.rd_f2s g2 d1).
      { split; [| split; [exact SW1 |]].
        - unfold GzReadPW2.rd_f2. rewrite FD2, Esys.
          exact (avail_fk g0 (ZHooksS.gs0 d0) (r0, g2) gh1 Hf2 Erun).
        - rewrite Eerr. exact (GzRdErrno.avail_ek ZHooksD.G0 g0 (ZHooksS.gs0 d0) (r0, g2) gh1 HER0 Erun). }
      pose proof Hcp as Hcp0.
      destruct Hcp0 as ((MI2 & ST2 & _ & HR2 & LR2 & RP2 & _) & _).
      rewrite USP in ST2, RP2.
      assert (FR2 : rw_cells psegsS m2 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
      { refine (frame_kept LB LBL0 SP _ m0 m2 [CB 8 j; C8 r9; C8 r8; C8 r1] st0 HR HSPA ltac:(clear - HSP64; lia)
                  RP2 _ eq_refl FR0).
        intros a Ha [[Hfp | []] | Hxs]; [| exact (HFX a Ha Hxs)].
        pose proof (gzfp_below st0 (LB ++ LBL0) m0 L0 p g0 a HR Hheap HPB Hfp) as GB. clear - GB Ha HSPA. lia. }
      assert (SK2 : stk psegsS m2 (SP + -32) SP).
      { pose proof (Frame.stk_of_rw_cells psegsS m2 _ _ FR2) as SK. cbn [cells_size csize Nat.add] in SK.
        replace (SP + -32 + Z.of_nat 32) with SP in SK by (clear; lia). exact SK. }
      rewrite (ret_pc_even GzLookSegP.PC_GLK_AVAIL2); [| unfold GzLookSegP.PC_GLK_AVAIL2; clear; lia | reflexivity].
      pose proof Hhp as Hhp0. destruct Hhp0 as ((Hrep2 & Hrh2) & Hwq2 & Hui2 & Hcpy2).
      cbn [snd] in Hrep2, Hrh2, Hwq2, Hui2, Hcpy2.
      assert (ESP : bv_unsigned (Z_to_bv 64 SP) = SP)
        by (apply ulit; pose proof (@ATOP_lo rc) as AL; clear - AL HSPA HSP64; lia).
       
      assert (EQRET : forall (v : Z) (Pm : mem -> Prop) (ms' : machine_state),
                 GzLookSegP.glk_ret lo [] v Pm r1 (Z_to_bv 64 SP) gp tp r8 r9 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F' fc' m2
                   ms' ->
                 evt psegsS (QP ((v, g2), d1) st1) ms').
      { intros v Pm ms' (w0 & w1 & w2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 & m' & Ems' & MU' & WM' & MI'
                         & ST' & _).
        subst ms'. apply evt_done.
        assert (EQm : forall x, m' x = m2 x) by (intros x; exact (MU' x I)).
        apply (HQ v g2 d1 st1 m' LBL1 F' fc').
        - exact (cpost_fold (GZLOOK_D - 32) T0 SP lo B m0 m2 m' st0 st1 d0 d1 LB LBL0 LBL1 _ tp fc0 fc' _
                   ltac:(clear - HD_LOOK64; lia) HSPA HSP64 CPRE Hcp (fun x _ => EQm x) WM' MI').
        - exact MI'.
        - apply (Frame.stk_transport psegsS _ m2 m' (SP + -32) SP SK2 MU' WM'). intros x _. left. exact I.
        - exact Hlk.
        - exact OKP.
        - unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost. cbn [snd].
          split; [split; [| exact Hrh2] | exact (conj Hwq2 (conj Hui2 Hcpy2))].
          exact (gzrep_agree psegsS gz_defrep gz_infrep m2 m' L1 L1 p g2 FDH FIH Hrep2 WM' (fun _ _ => eq_refl)
                   (fun a _ => EQm (wa a))).
        - exact Hmk.
        - exact Hmok2.
        - exact Hwb2.
        - exact Hih.
        - exact F2S. }
       
      pose proof Hrep2 as Hrep2'. unfold GzReadP.rep, gzrep in Hrep2'.
      destruct Hrep2' as (pa2 & ma2 & ia2 & oa2 & nx2 & st02 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & q12 & q22
                          & z12 & z22 & Hself2 & HCL2 & LQ1 & LQ2 & LZ1 & LZ2 & HRG2 & HREST2 & HBF2 & HMD2 & HAP2).
      destruct (GzLoadWalkKitP.pf_rw_cells_firstn psegsS m2 p _ 26 HCL2) as [HD26 HT2].
      unfold gz_cells in HT2. cbn [firstn skipn] in HT2.
      change (p + Z.of_nat (cells_size _)) with (p + 136) in HT2.
      assert (L1z : length (firstn 4 z12) = 4%nat) by (rewrite length_firstn; clear - LZ1; lia).
      assert (L2z : length (skipn 4 z12) = 8%nat) by (rewrite length_skipn; clear - LZ1; lia).
      assert (L3z : length (firstn 4 z22) = 4%nat) by (rewrite length_firstn; clear - LZ2; lia).
      assert (L4z : length (firstn 8 (skipn 4 z22)) = 8%nat) by (rewrite length_firstn, length_skipn; clear - LZ2; lia).
      assert (L5z : length (skipn 12 z22) = 64%nat) by (rewrite length_skipn; clear - LZ2; lia).
      rewrite <- (firstn_skipn 4 z12) in HT2. rewrite (GzLoadWalkKitP.pf_split3 z22) in HT2.
      destruct (GzLoadWalkKitP.pf_zs_of_cells psegsS m2 (p + 136) _ _ _ _ _ _ _ _ _ L1z L2z L3z L4z L5z HT2)
        as [ZS2 R642].
       
      replace (Z_to_bv 64 (SP + -32)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32)) by (rewrite ESP; reflexivity).
      pose proof CPRE as ((_ & _ & _ & _ & HSPB0 & (_ & _ & HLO1 & _) & _) & (_ & _ & _ & _ & HB47 & _)).
      assert (SPX : lo <= bv_unsigned (Z_to_bv 64 SP) - 64 /\ bv_unsigned (Z_to_bv 64 SP) < 2 ^ 63).
      { rewrite ESP. rewrite USP in HLO1, HSPB0. clear - HLO1 HSPB0 HB47 HD_LOOK64. lia. }
      destruct RC as [RC | RC]; subst r0.
      +  
        apply (GzLoadWalkKitP.pf_implM_ret _ _ (-1, g2) d1 st1 QP _); [reflexivity |].
        eapply evt_cut.
        { eapply (GzLookSegP.glk_after_avail2 p lo _ _ _ _ _ _ (-1) _ _ j r1 (Z_to_bv 64 SP)).
          - rewrite ESP. exact FR2.
          - rewrite ESP. exact ST2.
          - exact (proj1 SPX).
          - exact (proj2 SPX).
          - exact ZS2.
          - right. reflexivity.
          - exact MI2. }
        intros ms' Hms'. exact (EQRET (-1) _ ms' Hms').
      + destruct (Z.eq_dec (gz_avail_in g2) 0) as [AI0 | AIN0].
        *  
          apply (GzLoadWalkKitP.pf_implM_ret _ _ (0, g2) d1 st1 QP _);
            [unfold look2_k; cbv beta iota; rewrite AI0; reflexivity |].
          eapply evt_cut.
          { eapply (GzLookSegP.glk_after_avail2 p lo _ _ _ _ _ _ 0 _ _ j r1 (Z_to_bv 64 SP)).
            - rewrite ESP. exact FR2.
            - rewrite ESP. exact ST2.
            - exact (proj1 SPX).
            - exact (proj2 SPX).
            - exact ZS2.
            - left. split; [reflexivity | exact AI0].
            - exact MI2. }
          intros ms' Hms'. exact (EQRET 0 _ ms' Hms').
        *  
          apply (zliftS_run_eqP _ (look2_commit g2)).
          { unfold look2_k. cbv beta iota. rewrite (proj2 (Z.eqb_neq _ _) AIN0). reflexivity. }
          unfold look2_commit.
          match goal with |- implM _ ?C _ ?Q _ =>
            apply (implM_evt psegsS C st1 Q (fun ms1 => implM psegsS C st1 Q ms1)); [| intros ms1 Hm; exact Hm]
          end.
          pose proof Hrh2 as (HMODE2 & _ & _ & _ & _ & HAI2 & _ & _ & _ & _ & _ & _ & _ & _ & HSZM2 & _).
          eapply evt_cut.
          { eapply GzLookSegGP.glkg_avail2_reset with (A := p) (sp := Z_to_bv 64 SP).
            - exact ZS2.
            - clear - AIN0 HAI2 HSZM2. lia.
            - exact MI2. }
          intros msr (vt0 & vt1 & vt2 & va1 & va2 & va3 & va4 & va5 & va6 & va7 & vt3 & vt4 & vt5 & vt6 & Emsr).
          subst msr. apply evt_done.
          rewrite ESP.
          assert (AN1 : DState.d_alloc_n d1 = DState.d_alloc_n d0 + Z.of_nat (GzRunS.gz_ntick es)).
          { rewrite Ean. unfold GzRunFacts.gz_tick_end. apply ZLiftFacts.ticks_eq; [lia |].
            unfold GzReadRunPf.n_rc in Ent. cbn [fst Z.eqb] in Ent. clear - Ent BUD0 HT0. lia. }
          unfold GzReadRunPf.n_rc in Ent. cbn [fst Z.eqb] in Ent.
          pose proof RW as (_ & _ & _ & SZ2 & _ & EST2 & _). cbn [snd] in SZ2, EST2.
          pose proof (glk_hd_of_cells m2 p g2 pa2 ma2 ia2 oa2 nx2 st02 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q12 q22 z12 z22
                        LQ1 LQ2 HCL2) as GH2.
          assert (RD2 : gz_rd g2 = true) by (unfold gz_rd; rewrite HMODE2; apply Z.eqb_refl).
          rewrite RD2 in GH2. cbn [pick negb] in GH2.
          pose proof HRG2 as (_ & _ & _ & _ & _ & _ & _ & RJ2 & _). unfold gz_u32, gz_s32 in RJ2.
          change (Z_to_bv 64 GzLookSegP.GLK_IRESET) with (Z_to_bv 64 AddrPS.f_inflateReset).
          eapply (reset_end p SP lo B T0 GzLookSegP.PC_GLK_GRESET (if gz_junk g2 =? -1 then 0 else 1) r1 r8 r9 gp tp
                    (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL2) j LB g0 g2 m0 m2 st0 st1 d0 d1 LBL0 LBL1 F' fc0 fc');
            [ exact HP0 | exact HPB | exact HSPA | exact HSP64
            | unfold GzLookSegP.PC_GLK_GRESET; clear; lia | reflexivity | destruct (gz_junk g2 =? -1); clear; lia
            | exact CPRE | exact Hrep | exact Hheap | exact Hcp | exact Hlk | exact OKP | exact Hmk | exact Hih
            | exact EST2 | exact Esc | exact Ecf | clear - AN1; lia | clear - AN1 Ent BUD0 HT0; lia | exact SW1
            | exact Hrep2 | exact Hrh2 | exact Hwq2 | exact Hui2 | exact Hmok2 | exact Hwb2 | exact F2S
            | clear - SZ2 HSZ; lia | exact HFX | exact FR2 | | exact HQ ].
           
          intros m3 F3 fc3 z0 z1 z2 u0 u1 u2 u3 u4 u5 u6 u7 z3 z4 z5 z6 MGH FR3 ST3 MI3.
          assert (GH3 : rw_cells psegsS m3 p ltac:(match type of GH2 with rw_cells _ _ _ ?cs => exact cs end)).
          { refine (cells_keep _ m2 m3 _ _ MGH _ GH2). intros a Ha.
            unfold GzLookSegP.glk_hd in Ha. cbn [cells_size csize Nat.add] in Ha. clear - Ha. lia. }
          replace (Z_to_bv 64 (SP + -32)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32))
            by (rewrite ESP; reflexivity).
          eapply evt_cut.
          { eapply (GzLookSegP.glk_after_reset p lo) with (sp := Z_to_bv 64 SP).
            all: first [ (unfold RehostTac.GZ_STATE_SIZE;
                          pose proof CPRE as ((_ & _ & _ & _ & _ & _ & _ & _ & HATOP0 & _) & _); clear - HPB HATOP0; lia)
                       | (rewrite ESP; exact FR3) | (rewrite ESP; exact ST3) | exact (proj1 SPX) | exact (proj2 SPX)
                       | exact GH3 | exact MI3 | (clear - RJ2; lia) ]. }
          intros ms' (q0 & q1 & q2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & q3 & q4 & q5 & q6 & m4 & Ems' & MU4 & WM4 & MI4
                      & ST4 & GH4).
          apply evt_done.
          exists q0, q1, q2, e1, e2, e3, e4, e5, e6, e7, q3, q4, q5, q6, m4.
          split; [exact Ems' |]. split; [exact MU4 |]. split; [exact WM4 |]. split; [exact MI4 |].
          split; [exact ST4 |].
          pose proof (cells_piece m4 p _ 11 3 GH4) as C3. cbn [firstn skipn GzLookSegP.glk_hd] in C3.
          match type of C3 with rw_cells _ _ ?a _ => replace a with (p + 64) in C3 by (cbn; clear; lia) end.
          exact C3.
  Qed.



   
  Local Lemma cpre_nil : forall (D T : Z) (m m' : mem) (st : PState) (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj)
      (LB LBL : list block) (ra sp tp : word) (fc : bv 32) (lo B : Z),
    0 <= D ->
    GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D T m st d LB LBL
      ra sp tp fc lo B ->
    Frame.munch [] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (bv_unsigned sp) ->
    GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D T m' st d LB LBL
      ra sp tp fc lo B.
  Proof.
    intros D T m m' st d LB LBL ra sp tp fc lo B HD PRE MU WM MI ST.
    pose proof PRE as ((_ & _ & _ & _ & _ & (_ & _ & HLOD & _) & _) & (_ & _ & HRA & _)).
    pose proof (GzDpostSeqP.gz_call_pre_push psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  prelro0S GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME GZ_TLS_BELOW
                  D T D T m m' st d LB LBL ra ra sp tp fc (bv_unsigned sp) lo B PRE HD ltac:(clear; lia) ltac:(clear; lia)
                  ltac:(clear - HLOD HD; lia) ltac:(rewrite Z.sub_diag; reflexivity) ltac:(apply Z.le_refl) HRA
                  ltac:(intros x _; exact (MU x I)) WM MI ST) as P'.
    rewrite Z_to_bv_bv_unsigned in P'. exact P'.
  Qed.

   
  Local Lemma hq_shift : forall (p SP lo B D T : Z) (r1 r8 r9 gp tp raX : word) (LB : list block) (g0 : gzst)
      (m0 m0' : mem) (st0 : PState) (d0 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL0 : list block)
      (fc0 : bv 32) (s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (QP : (Z * gzst) * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop),
    0 <= D ->
    GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D T m0 st0 d0 LB LBL0
      raX (Z_to_bv 64 (SP + -32)) tp fc0 lo B ->
    Frame.munch [] m0 m0' -> wmono psegsS m0 m0' -> mem_inv psegsS m0' ->
    stk psegsS m0' lo (bv_unsigned (Z_to_bv 64 (SP + -32))) ->
    hq_at p SP lo B r1 r8 r9 gp tp LB g0 m0 d0 LBL0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 QP ->
    hq_at p SP lo B r1 r8 r9 gp tp LB g0 m0' d0 LBL0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 QP.
  Proof.
    intros p SP lo B D T r1 r8 r9 gp tp raX LB g0 m0 m0' st0 d0 LBL0 fc0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 QP
      HD PRE MU WM MI ST HQ.
    unfold hq_at in *.
    intros v g3 d3 st3 mA LBL3 F3 fc3 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 Hcp.
    apply (HQ v g3 d3 st3 mA LBL3 F3 fc3 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31).
    pose proof (GzDpostSeqP.gz_call_post_frame psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                  rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME
                  GZ_SCHED_BELOW D T m0 st0 d0 LB LBL0 raX (Z_to_bv 64 (SP + -32)) tp fc0 lo B
                  (bv_unsigned (Z_to_bv 64 (SP + -32))) m0'
                  (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) PRE
                  ltac:(clear - HD; lia) ltac:(intros x _; exact (MU x I)) WM MI ST) as (DP0 & XP0).
    pose proof Hcp as (DP2 & XP2).
    pose proof DP0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & KP0).
    pose proof (GzDpostSeqP.gz_dpost_trans psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                  rauxv_okS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST (Z_to_bv 64 (SP + -32)) tp LB LBL0
                  LBL0 LBL3 _ _ lo B m0 m0' mA st0 st3 d0 d3 DP0 DP2 KP0) as DP.
    refine (cpost_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ (conj DP XP2) _).
    intros a [Ha | Ha]; exact Ha.
  Qed.

  

  Local Lemma tst_dispatch : forall (p SP lo B T0 : Z) (r1 r8 r9 gp tp raX : word) (j : list byte) (LB : list block)
      (g1 : gzst) (m1 : mem) (st1 : PState) (d1 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL1 : list block)
      (F1 : bvmap 5 word) (fc1 : bv 32)
      (w1 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w28 w29 w30 w31 : word)
      (QP : (Z * gzst) * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop),
    0 < p -> p + 248 <= ATOP -> ATOP <= SP + -32 -> SP < 2 ^ 64 ->
    1 <= T0 <= GzReadP.GZLOOK_TICKS_S ->
    GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
      (GZLOOK_D - 32) T0 m1 st1 d1 LB LBL1 raX (Z_to_bv 64 (SP + -32)) tp fc1 lo B ->
    GzReadP.rep psegsS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    GzReadM.gz_rhinv g1 -> GzReadRun.gz_msgok g1 -> GzReadRun.gz_wq g1 -> GzReadRun.gz_ui g1 ->
    GzReadRun.gz_rdWB g1 ->
    gz_how g1 = LOOK -> 0 < gz_size g1 -> gz_have g1 = 0 ->
    GzBoundS.gz_lowU g1 -> GzBoundS.gz_sum g1 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP ->
    GzReadPW2.rd_f2s g1 d1 ->
    (forall a, SP + -32 <= a < SP -> ~ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp tp a) ->
    rw_cells psegsS m1 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
    hq_at p SP lo B r1 r8 r9 gp tp LB g1 m1 d1 LBL1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 QP ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                    (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g1) d1) st1 QP
      (MS (mkR w1 (Z_to_bv 64 (SP + -32)) gp tp w5 w6 w7 (Z_to_bv 64 p) (Z_to_bv 64 (p + 136)) w10 w11 w12 w13 w14 w15
               w16 w17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w28 w29 w30 w31)
          F1 (Z_to_bv 64 GzLookSegP.PC_GLK_TST) fc1 None m1 (seg_rom psegsS)).
  Proof.
    intros p SP lo B T0 r1 r8 r9 gp tp raX j LB g1 m1 st1 d1 LBL1 F1 fc1
      w1 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w28 w29 w30 w31 QP
      HP0 HPB HSPA HSP64 HT0 CPRE1 Hrep1 Hheap Hrh Hmok Hwq Hui Hwb Hhow HSZ HHV0 HLOW0 HSUM0 Hd HFX FR1 HQ1.
    set (L1 := bmapS (DState.d_blocks d1) LBL1) in *.
    pose proof CPRE1 as ((HR1 & HL1 & ND1 & _ & HSPB & (_ & ST1 & HLOD & MI1 & _ & _) & _ & _ & HATOP & _)
                          & (_ & _ & _ & _ & HB47 & _ & _ & _ & _ & HANT & _)).
    pose proof (@ATOP_lo rc) as ALOW.
    assert (USP : bv_unsigned (Z_to_bv 64 (SP + -32)) = SP + -32) by (apply ulit; clear - ALOW HSPA HSP64; lia).
    assert (ESP : bv_unsigned (Z_to_bv 64 SP) = SP) by (apply ulit; clear - ALOW HSPA HSP64; lia).
    rewrite USP in ST1, HLOD, HSPB.
    pose proof Hrh as (HMODE & HHOW & HSZC & _ & _ & HAI & _ & _ & HAG & _ & _ & _ & _ & _ & HSZM & _).
    pose proof Hrep1 as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & HCL & LQ1 & LQ2 & LZ1 & LZ2 & Hrg & _).
    destruct Hrg as (_ & _ & _ & _ & RSZ & _ & RDIR & RJNK & _).
    unfold gz_u32, gz_s32 in RSZ, RDIR, RJNK.
    assert (RD : gz_rd g1 = true) by (unfold gz_rd; rewrite HMODE; apply Z.eqb_refl).
    pose proof (glk_hd_of_cells m1 p g1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 LQ1 LQ2 HCL) as GH1.
    rewrite RD in GH1. cbn [pick negb] in GH1.
    assert (ALO : p + RehostTac.GZ_STATE_SIZE <= lo) by (unfold RehostTac.GZ_STATE_SIZE; clear - HPB HATOP; lia).
    assert (SPX : lo <= bv_unsigned (Z_to_bv 64 SP) - 64 /\ bv_unsigned (Z_to_bv 64 SP) < 2 ^ 63).
    { rewrite ESP. clear - HLOD HSPB HB47 HD_LOOK64. lia. }
    assert (SZN : gz_size g1 <> 0) by (clear - HSZ; lia).
    replace (Z_to_bv 64 (SP + -32)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32)) by (rewrite ESP; reflexivity).
    match goal with |- implM _ ?C _ _ _ => set (CC := C) end.
    apply (implM_evt psegsS CC st1 QP (fun ms1 => implM psegsS CC st1 QP ms1)); [| intros ms1 Hm; exact Hm].
     
    assert (RESET2 : (gz_direct g1 = -1 \/ gz_junk g1 = 0) -> ~ (gz_junk g1 = 0 /\ gz_avail_in g1 = 0) ->
              forall (mT : mem) (jT : list byte) (x0 x1 x2 y1 y2 y3 y4 y5 y6 y7 x3 x4 x5 x6 : word),
              rw_cells psegsS mT (bv_unsigned (Z_to_bv 64 SP) + -32) [CB 8 jT; C8 r9; C8 r8; C8 r1] ->
              stk psegsS mT lo (bv_unsigned (Z_to_bv 64 SP) + -32) ->
              Frame.munch [] m1 mT -> Frame.wmono psegsS m1 mT -> mem_inv psegsS mT ->
              evt psegsS (fun ms1 => implM psegsS CC st1 QP ms1)
                (MS (mkR (Z_to_bv 64 GzLookSegP.PC_GLK_GRESET) (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32)) gp tp
                         x0 x1 x2 (Z_to_bv 64 p) (Z_to_bv 64 (p + 136)) (Z_to_bv 64 (p + 136)) y1 y2 y3 y4 y5 y6 y7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x3 x4 x5 x6)
                    F1 (Z_to_bv 64 GzLookSegP.GLK_IRESET) fc1 None mT (seg_rom psegsS))).
    { intros DJ NJA mT jT x0 x1 x2 y1 y2 y3 y4 y5 y6 y7 x3 x4 x5 x6 FRT STT MUT WMT MIT.
      rewrite ESP in FRT, STT |- *.
      apply evt_done. unfold CC.
      apply (zliftS_run_eqP _ (look2_commit g1)); [exact (look2b_split g1 SZN DJ NJA _) |].
      unfold look2_commit.
      assert (EQm : forall x, mT x = m1 x) by (intros x; exact (MUT x I)).
      assert (HrepT : GzReadP.rep psegsS gz_defrep gz_infrep mT L1 p g1)
        by exact (gzrep_agree psegsS gz_defrep gz_infrep m1 mT L1 L1 p g1 FDH FIH Hrep1 WMT (fun _ _ => eq_refl)
                    (fun a _ => EQm (wa a))).
      assert (HcpT : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                       (Z_to_bv 64 (SP + -32)) tp LB LBL1 (fun a => gzfp L1 p g1 a \/ GzReadP.no_buf a)
                       lo m1 st1 d1 mT LBL1 fc1 B).
      { apply (GzDpostSeqP.gz_call_post_frame psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                 rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME
                 GZ_SCHED_BELOW _ _ m1 st1 d1 LB LBL1 _ _ tp fc1 lo B (SP + -32) mT _ CPRE1).
        - rewrite USP. clear - HD_LOOK64. lia.
        - intros x _. exact (MUT x I).
        - exact WMT.
        - exact MIT.
        - rewrite USP. exact STT. }
      pose proof Hd as (_ & SWd & _).
      change (Z_to_bv 64 GzLookSegP.GLK_IRESET) with (Z_to_bv 64 AddrPS.f_inflateReset).
      eapply (reset_end p SP lo B T0 GzLookSegP.PC_GLK_GRESET
                (if gz_junk g1 =? -1 then 0 else 1) r1 r8 r9 gp tp raX jT LB g1 g1
                m1 mT st1 st1 d1 d1 LBL1 LBL1 F1 fc1 fc1);
        [ exact HP0 | exact HPB | exact HSPA | exact HSP64
        | unfold GzLookSegP.PC_GLK_GRESET; clear; lia | reflexivity
        | destruct (gz_junk g1 =? -1); clear; lia
        | exact CPRE1 | exact Hrep1 | exact Hheap | exact HcpT
        | intros x e k _ _ Ek; exact (BMAP_IN _ _ x k Ek) | intros x e _ H; exact H | intros b _ _; reflexivity
        | exact Hheap | reflexivity | reflexivity | reflexivity | apply Z.le_refl
        | clear - HANT HT0; lia | exact SWd
        | exact HrepT | exact Hrh | exact Hwq | exact Hui | exact Hmok | exact Hwb | exact Hd | exact HSZ
        | exact HFX | exact FRT | | exact HQ1 ].
       
      intros m3 F3 fc3 z0 z1 z2 u0 u1 u2 u3 u4 u5 u6 u7 z3 z4 z5 z6 MGH FR3 ST3 MI3.
      pose proof (cells_munch_nil m1 mT p _ GH1 MUT WMT) as GHT.
      assert (GH3 : rw_cells psegsS m3 p ltac:(match type of GHT with rw_cells _ _ _ ?cs => exact cs end)).
      { refine (cells_keep _ mT m3 _ _ MGH _ GHT). intros a Ha.
        unfold GzLookSegP.glk_hd in Ha. cbn [cells_size csize Nat.add] in Ha. clear - Ha. lia. }
      replace (Z_to_bv 64 (SP + -32)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32))
        by (rewrite ESP; reflexivity).
      eapply evt_cut.
      { eapply (GzLookSegP.glk_after_reset p lo) with (sp := Z_to_bv 64 SP).
        all: first [exact ALO | (rewrite ESP; exact FR3) | (rewrite ESP; exact ST3) | exact (proj1 SPX)
                   | exact (proj2 SPX) | exact GH3 | exact MI3 | (clear - RJNK; lia)]. }
      intros ms' (q0 & q1 & q2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & q3 & q4 & q5 & q6 & m4 & Ems & MU4 & WM4 & MI4
                  & ST4 & GH4).
      apply evt_done.
      exists q0, q1, q2, e1, e2, e3, e4, e5, e6, e7, q3, q4, q5, q6, m4.
      split; [exact Ems |]. split; [exact MU4 |]. split; [exact WM4 |]. split; [exact MI4 |].
      split; [exact ST4 |].
      pose proof (cells_piece m4 p _ 11 3 GH4) as C3. cbn [firstn skipn GzLookSegP.glk_hd] in C3.
      match type of C3 with rw_cells _ _ ?a _ => replace a with (p + 64) in C3 by (cbn; clear; lia) end.
      exact C3. }
    destruct (Z.eq_dec (gz_junk g1) 0) as [JK0 | JKN].
    {  
       
      destruct (GzLoadWalkKitP.pf_rw_cells_firstn psegsS m1 p _ 26 HCL) as [_ HT1].
      unfold gz_cells in HT1. cbn [firstn skipn] in HT1.
      change (p + Z.of_nat (cells_size _)) with (p + 136) in HT1.
      assert (L1z : length (firstn 4 zr1) = 4%nat) by (rewrite length_firstn; clear - LZ1; lia).
      assert (L2z : length (skipn 4 zr1) = 8%nat) by (rewrite length_skipn; clear - LZ1; lia).
      assert (L3z : length (firstn 4 zr2) = 4%nat) by (rewrite length_firstn; clear - LZ2; lia).
      assert (L4z : length (firstn 8 (skipn 4 zr2)) = 8%nat) by (rewrite length_firstn, length_skipn; clear - LZ2; lia).
      assert (L5z : length (skipn 12 zr2) = 64%nat) by (rewrite length_skipn; clear - LZ2; lia).
      rewrite <- (firstn_skipn 4 zr1) in HT1. rewrite (GzLoadWalkKitP.pf_split3 zr2) in HT1.
      destruct (GzLoadWalkKitP.pf_zs_of_cells psegsS m1 (p + 136) _ _ _ _ _ _ _ _ _ L1z L2z L3z L4z L5z HT1) as [ZS1 _].
      pose proof GH1 as GH1j. rewrite JK0 in GH1j.
      destruct (Z.eq_dec (gz_avail_in g1) 0) as [AV0 | AVN].
      -  
        pose proof ZS1 as ZS1a. rewrite AV0 in ZS1a.
        eapply evt_cut.
        { eapply (GzLookSegP.glk_tst_avail2 p lo) with (sp := Z_to_bv 64 SP).
          all: first [exact ALO | (rewrite ESP; exact FR1) | (rewrite ESP; exact ST1) | exact (proj1 SPX)
                     | exact (proj2 SPX) | exact GH1j | exact ZS1a | exact MI1 | (clear - RDIR; lia)]. }
        intros ms2 (c0 & c1 & c2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & c3 & c4 & c5 & c6 & m2 & Ems2 & Ee0
                    & (j2 & FR2) & ST2 & _ & MU2 & WM2 & MI2).
        cbv beta in Ee0. subst ms2 e0.
        rewrite ESP in FR2, ST2.
        assert (EQm : forall x, m2 x = m1 x) by (intros x; exact (MU2 x I)).
        assert (CPRE2 : GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                          (GZLOOK_D - 32) T0 m2 st1 d1 LB LBL1 (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL2)
                          (Z_to_bv 64 (SP + -32)) tp fc1 lo B).
        { apply (cpre_nil _ _ m1 m2); [clear - HD_LOOK64; lia | | exact MU2 | exact WM2 | exact MI2 | rewrite USP; exact ST2].
          exact (cpre_weaken _ _ (GZLOOK_D - 32) T0 m1 st1 d1 LB LBL1 raX (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL2)
                   (Z_to_bv 64 (SP + -32)) tp fc1 lo B CPRE1 ltac:(clear - HD_LOOK64; lia) ltac:(clear - HT0; lia)
                   ltac:(vm_compute; reflexivity)). }
        assert (Hrep2 : GzReadP.rep psegsS gz_defrep gz_infrep m2 L1 p g1)
          by exact (gzrep_agree psegsS gz_defrep gz_infrep m1 m2 L1 L1 p g1 FDH FIH Hrep1 WM2 (fun _ _ => eq_refl)
                      (fun a _ => EQm (wa a))).
        apply evt_done. unfold CC.
        apply (zliftS_run_eqP _
                 (fun hk => ZIface.sbind (GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g1)
                              (fun a => look2_k a hk))); [exact (look2a_split g1 SZN JK0 AV0 _) |].
        rewrite ESP.
        eapply (look2_call p SP lo B T0 r1 r8 r9 gp tp j2 LB g1 m2 st1 d1 LBL1 F1 fc1 c0 c1 c2
                  e1 e2 e3 e4 e5 e6 e7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c3 c4 c5 c6 QP HP0 HPB HSPA HSP64 HT0 CPRE2 Hrep2
                  Hheap Hrh Hmok Hwq Hui Hwb Hhow HSZ HHV0 HLOW0 HSUM0 Hd HFX FR2).
        exact (hq_shift p SP lo B (GZLOOK_D - 32) T0 r1 r8 r9 gp tp raX LB g1 m1 m2 st1 d1 LBL1 fc1
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 QP ltac:(clear - HD_LOOK64; lia) CPRE1 MU2 WM2 MI2
                 ltac:(rewrite USP; exact ST2) HQ1).
      -  
        eapply evt_cut.
        { eapply (GzLookSegGP.glkg_tst_reset0 p lo) with (sp := Z_to_bv 64 SP).
          all: first [exact ALO | (rewrite ESP; exact FR1) | (rewrite ESP; exact ST1) | exact (proj1 SPX)
                     | exact (proj2 SPX) | exact GH1j | exact ZS1 | exact MI1
                     | (clear - RDIR; lia) | (clear - AVN HAI HSZM; lia)]. }
        intros msT (tt0 & tt1 & tt2 & ta0 & ta1 & ta2 & ta3 & ta4 & ta5 & ta6 & ta7 & tt3 & tt4 & tt5 & tt6 & mT & EmsT
                    & Ea0T & (jT & FRT) & STT & _ & MUT & WMT & MIT).
        cbv beta in Ea0T. subst msT ta0.
        eapply (RESET2 (or_intror JK0) ltac:(intros [_ H]; exact (AVN H)) mT jT);
          [exact FRT | exact STT | exact MUT | exact WMT | exact MIT]. }
    destruct (Z.eq_dec (gz_direct g1) (-1)) as [DR1 | DRN].
    {  
      pose proof GH1 as GH1d. rewrite DR1 in GH1d.
      eapply evt_cut.
      { eapply (GzLookSegP.glk_tst_reset p lo) with (sp := Z_to_bv 64 SP).
        all: first [exact ALO | (rewrite ESP; exact FR1) | (rewrite ESP; exact ST1) | exact (proj1 SPX)
                   | exact (proj2 SPX) | exact GH1d | exact JKN | exact MI1 | (clear - RJNK; lia)]. }
      intros msT (tt0 & tt1 & tt2 & ta0 & ta1 & ta2 & ta3 & ta4 & ta5 & ta6 & ta7 & tt3 & tt4 & tt5 & tt6 & mT & EmsT
                  & Ea0T & (jT & FRT) & STT & _ & MUT & WMT & MIT).
      cbv beta in Ea0T. subst msT ta0.
      eapply (RESET2 (or_introl DR1) ltac:(intros [H _]; exact (JKN H)) mT jT);
        [exact FRT | exact STT | exact MUT | exact WMT | exact MIT]. }
     
    eapply evt_cut.
    { eapply (GzLookSegP.glk_tst_avail p lo) with (sp := Z_to_bv 64 SP).
      all: first [(rewrite ESP; exact FR1) | (rewrite ESP; exact ST1) | exact (proj1 SPX) | exact (proj2 SPX)
                 | exact GH1 | exact DRN | exact JKN | exact MI1 | (clear - RDIR; lia) | (clear - RJNK; lia)]. }
    intros ms2 (c0 & c1 & c2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & c3 & c4 & c5 & c6 & m2 & Ems2 & Ee0 & (j2 & FR2)
                & ST2 & GH2 & MU2 & WM2 & MI2).
    cbv beta in Ee0. subst ms2 e0.
    rewrite ESP in FR2, ST2.
    assert (EQm : forall x, m2 x = m1 x) by (intros x; exact (MU2 x I)).
    assert (CPRE2 : GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                      (GZLOOK_D - 32) T0 m2 st1 d1 LB LBL1 (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL)
                      (Z_to_bv 64 (SP + -32)) tp fc1 lo B).
    { apply (cpre_nil _ _ m1 m2); [clear - HD_LOOK64; lia | | exact MU2 | exact WM2 | exact MI2 | rewrite USP; exact ST2].
      exact (cpre_weaken _ _ (GZLOOK_D - 32) T0 m1 st1 d1 LB LBL1 raX (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL)
               (Z_to_bv 64 (SP + -32)) tp fc1 lo B CPRE1 ltac:(clear - HD_LOOK64; lia) ltac:(clear - HT0; lia)
               ltac:(vm_compute; reflexivity)). }
    assert (Hrep2 : GzReadP.rep psegsS gz_defrep gz_infrep m2 L1 p g1)
      by exact (gzrep_agree psegsS gz_defrep gz_infrep m1 m2 L1 L1 p g1 FDH FIH Hrep1 WM2 (fun _ _ => eq_refl)
                  (fun a _ => EQm (wa a))).
    apply evt_done. unfold CC.
    apply (zliftS_run_eqP _
             (fun hk => ZIface.sbind (GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g1)
                          (fun a => look3_k a hk))); [exact (look3_split g1 SZN DRN JKN _) |].
    rewrite ESP.
    eapply (look3_call p SP lo B T0 r1 r8 r9 gp tp j2 LB g1 m2 st1 d1 LBL1 F1 fc1 c0 c1 c2
              e1 e2 e3 e4 e5 e6 e7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c3 c4 c5 c6 QP HP0 HPB HSPA HSP64 HT0 CPRE2 Hrep2
              Hheap Hrh Hmok Hwq Hui Hwb Hhow HSZ HHV0 HLOW0 HSUM0 Hd HFX FR2).
    exact (hq_shift p SP lo B (GZLOOK_D - 32) T0 r1 r8 r9 gp tp raX LB g1 m1 m2 st1 d1 LBL1 fc1
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 QP ltac:(clear - HD_LOOK64; lia) CPRE1 MU2 WM2 MI2
             ltac:(rewrite USP; exact ST2) HQ1).
  Qed.

  

  Definition look1_alloc_stmtP : Prop :=
    forall (p SP lo B : Z) (r1 r8 r9 gp tp : word) (LB : list block) (g0 : gzst)
      (m0 : mem) (st0 : PState) (d0 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL0 : list block)
      (F0 : bvmap 5 word) (fc0 : bv 32)
      (v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31 : word)
      (k : bool * gzst -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS (Z * gzst))
      (QP : (Z * gzst) * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop),
    0 < p -> p + 248 <= ATOP -> ATOP <= SP + -32 -> SP < 2 ^ 64 ->
    GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
      GZLOOK_D GzReadP.GZLOOK_TICKS_S m0 st0 d0 LB LBL0 r1 (Z_to_bv 64 SP) tp fc0 lo B ->
    GzReadP.rep psegsS gz_defrep gz_infrep m0 (bmapS (DState.d_blocks d0) LBL0) p g0 ->
    gz_in_heap (bmapS (DState.d_blocks d0) LBL0) g0 (LB ++ LBL0) ->
    GzReadM.gz_rhinv g0 -> GzReadRun.gz_msgok g0 -> GzReadRun.gz_wq g0 -> GzReadRun.gz_ui g0 -> GzReadRun.gz_rdWB g0 ->
    gz_how g0 = LOOK -> gz_size g0 = 0 -> gz_have g0 = 0 ->
    GzBoundS.gz_lowU g0 -> GzBoundS.gz_sum g0 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP ->
    GzReadPW2.rd_f2s g0 d0 ->
    (forall a, SP + -32 <= a < SP -> ~ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp tp a) ->
    (forall g' gh, k (false, g') (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet ((-1, g'), gh)) ->
    (forall g1, GzRunFacts.gz_lfr ZHooksD.G0 (k (true, g1))) ->
    (forall g1 gh, GzReadRunPf.ilt g1 -> 0 < gz_size g1 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
       exists b gh2, k (true, g1) (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (b, gh2)
                     /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh) ->
    (forall (v : Z) (g3 : gzst) (d3 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st3 : PState) (m3 : mem)
            (LBL3 : list block) (F3 : bvmap 5 word) (fc3 : bv 32)
            (w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 : word),
       GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
         (Z_to_bv 64 SP) tp LB LBL0
         (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0 st3 d3 m3 LBL3 fc3 B ->
       GzCallP.gz_lkeep bmapS d0 d3 LBL0 LBL3 -> GzKeepSeqP.gz_oldkeep d0 d3 ->
       @GzReadPW2.rd_hpostW2 psegsS gz_defrep gz_infrep _ snd p (v, g3) m3 (bmapS (DState.d_blocks d3) LBL3) ->
       GzReadPW2.blk_mkeep g0 g3 (bmapS (DState.d_blocks d0) LBL0) (bmapS (DState.d_blocks d3) LBL3) ->
       GzReadRun.gz_msgok g3 -> GzReadRun.gz_rdWB g3 ->
       gz_in_heap (bmapS (DState.d_blocks d3) LBL3) g3 (LB ++ LBL3) ->
       GzReadPW2.rd_f2s g3 d3 ->
       QP ((v, g3), d3) st3
         (MS (mkR r1 (Z_to_bv 64 SP) gp tp w5 w6 w7 r8 r9 (Z_to_bv 64 v) w11 w12 w13 w14 w15 w16 w17 s2 s3 s4 s5 s6 s7 s8
                  s9 s10 s11 w28 w29 w30 w31) F3 (ret_pc r1) fc3 None m3 (seg_rom psegsS))) ->
    (forall (j : list byte) (m0' : mem) (g1 : gzst) (d1 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st1 : PState)
            (m1 : mem) (LBL1 : list block) (F1 : bvmap 5 word) (fc1 : bv 32)
            (w1 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 : word),
       munch [(SP + -32, SP)] m0 m0' -> wmono psegsS m0 m0' -> mem_inv psegsS m0' ->
       rw_cells psegsS m0' (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
       GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
         (Z_to_bv 64 (SP + -32)) tp LB LBL0
         (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st1 d1 m1 LBL1 fc1 B ->
       GzCallP.gz_lkeep bmapS d0 d1 LBL0 LBL1 -> GzKeepSeqP.gz_oldkeep d0 d1 ->
       GzReadPW2.blk_mkeep g0 g1 (bmapS (DState.d_blocks d0) LBL0) (bmapS (DState.d_blocks d1) LBL1) ->
       (forall b, In b (gz_blks g1) -> In b (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b) ->
       incl (gz_blks g0) (gz_blks g1) ->
       (forall b k a, In b (gz_blks g1) -> ~ In b (gz_blks g0) -> bmapS (DState.d_blocks d1) LBL1 b = Some k ->
          blk_addr k <= a < blk_addr k + blk_size k -> ~ GzCallP.gz_in_blks (LB ++ LBL0) a) ->
       DState.d_alloc_n d0 <= DState.d_alloc_n d1 ->
       GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
         (GZLOOK_D - 32) 1 m1 st1 d1 LB LBL1 (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL) (Z_to_bv 64 (SP + -32)) tp fc1 lo B ->
       GzReadP.rep psegsS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
       gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
       GzReadM.gz_rhinv g1 -> GzReadRun.gz_msgok g1 -> GzReadRun.gz_wq g1 -> GzReadRun.gz_ui g1 -> GzReadRun.gz_rdWB g1 ->
       gz_how g1 = LOOK -> 0 < gz_size g1 -> gz_have g1 = 0 ->
       gz_pos g1 = gz_pos g0 -> gz_skip g1 = gz_skip g0 ->
       GzBoundS.gz_lowU g1 -> GzBoundS.gz_sum g1 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP ->
       GzReadPW2.rd_f2s g1 d1 ->
       rw_cells psegsS m1 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
       implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k (true, g1)) d1) st1 QP
         (MS (mkR w1 (Z_to_bv 64 (SP + -32)) gp tp w5 w6 w7 (Z_to_bv 64 p) (Z_to_bv 64 (p + 136)) w10 w11 w12 w13 w14 w15
                  w16 w17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w28 w29 w30 w31)
             F1 (Z_to_bv 64 GzLookSegP.PC_GLK_TST) fc1 None m1 (seg_rom psegsS))) ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                   (fun hk => ZIface.sbind (GzReadM.gz_look_alloc (@GzErrorS.gz_error_h) hk g0) (fun r => k r hk)) d0)
      st0 QP
      (MS (mkR r1 (Z_to_bv 64 SP) gp tp v5 v6 v7 r8 r9 (Z_to_bv 64 p) v11 v12 v13 v14 v15 v16 v17 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 v28 v29 v30 v31)
          F0 (Z_to_bv 64 GzLookSegP.GZ_LOOK) fc0 None m0 (seg_rom psegsS)).
   
  Lemma LOOK1 : look1_alloc_stmtP.
  Proof.
    unfold look1_alloc_stmtP. eapply GzLookAllocP.look1_allocP.
     
    all: first [exact HMALLOC | exact HIINIT2 | exact HFREE | exact HGERR | idtac].
    all: eassumption.
  Qed.

   
  Theorem gz_look_walkP :
    @GzReadPW2C.gz_look_stmtPW2 rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
      prelro0S rclientS bmapS gz_defrep gz_infrep AddrPS.f_gz_look GZLOOK_D.
  Proof.
    unfold GzReadPW2C.gz_look_stmtPW2.
    intros p g a1 a2.
    unfold GzReadPW2.rd_contractBKDH, GzReadPW2.rdo_contractBKDH.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc lo B (Ha0 & Ha1 & Ha2) Hpre Hrep Hheap Hh Hd Hx HW HRC.
    subst a1' a2'.
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    destruct Hh as ((Hrh & Hhv0) & Hwq & Hui & Hmok & Hwb & Hhow & Hlow & Hsum).
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct Hxpre as (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS).
    pose proof Hrh as Hrh0.
    destruct Hrh0 as (HMODE & HHOW & HSZC & _ & _ & HAI & _ & _ & HAG & _ & _ & _ & _ & _ & HSZM & _).
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & HCL & LQ1 & LQ2 & LZ1 & LZ2 & Hrg & _).
    assert (HPB : p + 248 <= ATOP).
    { destruct Hheap as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz'). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HR Hin) as (_ & _ & HBk). clear - Ha Hsz' HBk. lia. }
    assert (HP0 : 0 < p).
    { pose proof Hheap as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
      pose proof Hself as (k' & Hk' & Ha & _). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_POS st (LB ++ LBL) m k0 HR Hin) as HPk. clear - Ha HPk. lia. }
    pose proof (bv_unsigned_in_range _ sp) as HSPR. unfold bv_modulus in HSPR.
    change (2 ^ Z.of_N 64) with (2 ^ 64) in HSPR.
    pose proof (@ATOP_lo rc) as HA0.
    assert (EA0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    subst a0.
    assert (ESP : sp = Z_to_bv 64 (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    assert (HSP32 : ATOP <= bv_unsigned sp + -32) by (clear - HLOD HATOP HD_AVAIL; lia).
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32)
      by (apply ulit; clear - HSP32 HA0 HSPR; lia).
    destruct Hrg as (_ & _ & _ & _ & RSZ & _ & RDIR & RJNK & _).
    unfold gz_u32, gz_s32 in RSZ, RDIR, RJNK.
    assert (RD : gz_rd g = true) by (unfold gz_rd; rewrite HMODE; apply Z.eqb_refl).
    pose proof (glk_hd_of_cells m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 LQ1 LQ2 HCL) as GH0.
    rewrite RD in GH0. cbn [pick negb] in GH0.
    assert (ALO : p + RehostTac.GZ_STATE_SIZE <= lo) by (unfold RehostTac.GZ_STATE_SIZE; clear - HPB HATOP; lia).
    assert (L64 : lo <= bv_unsigned sp - 64) by (clear - HLOD HD_LOOK64; lia).
    assert (S63 : bv_unsigned sp < 2 ^ 63) by (clear - HSPB HB47; lia).
     
    assert (HFX : forall a, bv_unsigned sp + -32 <= a < bv_unsigned sp ->
                    ~ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp tp a).
    { intros a Ha Hx3. destruct Hx3 as [Hx3|[Hx3|Hx3]].
      - clear - HSAP Hx3 Ha HD_AVAIL. lia.
      - destruct HERRP as (_ & HEAP1 & _). clear - HEAP1 Hx3 Ha HD_AVAIL. lia.
      - pose proof (GZ_SCHED_BELOW _ Hx3) as HSB. clear - HSB Ha HSP32. lia. }
    match goal with |- implM _ ?C _ ?Q _ => set (CC := C); set (QP := Q) end.
     
    assert (HQX : forall mC : mem, Frame.munch [(bv_unsigned sp + -32, bv_unsigned sp)] m mC -> Frame.wmono psegsS m mC ->
              hq_at p (bv_unsigned sp) lo B ra s0 s1 gp tp LB g mC d LBL s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 QP).
    { intros mC MUC WMC. unfold hq_at.
      intros v g3 d3 st3 mB LBL3 F3 fc3 w5' w6' w7' w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31
        Hcp MI3 SK3 Hlk OKP Hhp Hmk Hmok3 Hwb3 Hih3 Hf3.
      unfold QP. cbv beta iota.
      exists w5', w6', w7', w11, w12, w13, w14, w15, w16, w17, w28, w29, w30, w31, F3, fc3, mB, LBL3.
      split; [rewrite <- ESP; reflexivity |].
      split.
      - eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                  rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
                  GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                  _ _ m st d LB LBL ra sp (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc fc3 lo B mC mB mB _ _ st3 d3 LBL3 Hpre);
          [ rewrite USP; clear - HD_AVAIL; lia
          | intros x Hxx _; apply MUC; cbn [Frame.outside]; split; [rewrite USP in Hxx; exact Hxx | exact I]
          | exact WMC | exact Hcp
          | intros x _ _; reflexivity
          | exact (wmono_refl psegsS mB) | exact MI3 | rewrite USP; exact SK3 | intros a Ha; left; exact Ha ].
      - split; [exact Hlk |]. split; [exact Hih3 |]. split; [exact Hf3 |].
        exact (conj Hhp (conj Hmk (conj Hmok3 Hwb3))). }
    apply (implM_evt psegsS CC st QP (fun ms1 => implM psegsS CC st QP ms1)); [| intros ms1 Hm; exact Hm].
    destruct (Z.eq_dec (gz_size g) 0) as [SZ0 | SZN].
    {  
      apply evt_done. unfold CC.
      apply (zliftS_run_eqP _ (fun hk => ZIface.sbind (GzReadM.gz_look_alloc (@GzErrorS.gz_error_h) hk g)
                                  (fun r => look_k r hk))); [exact (look_split g _) |].
      pose proof Hpre as HpreZ. rewrite ESP in HpreZ.
      rewrite ESP.
      change (Z_to_bv 64 AddrPS.f_gz_look) with (Z_to_bv 64 GzLookSegP.GZ_LOOK).
      apply (LOOK1 p (bv_unsigned sp) lo B ra s0 s1 gp tp LB g m st d LBL F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 look_k QP HP0 HPB HSP32 ltac:(clear - HSPR; lia) HpreZ Hrep
               Hheap Hrh Hmok Hwq Hui Hwb Hhow SZ0 Hhv0 Hlow Hsum Hd HFX
               ltac:(intros g' gh; reflexivity) look_k_lfr look_k_tot).
      -  
        intros v g3 d3 st3 m3 LBL3 F3 fc3 w5' w6' w7' w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31
          Hcp Hlk OKP Hhp Hmk Hmok3 Hwb3 Hih3 Hf3.
        unfold QP. cbv beta iota.
        exists w5', w6', w7', w11, w12, w13, w14, w15, w16, w17, w28, w29, w30, w31, F3, fc3, m3, LBL3.
        rewrite <- ESP in Hcp.
        split; [rewrite <- ESP; reflexivity |].
        split; [exact Hcp |].
        split; [exact Hlk |]. split; [exact Hih3 |]. split; [exact Hf3 |].
        exact (conj Hhp (conj Hmk (conj Hmok3 Hwb3))).
      -  
        intros j' m0' g1 d1 st1 m1 LBL1 F1 fc1 w1 w5' w6' w7' w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31
          MUp WMp MIp FRp Hcpa Hlka OKa Hmka HNEW HINCL HFRESH ANle CPRE1 Hrep1 Hheap1 Hrh1 Hmok1 Hwq1 Hui1 Hwb1
          Hhow1 HSZ1 Hhv1 HPOS1 HSKP1 Hlow1 Hsum1 Hd1 FR1.
        apply (zliftS_run_eqP _ (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g1));
          [exact (look_k_true g1 _ ltac:(clear - HSZ1; lia)) |].
        apply (tst_dispatch p (bv_unsigned sp) lo B 1 ra s0 s1 gp tp (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL) j' LB g1 m1
                 st1 d1 LBL1 F1 fc1 w1 w5' w6' w7' w10 w11 w12 w13 w14 w15 w16 w17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 w28 w29 w30 w31 QP HP0 HPB HSP32 ltac:(clear - HSPR; lia) ltac:(unfold GzReadP.GZLOOK_TICKS_S; clear; lia)
                 CPRE1 Hrep1 Hheap1 Hrh1 Hmok1 Hwq1 Hui1 Hwb1 Hhow1 HSZ1 Hhv1 Hlow1 Hsum1 Hd1 HFX FR1).
         
        unfold hq_at.
        intros v g3 d3 st3 m3 LBL3 F3 fc3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31
          Hcp3 MI3 SK3 Hlk13 OK13 Hhp3 Hmk13 Hmok3 Hwb3 Hih3 Hf3.
        pose proof CPRE1 as ((HR1 & HL1 & _) & _).
        assert (ESF : gz_self g1 = gz_self g).
        { pose proof Hrep1 as Hr1. unfold GzReadP.rep, gzrep in Hr1.
          destruct Hr1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hself1 & _).
          destruct Hself1 as (k1 & Ek1 & Ak1 & Sk1).
          pose proof Hself as (k0 & Ek0 & Ak0 & Sk0).
          assert (IS0 : In (gz_self g) (gz_blks g1)) by (apply HINCL; unfold gz_blks; left; reflexivity).
          assert (E01 : bmapS (DState.d_blocks d1) LBL1 (gz_self g) = Some k0)
            by (rewrite (Hmka (gz_self g) ltac:(unfold gz_blks; left; reflexivity) IS0); exact Ek0).
          destruct (N.eq_dec (gz_self g1) (gz_self g)) as [E | NE]; [exact E |].
          exfalso.
          pose proof (blks_disj st1 (LB ++ LBL1) m1 _ g1 (gz_self g) (gz_self g1) k0 k1 HR1 Hheap1 IS0
                        ltac:(unfold gz_blks; left; reflexivity) (fun E => NE (eq_sym E)) E01 Ek1) as DJ.
          clear - DJ Ak0 Sk0 Ak1 Sk1. lia. }
        pose proof (alloc_post_join (bv_unsigned sp) lo B tp LB p g g1 m0' m1 m3 st1 st3 d d1 d3 LBL LBL1 LBL3 fc1 fc3
                      HPB HSP32 ltac:(clear - HSPR; lia) Hcpa Hcp3 ESF Hmka HFRESH) as CP03.
        assert (NDB1 : List.NoDup (map blk_id LBL1)).
        { pose proof (GZ_RHEAP_NODUP st1 (LB ++ LBL1) m1 HR1) as N. rewrite map_app in N.
          exact (NoDup_app_remove_l _ _ N). }
        apply (HQX m0' MUp WMp v g3 d3 st3 m3 LBL3 F3 fc3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31
                 CP03 MI3 SK3).
        + exact (lkeep_transS d d1 d3 LBL LBL1 LBL3 Hlka Hlk13 OK13 (proj1 HIDS) ANle HL HL1 NDB1).
        + intros x e Hxa H3. apply OKa; [exact Hxa |]. apply OK13; [clear - Hxa ANle; lia | exact H3].
        + exact Hhp3.
        + intros b I0 I3. rewrite (Hmk13 b (HINCL b I0) I3). exact (Hmka b I0 (HINCL b I0)).
        + exact Hmok3.
        + exact Hwb3.
        + exact Hih3.
        + exact Hf3. }
    assert (S0 : 0 < gz_size g) by (clear - RSZ SZN; lia).
     
    eapply evt_cut.
    { eapply (GzLookSegP.glk_nz_to_tst p lo);
        [exact ALO | exact HSTK | exact L64 | exact S63 | exact GH0 | clear - S0 HSZM RSZ; lia | exact HMI]. }
    intros ms1 (ra1 & w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & w3 & w4 & w5 & w6 & m1 & Ems1 & (j & FR1)
                & ST1 & GH1 & MU1 & WM1 & MI1).
    subst ms1.
     
    assert (CPRE1 : GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                      (GZLOOK_D - 32) GzReadP.GZLOOK_TICKS_S m1 st d LB LBL (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL)
                      (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo B).
    { exact (GzDpostSeqP.gz_call_pre_push psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS
               prelro0S GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME GZ_TLS_BELOW
               _ _ (GZLOOK_D - 32) GzReadP.GZLOOK_TICKS_S m m1 st d LB LBL ra (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL)
               sp tp fc (bv_unsigned sp + -32) lo B Hpre ltac:(clear - HD_AVAIL; lia) ltac:(clear; lia)
               ltac:(clear; lia) ltac:(clear - HLOD HD_AVAIL; lia)
               ltac:(replace (bv_unsigned sp - (bv_unsigned sp + -32)) with 32 by (clear; lia); reflexivity)
               ltac:(apply Z.le_refl) ltac:(vm_compute; reflexivity) MU1 WM1 MI1 ST1). }
    pose proof (GzLoadWalkKitP.pf_rep_munch RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH m m1 L p g st (LB ++ LBL)
                  (bv_unsigned sp + -32) (bv_unsigned sp) HSP32 ltac:(clear - HSPR; lia) HR Hheap Hrep MU1 WM1)
      as Hrep1.
    apply evt_done. unfold CC.
    exact (tst_dispatch p (bv_unsigned sp) lo B GzReadP.GZLOOK_TICKS_S ra s0 s1 gp tp
             (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL) j LB g m1 st d LBL F fc
             ra1 w0 w1 w2 b0 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6 QP
             HP0 HPB HSP32 ltac:(clear - HSPR; lia) ltac:(unfold GzReadP.GZLOOK_TICKS_S; clear; lia) CPRE1 Hrep1
             Hheap Hrh Hmok Hwq Hui Hwb Hhow S0 Hhv0 Hlow Hsum Hd HFX FR1 (HQX m1 MU1 WM1)).
  Qed.
End GzLookP.
