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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzSeekM GzReadM GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzSeekPS TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzSeekSAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafKeepAU GzEntryKitAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafRebuildAU GzStateRewinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzFreeListSAU GzFreeStepSAU GzFreeRouteKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRewindWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RewindSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ClearNativeAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

 
 
 
 
Lemma gzrw_refuse_runAU : forall garb g (d : DSA), GzSeekM.gzrewind_ok g = false ->
  GzSeekM.gzrewind_m (ZHooksS.hooksS garb) g (ZHooksS.gs0 d) = Prog.MRet ((-1, g), ZHooksS.gs0 d).
Proof. intros garb g d HOK. unfold GzSeekM.gzrewind_m. rewrite HOK. reflexivity. Qed.

 
Lemma gzrw_lsfail_runAU : forall garb g (d : DSA) e' s',
  GzSeekM.gzrewind_ok g = true ->
  SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
    SysState.SEEK_SET = (-1, e', s') ->
  GzSeekM.gzrewind_m (ZHooksS.hooksS garb) g (ZHooksS.gs0 d) =
    Prog.MRet ((-1, g), ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' e' []).
Proof.
  intros garb g d e' s' HOK HL. unfold GzSeekM.gzrewind_m. rewrite HOK.
  unfold ZIface.sbind. cbn [ZHooksS.hooksS ZHooksS.gh_lseek].
  unfold ZHooksS.sys_step, ZHooksS.gs0. cbn [ZHooksS.gs_sys ZHooksS.gs_errno].
  rewrite HL. reflexivity.
Qed.

 
Lemma gzrw_lsfail_dAU : forall (d : DSA) e' s',
  let d' := ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' e' []) d in
  DslZlibS.zt_sys (DState.d_t d') = s' /\ DslZlibS.zt_errno (DState.d_t d') = e' /\ DState.d_alloc_n d' = DState.d_alloc_n d
  /\ DState.d_blocks d' = DState.d_blocks d /\ DState.d_sched32 d' = DState.d_sched32 d /\ DState.d_cfg d' = DState.d_cfg d.
Proof.
  intros d e' s' d'.
  destruct (ZliftSKitP.zexit_fields (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' e' []) d)
    as (H1 & H2 & H3 & H4 & H5 & H6 & _).
  subst d'. cbn [ZHooksS.gs_with ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick] in H1, H2, H3.
  tauto.
Qed.

 
Local Lemma sys_lseek_fail_any_eA : forall s e e2 fd off wh e' s',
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

 
Local Lemma sys_lseek_ok_any_eA : forall s e e2 fd off wh r e' s',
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

 
Local Lemma s64_nonneg_ltA : forall x, (SysState.s64 x <? 0) = false -> 0 <= SysState.s64 x < 2 ^ 63.
Proof.
  intros x H. apply Z.ltb_ge in H. split; [exact H|]. revert H. unfold SysState.s64. cbv zeta.
  assert (B : 0 <= SysState.m64 x < 2 ^ 64) by (unfold SysState.m64; apply Z.mod_pos_bound; lia).
  destruct (SysState.m64 x <? 2 ^ 63) eqn:E; [apply Z.ltb_lt in E; lia| intros; lia].
Qed.
Local Lemma sys_lseek_ok_rangeA : forall s e fd off wh r e' s',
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
  all: match goal with Hn : (SysState.s64 ?x <? 0) = false |- _ => exact (s64_nonneg_ltA x Hn) end.
Qed.

 
Lemma gzrw_ok_runAU : forall garb g (d : DSA) r s',
  GzSeekM.gzrewind_ok g = true ->
  SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
    SysState.SEEK_SET = (r, DslZlibS.zt_errno (DState.d_t d), s') ->
  r <> -1 -> gz_msg_freed g = None ->
  GzSeekM.gzrewind_m (ZHooksS.hooksS garb) g (ZHooksS.gs0 d) =
    Prog.MRet ((0, gz_reset_m g),
               ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' (DslZlibS.zt_errno (DState.d_t d)) []).
Proof.
  intros garb g d r s' HOK HL HR HF. unfold GzSeekM.gzrewind_m. rewrite HOK.
  unfold ZIface.sbind. cbn [ZHooksS.hooksS ZHooksS.gh_lseek].
  unfold ZHooksS.sys_step, ZHooksS.gs0. cbn [ZHooksS.gs_sys ZHooksS.gs_errno].
  rewrite HL. cbn [Prog.mbind fst snd]. destruct (r =? -1) eqn:E; [apply Z.eqb_eq in E; contradiction|].
  unfold GzErrorS.gz_msg_free_h. rewrite HF. reflexivity.
Qed.

 
Lemma gzrw_msg_runAU : forall garb g (d : DSA) r s' b,
  GzSeekM.gzrewind_ok g = true ->
  SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
    SysState.SEEK_SET = (r, DslZlibS.zt_errno (DState.d_t d), s') ->
  r <> -1 -> gz_msg_freed g = Some b ->
  GzSeekM.gzrewind_m (ZHooksS.hooksS garb) g (ZHooksS.gs0 d) =
    Prog.MRet ((0, gz_reset_m g),
               ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' (DslZlibS.zt_errno (DState.d_t d))
                 [ZHooksD.ZF b]).
Proof.
  intros garb g d r s' b HOK HL HR HF. unfold GzSeekM.gzrewind_m. rewrite HOK.
  unfold ZIface.sbind. cbn [ZHooksS.hooksS ZHooksS.gh_lseek].
  unfold ZHooksS.sys_step, ZHooksS.gs0. cbn [ZHooksS.gs_sys ZHooksS.gs_errno].
  rewrite HL. cbn [Prog.mbind fst snd]. destruct (r =? -1) eqn:E; [apply Z.eqb_eq in E; contradiction|].
  unfold GzErrorS.gz_msg_free_h. rewrite HF. cbn [ZHooksS.hooksS ZHooksS.gh_free].
  unfold ZHooksS.tramp_free. reflexivity.
Qed.



Lemma gzrestA_reset : forall dr ir (m : mem) L p g pa ma ia oa,
  gz_msg g = GzNoMsg -> GzLeafStateAU.gzrestA dr ir m L p g pa ma ia oa ->
  GzLeafStateAU.gzrestA dr ir m L p (gz_reset_m g) pa ma ia oa.
Proof.
  intros dr ir m L p g pa ma ia oa Em (Hpb & Hpc & Hpsh & Hmsg & Hbuf & Hst).
  split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hpsh|]. split.
  { unfold GzLeafStateAU.msg_okA in *. rewrite Em in Hmsg. cbn [gz_reset_m gz_msg]. exact Hmsg. }
  split; [|exact Hst].
  intros Hb. destruct (Hbuf Hb) as [Hi Ho]. split.
  - replace (gz_in_live (gz_reset_m g)) with (0, 0)
      by (unfold gz_in_live, gz_reset_m; cbn; destruct (gz_next_in g); reflexivity).
    exact (GzStateRewinAU.buf_okA_empty m L _ _ _ _ Hi).
  - unfold gz_out_live in *. unfold gz_reset_m. cbn [gz_mode gz_have gz_next gz_strm gz_next_out].
    destruct (gz_mode g =? GZ_READ); [exact (GzStateRewinAU.buf_okA_empty m L _ _ _ _ Ho)| exact Ho].
Qed.

 
Lemma gzrestA_reset0 : forall dr ir (m : mem) L p g pa ma ia oa,
  GzLeafStateAU.gzrestA dr ir m L p g pa ma ia oa -> GzLeafStateAU.gzrestA dr ir m L p (gz_reset_m g) pa 0 ia oa.
Proof.
  intros dr ir m L p g pa ma ia oa (Hpb & Hpc & Hpsh & Hmsg & Hbuf & Hst).
  split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hpsh|]. split.
  { unfold GzLeafStateAU.msg_okA. cbn [gz_reset_m gz_msg]. reflexivity. }
  split; [|exact Hst].
  intros Hb. destruct (Hbuf Hb) as [Hi Ho]. split.
  - replace (gz_in_live (gz_reset_m g)) with (0, 0)
      by (unfold gz_in_live, gz_reset_m; cbn; destruct (gz_next_in g); reflexivity).
    exact (GzStateRewinAU.buf_okA_empty m L _ _ _ _ Hi).
  - unfold gz_out_live in *. unfold gz_reset_m. cbn [gz_mode gz_have gz_next gz_strm gz_next_out].
    destruct (gz_mode g =? GZ_READ); [exact (GzStateRewinAU.buf_okA_empty m L _ _ _ _ Ho)| exact Ho].
Qed.

 
Lemma gzrw_reset_blks_msgAU : forall g b s, gz_msg g = GzMsg b s ->
  gz_blks g = ([gz_self g; gz_path_blk g] ++ match gz_in g with Some (b0, _) => [b0] | None => [] end
                 ++ match gz_out g with Some (b0, _) => [b0] | None => [] end) ++ b :: gz_strm_blks (gz_strm g)
  /\ gz_blks (gz_reset_m g)
     = ([gz_self g; gz_path_blk g] ++ match gz_in g with Some (b0, _) => [b0] | None => [] end
          ++ match gz_out g with Some (b0, _) => [b0] | None => [] end) ++ gz_strm_blks (gz_strm g).
Proof.
  intros g b s Em. unfold gz_blks, gz_reset_m. cbv zeta.
  destruct (gz_mode g =? GZ_READ); cbn; destruct (gz_in g) as [[bi si]|]; destruct (gz_out g) as [[bo so]|];
    rewrite ?Em; cbn; split; reflexivity.
Qed.

Lemma gzrw_reset_keptAU : forall g b s b0, gz_msg g = GzMsg b s -> stdpp.base.NoDup (gz_blks g) ->
  In b0 (gz_blks (gz_reset_m g)) -> b0 <> b /\ In b0 (gz_blks g).
Proof.
  intros g b s b0 Em ND Hin. destruct (gzrw_reset_blks_msgAU g b s Em) as (E1 & E2).
  rewrite E1 in ND |- *. rewrite E2 in Hin.
  split; [exact (GzFreeListSAU.NoDup_mid_neS _ _ _ b b0 ND Hin)|].
  apply in_app_or in Hin. apply in_or_app. destruct Hin as [H|H]; [left; exact H| right; right; exact H].
Qed.



Lemma gzrw_zexit_blocksAU : forall (d : DSA) (X : list (N * (aptrA * Z))) (n : Z) (s' : SysState.sysS) (e : Z)
    (l : list ZHooksD.zev),
  ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) n s' e l) (DState.sd_blocks d X)
  = DState.sd_blocks (ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) n s' e []) d) X.
Proof.
  intros d X n s' e l. unfold ZliftSKitP.zexit. destruct d. cbn.
  first [ reflexivity
        | match goal with |- context [DslZlibS.zt_set_sys ?t _] => is_var t; destruct t end; reflexivity ].
Qed.

 
Lemma gzrepA_reset_rebuild : forall dr ir (m m' : mem) L p g pa ma ia oa nx st jk hw ef rs fn ni no ao
    pad1 pad2 zr1 zr2,
  GzLeafStateAU.GZA_DEFREP_HEAP_FRAME dr -> GzLeafStateAU.GZA_INFREP_HEAP_FRAME ir ->
  GzLeafStateAU.gzrepA dr ir m L p g -> gz_msg g = GzNoMsg -> GzLeafStateAU.gzrestA dr ir m L p g pa ma ia oa ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  wmono psegsAUS m m' ->
  GzLeafRebuildAU.gz_stw_keepA L p g m m' ->
  rw_cells psegsAUS m' p (GzStateP.gz_cells (gz_reset_m g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  GzLeafStateAU.gzrepA dr ir m' L p (gz_reset_m g).
Proof.
  intros dr ir m m' L p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 FDH FIH Hrep Em Hrest
         L1 L2 L3 L4 Hmono Ha Hc.
  assert (Hrg : gz_ranges g /\ (GzStateP.gz_bufs g = false -> gz_in g = None /\ gz_out g = None)
                /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE)).
  { destruct Hrep as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 &
                      q1 & q2 & q3 & q4 & _ & _ & _ & _ & _ & _ & Hr & _ & Hb & Hm & _). auto. }
  destruct Hrg as (Hr & Hb & Hm).
  apply (GzLeafRebuildAU.gzrepA_rebuild dr ir m m' L p g (gz_reset_m g) pa ma ia oa nx st jk hw ef rs fn ni no ao
           pad1 pad2 zr1 zr2 FDH FIH Hrep (GzStateRebuildP.gz_same_blocks_reset g)
           (gzrestA_reset dr ir m L p g pa ma ia oa Em Hrest) (GzStateRebuildP.gz_ranges_reset g Hr) Hb Hm
           L1 L2 L3 L4 Hmono Ha Hc).
Qed.

Section GzRewindPfAU.
  Context {rc : runConstT}.
   
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPS := (AMalloc_iface.AHEAP AI).
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_fpA : Z -> Prop.
  

  #[local] Abbreviation sys_preA := (TrampSysStmt.sys_pre psegsAUS AddrAUS.d_fabsent).
  #[local] Abbreviation errno_preA := (TrampSysStmt.errno_pre psegsAUS AddrAUS.d_fabsent).
  #[local] Abbreviation sys_cellsA := (TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent).
  #[local] Abbreviation errno_addrA := (fun tp : word => errno_addr tp).
  #[local] Abbreviation RATPA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation repA := (GzLeafStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation seek_preA :=
    (@RewindSpecAU.gz_seek_preA rc AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS
       atraces_okS aresv_okS gz_defrep gz_infrep).
  #[local] Abbreviation seek_postA :=
    (@RewindSpecAU.gz_seek_postA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS
       glob_shzS gz_defrep gz_infrep).

  

  Definition GZREWIND_STACK_SAU : Z := 64 + Z.max TrampSysStmt.LSEEK_DEPTH ABase.AFREE_STACK.
  #[local] Abbreviation DSTK := GZREWIND_STACK_SAU.
  #[local] Abbreviation TICKS := GzSeekPS.GZSEEK_TICKS.

   
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Lemma L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Proof. unfold GzCallAU.GZA_SYS_PRE. intros D m s sp tp lo (H1 & H2 & H3 & _). exact (conj H1 (conj H2 H3)). Qed.
  Lemma L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Proof. unfold GzCallAU.GZA_ERRNO_CELL. intros D m sp tp errv (H1 & _). exact H1. Qed.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
   
  Hypothesis FDK : GzLeafKeepAU.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Hypothesis FIK : GzLeafKeepAU.GZA_INFREP_HEAP_KEEP gz_infrep.
  Lemma FDH : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Proof. exact (GzLeafKeepAU.gz_defrep_frame_of_keepA gz_defrep FDK). Qed.
  Lemma FIH : GzLeafStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.
  Proof. exact (GzLeafKeepAU.gz_infrep_frame_of_keepA gz_infrep FIK). Qed.

  Lemma dstk_ge : 80 <= DSTK.
  Proof. unfold GZREWIND_STACK_SAU, TrampSysStmt.LSEEK_DEPTH. lia. Qed.

   
  Lemma gzrw_lsfail_implAU : forall RNG (g : gzst) (d : DSA) (st : PStateA)
      (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state) e' s',
    GzSeekM.gzrewind_ok g = true ->
    SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
      SysState.SEEK_SET = (-1, e', s') ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG
      (Q ((-1, g), ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' e' []) d) st RNG) ms ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzSeekM.gzrewind_m hk g) d) st Q ms.
  Proof.
    intros RNG g d st Q ms e' s' HOK HL HE.
    apply (proj2 (ZliftSKitA.zliftS_unfoldA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0
                    (fun hk => GzSeekM.gzrewind_m hk g) d (-1, g) _ st Q ms
                    (gzrw_lsfail_runAU ZHooksD.G0 g d e' s' HOK HL))).
    cbn [ZHooksS.gs_log ZHooksS.gs_with rev ZHooksD.replayD].
    apply ZliftSKitF.implMF_modify_l. exact HE.
  Qed.

  

  Lemma gzrw_ok_implAU : forall RNG (g : gzst) (d : DSA) (st : PStateA)
      (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state) r s',
    GzSeekM.gzrewind_ok g = true ->
    SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
      SysState.SEEK_SET = (r, DslZlibS.zt_errno (DState.d_t d), s') ->
    r <> -1 -> gz_msg_freed g = None ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG
      (Q ((0, gz_reset_m g),
          ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s'
                              (DslZlibS.zt_errno (DState.d_t d)) []) d) st RNG) ms ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzSeekM.gzrewind_m hk g) d) st Q ms.
  Proof.
    intros RNG g d st Q ms r s' HOK HL HR HF HE.
    apply (proj2 (ZliftSKitA.zliftS_unfoldA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0
                    (fun hk => GzSeekM.gzrewind_m hk g) d (0, gz_reset_m g) _ st Q ms
                    (gzrw_ok_runAU ZHooksD.G0 g d r s' HOK HL HR HF))).
    cbn [ZHooksS.gs_log ZHooksS.gs_with rev ZHooksD.replayD].
    apply ZliftSKitF.implMF_modify_l. exact HE.
  Qed.

   
   
   
  Lemma gzrewind_refuse_routeAU : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (lo B : Z),
    GzSeekM.gzrewind_ok g = false ->
    seek_preA DSTK TICKS a0 ra L RNG m st d LB LBL FK p g sp tp fc lo B ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzSeekM.gzrewind_m hk g) d) st
      (seek_postA DSTK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzrewind) fc None m (seg_rom psegsAUS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B HOK PRE.
    destruct PRE as (Ha0 & Hp & Hrep & HIH & Hrd & Hwr & Hpre).
    pose proof L1 as HL1. pose proof L2 as HL2.
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (-1, g) d st);
      [exact (gzrw_refuse_runAU ZHooksD.G0 g d HOK)|].
    pose proof dstk_ge as DG. pose proof (@ATOP_hi rc) as AHI.
    assert (EN : mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
                 /\ lo + 64 <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - DSTK
                 /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
                 /\ shbase_ok psegsAUS m /\ gz_fpA RNG p
                 /\ (p + 248 <= bv_unsigned sp - 64 \/ bv_unsigned sp <= p)
                 /\ (0 <= p /\ p + 248 <= ATOP)
                 /\ (forall k, In k (LB ++ LBL) ->
                       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                       /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP)).
    { eapply GzEntryKitAU.gz_entryA with (D := DSTK) (K := 64); try eassumption; lia. }
    destruct EN as (MI & ST & LO64 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & _ & _ & _ & _ & Hrg & _ & _ & _ & _ & BLK).
    assert (MS32 : - 2 ^ 31 <= gz_mode g < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg; tauto).
    assert (ES32 : - 2 ^ 31 <= gz_err g < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg; tauto).
    assert (A0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    eapply (GzRewindWalkAU.gzrw_refuse_machineAU RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
              s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              A0 Hp ltac:(lia) HOK MS32 ES32 Hc MI ST LO64 LOA FSTK FIMG SB BLK FPA SEP).
    intros a1' a2' a3' m' MU WM MI' ST'. apply ExecF.evtF_done.
    assert (CHG : GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned sp) m m')
      by (apply (GzEntryKitAU.gz_chg_of_munchA m m' lo (bv_unsigned sp) 64); [lia | lia | exact MU | exact WM]).
    unfold RewindSpecAU.gz_seek_postA. cbv beta iota.
    exists t0, t1, t2, a1', a2', a3', a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity|].
    split; [eapply GzDpostSeqAU.gz_call_post_frameA; eassumption|].
    split.
    { destruct CHG as (WM0 & EQ).
      exact (GzLeafStateAU.gzrepA_stk_chg gz_defrep gz_infrep m m' _ p g (LB ++ LBL) lo (bv_unsigned sp) FDH FIH Hrep
               (GzEntryKitAU.gz_in_heap_appA _ g LB LBL HIH) HB LOA WM0 EQ). }
    split; [exact HIH|]. split; [intros x e k _ _ Hk; exact (LibBlkMapA.bmapA_In _ _ _ _ Hk)|]. split; [exact Hrd|].
    intros HWm. destruct (Hwr HWm) as (HV & HW1 & HW2). split; [exact HV|]. split; [exact HW1|].
    intros Hsz. destruct (HW2 Hsz) as (b & sb & k & E1 & E2 & C). exists b, sb, k.
    split; [exact E1|]. split; [exact E2|].
    eapply rw_cells_transport; [exact C | exact MU | exact WM |].
    unfold GzStateP.c8. cbn [disjoint_from cells_size csize]. lia.
  Qed.

   
   
   
  Hypothesis LSEEK : TrampSysStmtSAU.tramp_sys_lseekSAU_stmt.
  

  Hypothesis H_SYS_POST : forall (D T : Z) (L : alayout) (RNG : footprint) (m m' : mem) (st : PStateA) (d d' : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop)
      (W : list (Z * Z)) (s' : SysState.sysS) (e' : Z),
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    munch W m m' -> wmono psegsAUS m m' ->
    Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp)
                      \/ ((exists k : ablk3, In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)
                              /\ LibBlkMapA.ab3_addr k <= fst iv
                              /\ snd iv <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
                          /\ (forall a, fst iv <= a < snd iv -> X a))
                      \/ (fst iv < snd iv /\ forall a, fst iv <= a < snd iv -> sys_fpA a)
                      \/ (errno_addrA tp <= fst iv /\ snd iv <= errno_addrA tp + 4)) W ->
    mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
    sys_cellsA m' s' -> rw_cells psegsAUS m' (errno_addrA tp) [C4 (Z_to_bv 64 e')] ->
    DslZlibS.zt_sys (DState.d_t d') = s' -> DslZlibS.zt_errno (DState.d_t d') = e' ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_blocks d' = DState.d_blocks d ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    call_postA D sp tp L RNG LB LBL FK X lo m st d' m' LBL fc B RNG.
  

  Hypothesis H_SYS_FP : forall a : Z,
    TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAUS.d_fabsent -> sys_fpA a.
  Hypothesis H_XSYS : forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (b : ablock)
      (a : Z),
    AHEAPS L RNG s LBs m -> In b LBs -> ABase.ab_addr b <= a < ABase.ab_addr b + ABase.ab_size b ->
    ~ (sys_fpA a \/ errno_addr (Z_to_bv 64 RATPA) <= a < errno_addr (Z_to_bv 64 RATPA) + 4).
  Hypothesis H_ERRNO_AMEM : amem_rng (errno_addr (Z_to_bv 64 RATPA)) 4.

  

  Lemma gzrw_sys_keptAU : forall (m m2 : mem) (lo : Z) (sp tp : word) (a : Z),
    munch [(bv_unsigned sp - 80, bv_unsigned sp);
           (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent, TrampSysStmt.SYS_END AddrAUS.d_fabsent);
           (errno_addr tp, errno_addr tp + 4)] m m2 ->
    tp = Z_to_bv 64 RATPA -> ATOP <= lo -> lo <= bv_unsigned sp - 80 -> 0 <= a <= ATOP ->
    (a < ATOP -> ~ (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAUS.d_fabsent) ->
     ~ (errno_addr tp <= a < errno_addr tp + 4) -> m2 (wa a) = m (wa a))
    /\ m2 (wa (shadow_of a)) = m (wa (shadow_of a)).
  Proof.
    intros m m2 lo sp tp a MU TPE LO LD Ha.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof H_ERRNO_AMEM as EA. rewrite <- TPE in EA.
    split.
    - intros Hlt N1 N2. apply MU. cbn [outside]. rewrite wa_unsigned by lia. repeat split; try exact I; lia.
    - apply MU. cbn [outside]. unfold shadow_of.
      assert (R : 0 <= Z.shiftr a 3 + SHB < 2 ^ 64)
        by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      rewrite wa_unsigned by exact R.
      unfold amem_rng, SHB, HIGHMEM_LO, TrampSysStmt.SYS_END, TrampSysStmt.PLAN_TAB in *.
      rewrite Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
      repeat split; try exact I; Z.div_mod_to_equations; lia.
  Qed.

   
   
   
  Lemma gzrewind_lsfail_routeAU : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (lo B : Z) (e' : Z) (s' : SysState.sysS),
    GzSeekM.gzrewind_ok g = true ->
    SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
      SysState.SEEK_SET = (-1, e', s') ->
    seek_preA DSTK TICKS a0 ra L RNG m st d LB LBL FK p g sp tp fc lo B ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzSeekM.gzrewind_m hk g) d) st
      (seek_postA DSTK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzrewind) fc None m (seg_rom psegsAUS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B e' s' HOK HL PRE.
    destruct PRE as (Ha0 & Hp & Hrep & HIH & Hrd & Hwr & Hpre).
    pose proof L1 as HL1. pose proof L2 as HL2.
    apply (gzrw_lsfail_implAU RNG g d st _ _ e' s' HOK HL).
    pose proof dstk_ge as DG. pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    assert (EN : mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
                 /\ lo + 80 <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - DSTK
                 /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
                 /\ shbase_ok psegsAUS m /\ gz_fpA RNG p
                 /\ (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p)
                 /\ (0 <= p /\ p + 248 <= ATOP)
                 /\ (forall k, In k (LB ++ LBL) ->
                       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                       /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP)).
    { eapply GzEntryKitAU.gz_entryA with (D := DSTK) (K := 80); try eassumption; lia. }
    destruct EN as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & _)].
    destruct P6 as (SC & _ & _ & _ & S2 & TP). destruct P7 as (ER & S1 & S3).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & _ & _ & _ & _ & Hrg & _ & _ & _ & _ & BLK).
    assert (RG4 : (- 2 ^ 31 <= gz_mode g < 2 ^ 31) /\ (- 2 ^ 31 <= gz_err g < 2 ^ 31)
                  /\ (- 2 ^ 31 <= gz_fd g < 2 ^ 31) /\ (- 2 ^ 63 <= gz_start g < 2 ^ 63))
      by (clear - Hrg; unfold gz_ranges, gz_s32, gz_s64 in Hrg; tauto).
    destruct RG4 as (MS32 & ES32 & FD32 & ST64).
    assert (A0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (P2x : p + 248 <= 2 ^ 64) by (clear - HPB AHI; lia).
    assert (LD80 : lo <= bv_unsigned sp - 80) by (clear - LD DG; lia).
    assert (LO64 : lo + 64 <= bv_unsigned sp) by (clear - LO80; lia).
    assert (SPHI : bv_unsigned sp <= 2 ^ 47) by (clear - P5 X5; lia).
    assert (S1' : errno_addr tp + 4 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= errno_addr tp)
      by (clear - S1 DG; lia).
    assert (S2' : TrampSysStmt.SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - 80
                  \/ bv_unsigned sp <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent) by (clear - S2 DG; lia).
     
    pose proof H_XSYS as HX. rewrite <- X1 in HX.
    pose proof H_ERRNO_AMEM as RERR. rewrite <- X1 in RERR.
    assert (XSk : forall k a, In k (LB ++ LBL) ->
              LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
              ~ (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAUS.d_fabsent)
              /\ ~ (errno_addr tp <= a < errno_addr tp + 4)).
    { intros k a Hin Hr.
      assert (INB : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
      pose proof (HX _ _ _ _ _ _ a P1 INB Hr) as N.
      split; intros C; apply N; [left; apply H_SYS_FP; exact C | right; exact C]. }
    destruct Hs as (k0 & Hk0 & Hka & Hks).
    assert (INk : In k0 (LB ++ LBL)).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k1 & Hk1 & Hin1).
      rewrite Hk0 in Hk1. injection Hk1 as <-. apply in_or_app; right; exact Hin1. }
    assert (XSp : forall a, p <= a < p + 248 ->
              ~ (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAUS.d_fabsent)
              /\ ~ (errno_addr tp <= a < errno_addr tp + 4))
      by (intros a Ha; apply (XSk k0 a INk); clear - Ha Hka Hks; lia).
    assert (PS : TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent < TrampSysStmt.SYS_END AddrAUS.d_fabsent)
      by (unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia).
    assert (S4b : p + 248 <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent \/ TrampSysStmt.SYS_END AddrAUS.d_fabsent <= p).
    { destruct (Z_le_gt_dec (p + 248) (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)) as [C|C]; [left; exact C|].
      destruct (Z_le_gt_dec (TrampSysStmt.SYS_END AddrAUS.d_fabsent) p) as [C2|C2]; [right; exact C2|].
      exfalso.
      apply (proj1 (XSp (Z.max p (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)) ltac:(clear - C C2 PS; lia))).
      clear - C C2 PS. lia. }
    assert (S4c : p + 248 <= errno_addr tp \/ errno_addr tp + 4 <= p).
    { destruct (Z_le_gt_dec (p + 248) (errno_addr tp)) as [C|C]; [left; exact C|].
      destruct (Z_le_gt_dec (errno_addr tp + 4) p) as [C2|C2]; [right; exact C2|].
      exfalso. apply (proj2 (XSp (Z.max p (errno_addr tp)) ltac:(clear - C C2; lia))). clear - C C2. lia. }
     
    eapply (GzRewindWalkAU.gzrw_entry_callAU LSEEK RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
              s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              (DslZlibS.zt_sys (DState.d_t d)) (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))
              A0 Hp P2x HOK MS32 ES32 FD32 ST64 Hc MI SC ER ST LD80 LOA FSTK FIMG P16 RERR TP
              S1' S2' S3 SB BLK FPA SEP S4b S4c).
    intros m2 r0 e0 s0' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 LS MU WM MI2 ST2 FR Hc2 SZ2 SC' ER'.
     
    rewrite (sys_lseek_fail_any_eA _ _ (bv_unsigned (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))) _ _ _ _ _ HL)
      in LS.
    injection LS as <- <- <-.
     
    eapply (GzRewindWalkAU.gzrw_lsfail_tailAU RNG _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ _ _ _ _
              y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 F fc m2 lo MI2 ST2 FR LO64 LOA SPHI
              FSTK FIMG).
    intros a1' STT. apply ExecF.evtF_done.
    unfold RewindSpecAU.gz_seek_postA. cbv beta iota.
    destruct (gzrw_lsfail_dAU d e' s') as (D1 & D2 & D3 & D4 & D5 & D6).
    set (d' := ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' e' []) d) in *.
    exists y5, y6, y7, a1', y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, F, fc, m2, LBL.
    split; [reflexivity|].
    split.
    { apply (H_SYS_POST DSTK TICKS L RNG m m2 st d d' LB LBL FK ra sp tp fc lo B _ _ s' e' Hpre MU WM);
        try assumption.
      constructor; [left; cbn [fst snd]; clear - LD80; lia|].
      constructor; [right; right; left; cbn [fst snd]; split; [exact PS | intros a Ha; apply H_SYS_FP; exact Ha]|].
      constructor; [right; right; right; cbn [fst snd]; clear; lia | constructor]. }
    split.
    { rewrite D4.
      apply (GzLeafStateAU.gzrepA_agree gz_defrep gz_infrep m m2 _ _ p g FDH FIH Hrep WM); [intros b _; reflexivity|].
      split.
      - intros a Hfp.
        assert (RA : exists k, In k (LB ++ LBL)
                     /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
        { destruct Hfp as [Hpa|(b & k & Hb & _ & Hk & Hr)].
          - exists k0. split; [exact INk | clear - Hpa Hka Hks; lia].
          - exists k. split; [| exact Hr]. apply in_or_app; right.
            eapply GzLeafStateAU.gz_in_heapA_blk; [exact HIH | exact Hb | exact Hk]. }
        destruct RA as (k & Hin & Hr). destruct (HB k Hin) as (K0 & K1 & K2).
        destruct (XSk k a Hin Hr) as (N1 & N2).
        assert (RA2 : 0 <= a <= ATOP) by (clear - K0 K1 K2 Hr; lia).
        destruct (gzrw_sys_keptAU m m2 lo sp tp a MU X1 LOA LD80 RA2) as (KA & KS).
        split; [apply KA; [clear - K2 Hr; lia | exact N1 | exact N2] | exact KS].
      - intros b k Hb Hk.
        assert (Hin : In k (LB ++ LBL))
          by (apply in_or_app; right; eapply GzLeafStateAU.gz_in_heapA_blk; [exact HIH | exact Hb | exact Hk]).
        destruct (HB k Hin) as (K0 & K1 & K2).
        assert (RA3 : 0 <= LibBlkMapA.ab3_addr k <= ATOP) by (clear - K0 K1 K2; lia).
        exact (proj2 (gzrw_sys_keptAU m m2 lo sp tp (LibBlkMapA.ab3_addr k) MU X1 LOA LD80 RA3)). }
    split; [rewrite D4; exact HIH|]. split; [intros x e k _ _ Hk; exact (LibBlkMapA.bmapA_In _ _ _ _ Hk)|]. split; [exact Hrd|].
    intros HWm. destruct (Hwr HWm) as (HV & HW1 & HW2). split; [exact HV|]. split; [exact HW1|].
    intros Hsz. destruct (HW2 Hsz) as (b & sb & k & E1 & E2 & C). exists b, sb, k.
    split; [exact E1|]. split; [rewrite D4; exact E2|].
    eapply rw_cells_transport; [exact C | exact MU | exact WM |].
    unfold GzStateP.c8. cbn [disjoint_from cells_size csize]. lia.
  Qed.
  

  Variable LOCPS : Z.
  Hypothesis N_SYS : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis P_APRES : GzCallAU.GZA_LOCPIN_APRES psegsAUS apresS RATPA LOCPS.
  Hypothesis P_XSYS : GzCallAU.GZA_LOCPIN_XSYS sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis Z_ERRNO : @GzCallAU.GZA_ERRNO_ZAPART rc errno_addrA RATPA.
  Hypothesis A_LIST : GzCallAU.GZA_APRES_LIST apresS.
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis W_APRES : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.
  Hypothesis K_RAUXV : GzCallAU.GZA_RAUXV_KEEP apresS rauxv_okA.
  Hypothesis K_SCHED : GzCallAU.GZA_SCHED_KEEP apresS sched_rep.
  Hypothesis K_SYS : GzCallAU.GZA_SYS_KEEP apresS sys_cellsA.
  Hypothesis K_ERRNO : GzCallAU.GZA_ERRNO_KEEP psegsAUS apresS errno_addrA RATPA.
  Hypothesis K_RT : GzCallAU.GZA_RT_HEAP AHEAPS rt_cellsS.
  Hypothesis K_GLOB : GzCallAU.GZA_GLOB_KEEP apresS glob_shzS.
  Hypothesis K_STKSH : @GzCallAU.GZA_STKSH_KEEP rc psegsAUS apresS.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallAU.GZA_APRES_MONO apresS.
  Hypothesis A_DROP : GzCallAU.GZA_APRES_DROP AHEAPS apresS.
  Hypothesis A_BRIDGE : forall LBs sp (X : Z -> Prop) (m m' : mem),
    AMalloc_iface.aheap_pres (AMalloc_iface.aci AI) LBs sp m m' -> apresS LBs sp X m m'.
  Hypothesis S_BLOCKS : GzCallAU.GZA_SCHED_BLOCKS sched_rep.
  Hypothesis H_ROW : forall L : alayout, atraces_okS L ->
    In [ABase.AFREE_PC; AddrAUS.f_gzrewind + 484] (ABase.al_U L).

   
   
   
  Lemma gzrw_keepAU : forall (m m2 m' : mem) (Lm : N -> option ablk3) (p : Z) (g : gzst) (LBs : list ablk3) (lo : Z)
      (sp tp : word),
    munch [(bv_unsigned sp - 80, bv_unsigned sp);
           (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent, TrampSysStmt.SYS_END AddrAUS.d_fabsent);
           (errno_addr tp, errno_addr tp + 4)] m m2 ->
    munch [(p, p + 148)] m2 m' ->
    tp = Z_to_bv 64 RATPA -> ATOP <= lo -> lo <= bv_unsigned sp - 80 ->
    GzStateBlkA.gz_in_heapA Lm g LBs ->
    (forall k, In k LBs ->
       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    (forall k a, In k LBs -> LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
       ~ (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAUS.d_fabsent)
       /\ ~ (errno_addr tp <= a < errno_addr tp + 4)) ->
    (forall a, p <= a < p + 248 ->
       ~ (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAUS.d_fabsent)
       /\ ~ (errno_addr tp <= a < errno_addr tp + 4)) ->
    GzStateBlkA.gz_apartA Lm g p -> amem_rng p 248 -> 0 <= p -> p + 248 <= ATOP ->
    GzLeafRebuildAU.gz_stw_keepA Lm p g m m'.
  Proof.
    intros m m2 m' Lm p g LBs lo sp tp MU MU' TPE LOA LD HIH HB XS XSp Hap RV HP0 HPB.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (OWN : forall b k a, In b (GzStateBlkA.gz_ownedA g) -> Lm b = Some k ->
              LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
              (0 <= a < ATOP /\ (a < p \/ p + 248 <= a))
              /\ ~ (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAUS.d_fabsent)
              /\ ~ (errno_addr tp <= a < errno_addr tp + 4)).
    { intros b k a Hb Hk Hr.
      assert (Hbb : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
      destruct HIH as (_ & HIN & _). destruct (HIN b Hbb) as (k' & Hk' & Hin'). rewrite Hk in Hk'. injection Hk' as <-.
      destruct (HB k Hin') as (K0 & K1 & K2). pose proof (Hap b k Hb Hk). split; [lia|]. exact (XS k a Hin' Hr). }
    assert (OWN0 : forall b k, In b (GzStateBlkA.gz_ownedA g) -> Lm b = Some k ->
              0 <= LibBlkMapA.ab3_addr k <= ATOP).
    { intros b k Hb Hk.
      assert (Hbb : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
      destruct HIH as (_ & HIN & _). destruct (HIN b Hbb) as (k' & Hk' & Hin'). rewrite Hk in Hk'. injection Hk' as <-.
      destruct (HB k Hin') as (K0 & K1 & K2). lia. }
     
    assert (SH2 : forall a, 0 <= a <= ATOP -> m' (wa (shadow_of a)) = m2 (wa (shadow_of a))).
    { intros a Ha. apply MU'. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite wa_unsigned by (Z.div_mod_to_equations; lia).
      unfold amem_rng, SHB, HIGHMEM_LO in RV.
      cbn [outside]. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    assert (SH : forall a, 0 <= a <= ATOP -> m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros a Ha. rewrite (SH2 a Ha). exact (proj2 (gzrw_sys_keptAU m m2 lo sp tp a MU TPE LOA LD Ha)). }
    split; [| split].
    - intros a [Hpa|(b & k & Hb & Hk & Hr)] Hw.
      + assert (HA : 0 <= a <= ATOP) by lia.
        destruct (XSp a Hpa) as (N1 & N2).
        transitivity (m2 (wa a)).
        * apply MU'. rewrite wa_unsigned by lia. unfold GzStateP.gz_state_w in Hw.
          cbn [outside]. repeat split; try exact I; lia.
        * exact (proj1 (gzrw_sys_keptAU m m2 lo sp tp a MU TPE LOA LD HA) ltac:(lia) N1 N2).
      + destruct (OWN b k a Hb Hk Hr) as ((R1 & R2) & N1 & N2).
        assert (HA : 0 <= a <= ATOP) by lia.
        transitivity (m2 (wa a)).
        * apply MU'. rewrite wa_unsigned by lia. cbn [outside]. repeat split; try exact I; lia.
        * exact (proj1 (gzrw_sys_keptAU m m2 lo sp tp a MU TPE LOA LD HA) ltac:(lia) N1 N2).
    - intros a [Hpa|(b & k & Hb & Hk & Hr)]; apply SH; [lia|].
      destruct (OWN b k a Hb Hk Hr) as ((R1 & R2) & _). lia.
    - intros b k Hb Hk. apply SH. exact (OWN0 b k Hb Hk).
  Qed.

   
   
   
  Lemma gzrewind_ok_nomsg_routeAU : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (lo B : Z) (r : Z) (s' : SysState.sysS),
    GzSeekM.gzrewind_ok g = true ->
    SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
      SysState.SEEK_SET = (r, DslZlibS.zt_errno (DState.d_t d), s') ->
    r <> -1 -> gz_msg g = GzNoMsg ->
    seek_preA DSTK TICKS a0 ra L RNG m st d LB LBL FK p g sp tp fc lo B ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzSeekM.gzrewind_m hk g) d) st
      (seek_postA DSTK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzrewind) fc None m (seg_rom psegsAUS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B r s' HOK HL HR Em PRE.
    destruct PRE as (Ha0 & Hp & Hrep & HIH & Hrd & Hwr & Hpre).
    pose proof L1 as HL1. pose proof L2 as HL2.
    assert (HF : gz_msg_freed g = None) by (unfold gz_msg_freed; rewrite Em; reflexivity).
    pose proof (sys_lseek_ok_rangeA _ _ _ _ _ _ _ _ HL HR) as HRr.
    apply (gzrw_ok_implAU RNG g d st _ _ r s' HOK HL HR HF).
    pose proof dstk_ge as DG. pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    assert (EN : mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
                 /\ lo + 80 <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - DSTK
                 /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
                 /\ shbase_ok psegsAUS m /\ gz_fpA RNG p
                 /\ (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p)
                 /\ (0 <= p /\ p + 248 <= ATOP)
                 /\ (forall k, In k (LB ++ LBL) ->
                       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                       /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP)).
    { eapply GzEntryKitAU.gz_entryA with (D := DSTK) (K := 80); try eassumption; lia. }
    destruct EN as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & _)].
    destruct P6 as (SC & _ & _ & _ & S2 & TP). destruct P7 as (ER & S1 & S3).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & LL1 & LL2 & LL3 & LL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
    assert (RG4 : (- 2 ^ 31 <= gz_mode g < 2 ^ 31) /\ (- 2 ^ 31 <= gz_err g < 2 ^ 31)
                  /\ (- 2 ^ 31 <= gz_fd g < 2 ^ 31) /\ (- 2 ^ 63 <= gz_start g < 2 ^ 63))
      by (clear - Hrg; unfold gz_ranges, gz_s32, gz_s64 in Hrg; tauto).
    destruct RG4 as (MS32 & ES32 & FD32 & ST64).
    assert (A0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (P2x : p + 248 <= 2 ^ 64) by (clear - HPB AHI; lia).
    assert (LD80 : lo <= bv_unsigned sp - 80) by (clear - LD DG; lia).
    assert (LO64 : lo + 64 <= bv_unsigned sp) by (clear - LO80; lia).
    assert (SPHI : bv_unsigned sp <= 2 ^ 47) by (clear - P5 X5; lia).
    assert (S1' : errno_addr tp + 4 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= errno_addr tp)
      by (clear - S1 DG; lia).
    assert (S2' : TrampSysStmt.SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - 80
                  \/ bv_unsigned sp <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent) by (clear - S2 DG; lia).
     
    pose proof H_XSYS as HX. rewrite <- X1 in HX.
    pose proof H_ERRNO_AMEM as RERR. rewrite <- X1 in RERR.
    assert (XSk : forall k a, In k (LB ++ LBL) ->
              LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
              ~ (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAUS.d_fabsent)
              /\ ~ (errno_addr tp <= a < errno_addr tp + 4)).
    { intros k a Hin Hr.
      assert (INB : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
      pose proof (HX _ _ _ _ _ _ a P1 INB Hr) as N.
      split; intros C; apply N; [left; apply H_SYS_FP; exact C | right; exact C]. }
    destruct Hs as (k0 & Hk0 & Hka & Hks).
    assert (INk : In k0 (LB ++ LBL)).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k1 & Hk1 & Hin1).
      rewrite Hk0 in Hk1. injection Hk1 as <-. apply in_or_app; right; exact Hin1. }
    assert (XSp : forall a, p <= a < p + 248 ->
              ~ (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAUS.d_fabsent)
              /\ ~ (errno_addr tp <= a < errno_addr tp + 4))
      by (intros a Ha; apply (XSk k0 a INk); clear - Ha Hka Hks; lia).
    assert (PS : TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent < TrampSysStmt.SYS_END AddrAUS.d_fabsent)
      by (unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia).
    assert (S4b : p + 248 <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent \/ TrampSysStmt.SYS_END AddrAUS.d_fabsent <= p).
    { destruct (Z_le_gt_dec (p + 248) (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)) as [C|C]; [left; exact C|].
      destruct (Z_le_gt_dec (TrampSysStmt.SYS_END AddrAUS.d_fabsent) p) as [C2|C2]; [right; exact C2|].
      exfalso.
      apply (proj1 (XSp (Z.max p (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)) ltac:(clear - C C2 PS; lia))).
      clear - C C2 PS. lia. }
    assert (S4c : p + 248 <= errno_addr tp \/ errno_addr tp + 4 <= p).
    { destruct (Z_le_gt_dec (p + 248) (errno_addr tp)) as [C|C]; [left; exact C|].
      destruct (Z_le_gt_dec (errno_addr tp + 4) p) as [C2|C2]; [right; exact C2|].
      exfalso. apply (proj2 (XSp (Z.max p (errno_addr tp)) ltac:(clear - C C2; lia))). clear - C C2. lia. }
    assert (Hma : ma = 0).
    { destruct Hrest as (_ & _ & _ & Hmsg & _). unfold GzLeafStateAU.msg_okA in Hmsg. rewrite Em in Hmsg. exact Hmsg. }
    assert (Hmode : gz_mode g = GZ_READ).
    { pose proof HOK as HOK0. unfold GzSeekM.gzrewind_ok in HOK0. apply andb_prop in HOK0. destruct HOK0 as [H1 _].
      apply Z.eqb_eq in H1. exact H1. }
     
    eapply (GzRewindWalkAU.gzrw_entry_callAU LSEEK RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
              s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              (DslZlibS.zt_sys (DState.d_t d)) (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))
              A0 Hp P2x HOK MS32 ES32 FD32 ST64 Hc MI SC ER ST LD80 LOA FSTK FIMG P16 RERR TP
              S1' S2' S3 SB BLK FPA SEP S4b S4c).
    intros m2 r0 e0 s0' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 LS MU WM MI2 ST2 FR Hc2 SZ2 SC' ER'.
     
    destruct (sys_lseek_ok_any_eA _ _ (bv_unsigned (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))) _ _ _ _ _ _ HL HR)
      as (HLw & _).
    rewrite HLw in LS. injection LS as <- <- <-.
    rewrite Z_to_bv_bv_unsigned in ER'.
     
    assert (AL8 : p mod 8 = 0 /\ amem_rng p 248) by (destruct BLK as (AL & _ & RV); split; [exact AL | exact RV]).
    destruct AL8 as (AL & RV).
    assert (SEP64 : p + 248 <= bv_unsigned sp - 64 \/ bv_unsigned sp <= p) by (clear - SEP; lia).
    assert (RR : - 2 ^ 63 <= r < 2 ^ 63) by (clear - HRr; lia).
    eapply (GzRewindWalkAU.gzrw_ok_nomsg_tailAU RNG _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              _ _ y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 F fc m2 lo p r g pa ma ia oa nx st0 jk hw ef rs fn
              ni no ao pad1 pad2 zr1 zr2 Hp P2x Hmode Hma HR RR Hc2 MI2 ST2 FR LO64 LOA SPHI FSTK FIMG AL SZ2 RV
              FPA SEP64).
    intros a1' a2' a3' a4' m' MU' WM' MI' ST' Hc'. apply ExecF.evtF_done.
    unfold RewindSpecAU.gz_seek_postA. cbv beta iota.
    destruct (gzrw_lsfail_dAU d (DslZlibS.zt_errno (DState.d_t d)) s') as (D1 & D2 & D3 & D4 & D5 & D6).
    set (d' := ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s'
                                   (DslZlibS.zt_errno (DState.d_t d)) []) d) in *.
    assert (WMt : wmono psegsAUS m m') by (eapply wmono_trans; [exact WM | exact WM']).
    assert (MU4 : munch [(bv_unsigned sp - 80, bv_unsigned sp);
                         (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent, TrampSysStmt.SYS_END AddrAUS.d_fabsent);
                         (errno_addr tp, errno_addr tp + 4); (p, p + 148)] m m').
    { intros x HO. cbn [outside] in HO. destruct HO as (O1 & O2 & O3 & O4 & _).
      rewrite (MU' x) by (cbn [outside]; split; [exact O4 | exact I]).
      apply MU. cbn [outside]. repeat split; try exact I; assumption. }
    assert (STm2 : stk psegsAUS m2 lo (bv_unsigned sp)).
    { replace (bv_unsigned sp)
        with (bv_unsigned sp + -64
              + Z.of_nat (cells_size [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]))
        by (cbn [cells_size csize]; clear; lia).
      apply stk_release; [replace (bv_unsigned sp + -64) with (bv_unsigned sp - 64) by (clear; lia); exact ST2
                         | exact FR | clear - LD80; lia]. }
    assert (HA2 : AHEAPS L RNG (ModelA.psa_m st) (GzCallAU.gz_blocksA LB LBL FK) m2).
    { assert (POST1 : call_postA DSTK sp tp L RNG LB LBL FK (fun _ : Z => False) lo m st d' m2 LBL fc B RNG).
      { apply (H_SYS_POST DSTK TICKS L RNG m m2 st d d' LB LBL FK ra sp tp fc lo B _ _ s'
                 (DslZlibS.zt_errno (DState.d_t d)) Hpre MU WM); try assumption.
        constructor; [left; cbn [fst snd]; clear - LD80; lia|].
        constructor; [right; right; left; cbn [fst snd]; split; [exact PS | intros a Ha; apply H_SYS_FP; exact Ha]|].
        constructor; [right; right; right; cbn [fst snd]; clear; lia | constructor]. }
      destruct POST1 as ((_ & _ & _ & _ & HA & _) & _). exact HA. }
    assert (SCm : sys_cellsA m' s').
    { apply (W_SYS L RNG _ _ m2 m' lo (bv_unsigned sp) [(p, p + 148)] s' SC' HA2 P9 SPHI MU' WM').
      unfold GzCallAU.gz_wr_okA.
      apply Forall_cons; [cbn [fst snd]; right; exists k0; split; [| clear - Hka Hks; lia] | apply Forall_nil].
      unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact INk. }
    assert (ERm : rw_cells psegsAUS m' (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))]).
    { eapply rw_cells_transport; [exact ER' | exact MU' | exact WM' |].
      cbn [disjoint_from cells_size csize]. clear - S4c. lia. }
    assert (INB0 : In (GzCallAU.to_ablockS k0) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact INk).
    assert (KP : GzLeafRebuildAU.gz_stw_keepA (bmapA (DState.d_blocks d) LBL) p g m m').
    { apply (gzrw_keepAU m m2 m' _ p g (LB ++ LBL) lo sp tp MU MU' X1 LOA LD80
               (GzEntryKitAU.gz_in_heap_appA _ g LB LBL HIH) HB XSk XSp Hap RV HP0 HPB). }
    exists y5, y6, y7, a1', a2', a3', a4', y15, y16, y17, y28, y29, y30, y31, F, fc, m', LBL.
    split; [reflexivity|].
    split.
    { apply (H_SYS_POST DSTK TICKS L RNG m m' st d d' LB LBL FK ra sp tp fc lo B _ _ s'
               (DslZlibS.zt_errno (DState.d_t d)) Hpre MU4 WMt); try assumption.
      constructor; [left; cbn [fst snd]; clear - LD80; lia|].
      constructor; [right; right; left; cbn [fst snd]; split; [exact PS | intros a Ha; apply H_SYS_FP; exact Ha]|].
      constructor; [right; right; right; cbn [fst snd]; clear; lia|].
      constructor; [right; left; cbn [fst snd]; split | constructor].
      - exists k0. split; [exact INB0 | clear - Hka Hks; lia].
      - intros a Ha. left. clear - Ha. lia. }
    split.
    { rewrite D4. rewrite Hma in Hrest.
      apply (gzrepA_reset_rebuild gz_defrep gz_infrep m m' _ p g pa 0 ia oa _ st0 jk hw ef rs fn _ no ao
               pad1 pad2 zr1 zr2 FDH FIH Hrep Em Hrest LL1 LL2 LL3 LL4 WMt KP Hc'). }
    assert (EB : gz_blks (gz_reset_m g) = gz_blks g).
    { unfold gz_blks, gz_reset_m. cbv zeta.
      cbn [gz_self gz_path_blk gz_in gz_out gz_msg gz_strm]. rewrite Em. reflexivity. }
    split; [rewrite D4; unfold GzStateBlkA.gz_in_heapA in HIH |- *; rewrite EB; exact HIH|].
    split; [intros x e k _ _ Hk; exact (LibBlkMapA.bmapA_In _ _ _ _ Hk)|]. 
    split; [intros _; apply GzSeekM.gz_rhinv_reset_m; exact (Hrd Hmode)|].
    intros Hw. exfalso. unfold gz_reset_m in Hw. rewrite Hmode in Hw. cbv zeta in Hw. cbn [gz_mode] in Hw.
    unfold GZ_READ, GZ_WRITE in Hw. clear - Hw. lia.
  Qed.
   
   
   
  Lemma gzrewind_ok_msg_routeAU : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (lo B : Z) (r : Z) (s' : SysState.sysS) (bm : N) (sm : list Z),
    GzSeekM.gzrewind_ok g = true ->
    SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
      SysState.SEEK_SET = (r, DslZlibS.zt_errno (DState.d_t d), s') ->
    r <> -1 -> gz_msg g = GzMsg bm sm ->
    GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
    seek_preA DSTK TICKS a0 ra L RNG m st d LB LBL FK p g sp tp fc lo B ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzSeekM.gzrewind_m hk g) d) st
      (seek_postA DSTK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzrewind) fc None m (seg_rom psegsAUS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B r s' bm sm HOK HL HR Em PIN PRE.
    destruct PRE as (Ha0 & Hp & Hrep & HIH & Hrd & Hwr & Hpre).
    pose proof L1 as HL1. pose proof L2 as HL2.
    pose proof (sys_lseek_ok_rangeA _ _ _ _ _ _ _ _ HL HR) as HRr.
    assert (Hmode : gz_mode g = GZ_READ).
    { pose proof HOK as HOK0. unfold GzSeekM.gzrewind_ok in HOK0. apply andb_prop in HOK0. destruct HOK0 as [H1 _].
      apply Z.eqb_eq in H1. exact H1. }
    assert (Herr : gz_err g <> Z_MEM_ERROR).
    { pose proof HOK as HOK0. unfold GzSeekM.gzrewind_ok, GzSeekM.Z_BUF_ERROR in HOK0. apply andb_prop in HOK0.
      destruct HOK0 as [_ H2]. apply orb_prop in H2.
      destruct H2 as [H2|H2]; apply Z.eqb_eq in H2; rewrite H2; intros E; vm_compute in E; discriminate E. }
    assert (HF : gz_msg_freed g = Some bm).
    { unfold gz_msg_freed. rewrite Em. destruct (Z.eqb_spec (gz_err g) Z_MEM_ERROR); [contradiction | reflexivity]. }
    apply (proj2 (ZliftSKitA.zliftS_unfoldA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0
                    (fun hk => GzSeekM.gzrewind_m hk g) d (0, gz_reset_m g) _ st _ _
                    (gzrw_msg_runAU ZHooksD.G0 g d r s' bm HOK HL HR HF))).
    cbn [ZHooksS.gs_log ZHooksS.gs_with rev app].
    apply GzFreeRouteKitAU.implMDA_prefixA.
    pose proof dstk_ge as DG. pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    assert (EN : mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
                 /\ lo + 80 <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - DSTK
                 /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
                 /\ shbase_ok psegsAUS m /\ gz_fpA RNG p
                 /\ (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p)
                 /\ (0 <= p /\ p + 248 <= ATOP)
                 /\ (forall k, In k (LB ++ LBL) ->
                       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                       /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP)).
    { eapply GzEntryKitAU.gz_entryA with (D := DSTK) (K := 80); try eassumption; lia. }
    destruct EN as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & _)].
    destruct P6 as (SC & _ & _ & _ & S2 & TP). destruct P7 as (ER & S1 & S3).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & LL1 & LL2 & LL3 & LL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
    assert (RG4 : (- 2 ^ 31 <= gz_mode g < 2 ^ 31) /\ (- 2 ^ 31 <= gz_err g < 2 ^ 31)
                  /\ (- 2 ^ 31 <= gz_fd g < 2 ^ 31) /\ (- 2 ^ 63 <= gz_start g < 2 ^ 63))
      by (clear - Hrg; unfold gz_ranges, gz_s32, gz_s64 in Hrg; tauto).
    destruct RG4 as (MS32 & ES32 & FD32 & ST64).
    assert (A0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (P2x : p + 248 <= 2 ^ 64) by (clear - HPB AHI; lia).
    assert (LD80 : lo <= bv_unsigned sp - 80) by (clear - LD DG; lia).
    assert (LO64 : lo + 64 <= bv_unsigned sp) by (clear - LO80; lia).
    assert (SPHI : bv_unsigned sp <= 2 ^ 47) by (clear - P5 X5; lia).
    assert (S1' : errno_addr tp + 4 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= errno_addr tp)
      by (clear - S1 DG; lia).
    assert (S2' : TrampSysStmt.SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - 80
                  \/ bv_unsigned sp <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent) by (clear - S2 DG; lia).
     
    pose proof H_XSYS as HX. rewrite <- X1 in HX.
    pose proof H_ERRNO_AMEM as RERR. rewrite <- X1 in RERR.
    assert (XSk : forall k a, In k (LB ++ LBL) ->
              LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
              ~ (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAUS.d_fabsent)
              /\ ~ (errno_addr tp <= a < errno_addr tp + 4)).
    { intros k a Hin Hr.
      assert (INB : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
      pose proof (HX _ _ _ _ _ _ a P1 INB Hr) as N.
      split; intros C; apply N; [left; apply H_SYS_FP; exact C | right; exact C]. }
    destruct Hs as (k0 & Hk0 & Hka & Hks).
    assert (INk : In k0 (LB ++ LBL)).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k1 & Hk1 & Hin1).
      rewrite Hk0 in Hk1. injection Hk1 as <-. apply in_or_app; right; exact Hin1. }
    assert (XSp : forall a, p <= a < p + 248 ->
              ~ (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAUS.d_fabsent)
              /\ ~ (errno_addr tp <= a < errno_addr tp + 4))
      by (intros a Ha; apply (XSk k0 a INk); clear - Ha Hka Hks; lia).
    assert (PS : TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent < TrampSysStmt.SYS_END AddrAUS.d_fabsent)
      by (unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia).
    assert (S4b : p + 248 <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent \/ TrampSysStmt.SYS_END AddrAUS.d_fabsent <= p).
    { destruct (Z_le_gt_dec (p + 248) (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)) as [C|C]; [left; exact C|].
      destruct (Z_le_gt_dec (TrampSysStmt.SYS_END AddrAUS.d_fabsent) p) as [C2|C2]; [right; exact C2|].
      exfalso.
      apply (proj1 (XSp (Z.max p (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)) ltac:(clear - C C2 PS; lia))).
      clear - C C2 PS. lia. }
    assert (S4c : p + 248 <= errno_addr tp \/ errno_addr tp + 4 <= p).
    { destruct (Z_le_gt_dec (p + 248) (errno_addr tp)) as [C|C]; [left; exact C|].
      destruct (Z_le_gt_dec (errno_addr tp + 4) p) as [C2|C2]; [right; exact C2|].
      exfalso. apply (proj2 (XSp (Z.max p (errno_addr tp)) ltac:(clear - C C2; lia))). clear - C C2. lia. }
    pose proof Hpre as HpreY.
    destruct HpreY as [_ (_ & Y2 & Y3 & _ & _ & _ & _ & _ & Y9 & _ & _ & Y12 & Y13 & _)].
    destruct P15 as (F1 & _).
    pose proof Hrep as HrepS.
    destruct HrepS as (q01 & q02 & q03 & q04 & q05 & q06 & q07 & q08 & q09 & q10 & q11 & q12 & q13 & q14 & q15
                       & q16 & q17 & q18 & Hs0 & _).
     
    pose proof Hrest as Hrest0. destruct Hrest0 as (_ & _ & _ & Hmsg & _).
    unfold GzLeafStateAU.msg_okA in Hmsg. rewrite Em in Hmsg.
    destruct Hmsg as (_ & (km & Hkm & Hkma & _) & _ & _).
    destruct km as [[pm Am] nm]. cbn [LibBlkMapA.ab3_addr fst snd] in Hkma. subst Am.
    pose proof (LibBlkMapA.bmapA_In _ _ _ _ Hkm) as INm.
    assert (INBm : In (GzCallAU.to_ablockS (pm, ma, nm)) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INm).
    destruct (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ P1 INBm) as (MB1 & MB2 & MB3).
    cbn [GzCallAU.to_ablockS ABase.ab_addr ABase.ab_size fst snd] in MB1, MB2, MB3.
    assert (I0 : 0 < ABase.AIMG_HI) by (vm_compute; reflexivity).
    assert (MA : 0 < ma < 2 ^ 64) by (clear - MB1 MB2 MB3 I0 AHI ALO; lia).
    assert (Hbin : In bm (gz_blks g))
      by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right;
          exact (GzStateP.in_owned_msg g bm sm Em)).
    assert (Hbne : bm <> gz_self g)
      by exact (GzLeafStateAU.owned_not_selfA _ g p bm Hap Hs0 (GzStateP.in_owned_msg g bm sm Em)).
    assert (INB0 : In (GzCallAU.to_ablockS k0) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact INk).
    assert (AL8 : p mod 8 = 0 /\ amem_rng p 248) by (destruct BLK as (AL & _ & RV); split; [exact AL | exact RV]).
    destruct AL8 as (AL & RV).
    assert (SEP64 : p + 248 <= bv_unsigned sp - 64 \/ bv_unsigned sp <= p) by (clear - SEP; lia).
    assert (RR : - 2 ^ 63 <= r < 2 ^ 63) by (clear - HRr; lia).
    assert (RAV : 0 <= AddrAUS.f_gzrewind + 484 < 2 ^ 47) by (vm_compute; split; [discriminate | reflexivity]).
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp - 64)
      by (rewrite unsigned_lit by (clear - LO64 LOA ALO SPHI; lia); clear; lia).
    assert (URA : bv_unsigned (Z_to_bv 64 (AddrAUS.f_gzrewind + 484)) = AddrAUS.f_gzrewind + 484)
      by (apply unsigned_lit; clear - RAV; lia).
    assert (US0 : bv_unsigned (Z_to_bv 64 (p + 120)) = p + 120)
      by (apply unsigned_lit; clear - HP0 HPB AHI; lia).
     
    eapply (GzRewindWalkAU.gzrw_entry_callAU LSEEK RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
              s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              (DslZlibS.zt_sys (DState.d_t d)) (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))
              A0 Hp P2x HOK MS32 ES32 FD32 ST64 Hc MI SC ER ST LD80 LOA FSTK FIMG P16 RERR TP
              S1' S2' S3 SB BLK FPA SEP S4b S4c).
    intros m2 r0 e0 s0' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 LS MU WM MI2 ST2 FR Hc2 SZ2 SC' ER'.
     
    destruct (sys_lseek_ok_any_eA _ _ (bv_unsigned (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))) _ _ _ _ _ _ HL HR)
      as (HLw & _).
    rewrite HLw in LS. injection LS as <- <- <-.
    rewrite Z_to_bv_bv_unsigned in ER'.
    

    destruct (gzrw_lsfail_dAU d (DslZlibS.zt_errno (DState.d_t d)) s') as (D1 & D2 & D3 & D4 & D5 & D6).
    set (d1 := ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s'
                                   (DslZlibS.zt_errno (DState.d_t d)) []) d) in D1, D2, D3, D4, D5, D6.
    assert (STm2 : stk psegsAUS m2 lo (bv_unsigned sp)).
    { replace (bv_unsigned sp)
        with (bv_unsigned sp + -64
              + Z.of_nat (cells_size [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]))
        by (cbn [cells_size csize]; clear; lia).
      apply stk_release; [replace (bv_unsigned sp + -64) with (bv_unsigned sp - 64) by (clear; lia); exact ST2
                         | exact FR | clear - LD80; lia]. }
    assert (POST1 : call_postA DSTK sp tp L RNG LB LBL FK (fun _ : Z => False) lo m st d1 m2 LBL fc B RNG).
    { apply (H_SYS_POST DSTK TICKS L RNG m m2 st d d1 LB LBL FK ra sp tp fc lo B _ _ s'
               (DslZlibS.zt_errno (DState.d_t d)) Hpre MU WM); try assumption.
      constructor; [left; cbn [fst snd]; clear - LD80; lia|].
      constructor; [right; right; left; cbn [fst snd]; split; [exact PS | intros a Ha; apply H_SYS_FP; exact Ha]|].
      constructor; [right; right; right; cbn [fst snd]; clear; lia | constructor]. }
    assert (NX : call_preA DSTK TICKS L RNG m2 st d1 LB LBL FK ra sp tp fc lo B
                 /\ GzCallAU.gz_locale_pinA psegsAUS LOCPS m2 tp).
    { eapply GzDpostSeqAU.gz_call_pre_nextA;
        [ exact HL1 | exact N_SYS | exact N_ERRNO | exact P_APRES | exact P_XSYS | exact Z_ERRNO
        | vm_compute; discriminate | vm_compute; discriminate
        | exact Hpre | exact PIN | exact POST1 | intros a _ F0; exact F0
        | clear - DG; lia | exact Y3 | exact D5 | exact D6
        | rewrite D3; apply Z.le_refl | rewrite D3; exact Y9 ]. }
    destruct NX as (PRE2 & PIN2).
    assert (REP2 : repA m2 (bmapA (DState.d_blocks d1) LBL) p g).
    { rewrite D4.
      apply (GzLeafStateAU.gzrepA_agree gz_defrep gz_infrep m m2 _ _ p g FDH FIH Hrep WM); [intros b _; reflexivity|].
      split.
      - intros a Hfp.
        assert (RA : exists k, In k (LB ++ LBL)
                     /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
        { destruct Hfp as [Hpa|(b & k & Hb & _ & Hk & Hr)].
          - exists k0. split; [exact INk | clear - Hpa Hka Hks; lia].
          - exists k. split; [| exact Hr]. apply in_or_app; right.
            eapply GzLeafStateAU.gz_in_heapA_blk; [exact HIH | exact Hb | exact Hk]. }
        destruct RA as (k & Hin & Hr). destruct (HB k Hin) as (K0 & K1 & K2).
        destruct (XSk k a Hin Hr) as (N1 & N2).
        assert (RA2 : 0 <= a <= ATOP) by (clear - K0 K1 K2 Hr; lia).
        destruct (gzrw_sys_keptAU m m2 lo sp tp a MU X1 LOA LD80 RA2) as (KA & KS).
        split; [apply KA; [clear - K2 Hr; lia | exact N1 | exact N2] | exact KS].
      - intros b k Hb Hk.
        assert (Hin : In k (LB ++ LBL))
          by (apply in_or_app; right; eapply GzLeafStateAU.gz_in_heapA_blk; [exact HIH | exact Hb | exact Hk]).
        destruct (HB k Hin) as (K0 & K1 & K2).
        assert (RA3 : 0 <= LibBlkMapA.ab3_addr k <= ATOP) by (clear - K0 K1 K2; lia).
        exact (proj2 (gzrw_sys_keptAU m m2 lo sp tp (LibBlkMapA.ab3_addr k) MU X1 LOA LD80 RA3)). }
    pose proof PRE2 as PRE2q.
    destruct PRE2q as [(Q1 & Q2 & Q3 & _ & _ & _ & _ & _ & Q9 & _) _].
    assert (HIH1 : GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d1) LBL) g LBL) by (rewrite D4; exact HIH).
    assert (Hap1 : GzStateBlkA.gz_apartA (bmapA (DState.d_blocks d1) LBL) g p) by (rewrite D4; exact Hap).
    assert (Hkm1 : bmapA (DState.d_blocks d1) LBL bm = Some (pm, ma, nm)) by (rewrite D4; exact Hkm).
     
    eapply (GzRewindWalkAU.gzrw_ok_to_freeAU RNG _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              _ _ y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 F fc m2 lo p r g pa ma ia oa nx st0 jk hw ef rs fn
              ni no ao pad1 pad2 zr1 zr2 Hp P2x Hmode MA Herr ES32 HR RR Hc2 MI2 ST2 FR LO64 LOA SPHI FSTK FIMG AL SZ2
              RV FPA SEP64).
    intros a2' a3' a4' m3 MU1 WM1 MI3 ST3 FR3 Hc3 SZ3. apply ExecF.evtF_done.
    assert (WOK1 : GzCallAU.gz_wr_okA (GzCallAU.gz_blocksA LB LBL FK) lo (bv_unsigned sp) [(p, p + 120)]).
    { unfold GzCallAU.gz_wr_okA.
      apply Forall_cons; [cbn [fst snd]; right; exists k0; split; [exact INB0 | clear - Hka Hks; lia] | apply Forall_nil]. }
    assert (HA3 : AHEAPS L RNG (ModelA.psa_m st) (GzCallAU.gz_blocksA LB LBL FK) m3)
      by exact (W_AHEAP L RNG _ _ m2 m3 lo (bv_unsigned sp) _ Q1 Q9 SPHI MU1 WM1 WOK1).
     
    eapply (GzFreeStepSAU.gz_free_stepA AI RESV L RNG _ _ gp tp
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              F fc m3 st d (GzCallAU.gz_blocksA LB LBL FK) bm pm nm ma nm lo []).
    - exact (LibBlkMapKeepA.bmapA_lookup _ _ _ _ P2 Hkm).
    - exact HA3.
    - exact INBm.
    - exact MI3.
    - rewrite USP. exact ST3.
    - pose proof P9 as P9u. unfold GzCallAU.GZA_PAGE in P9u. clear - P9u. lia.
    - rewrite USP. unfold GZREWIND_STACK_SAU in LD. clear - LD. lia.
    - exact X1.
    - reflexivity.
    - rewrite USP. clear - Y12. lia.
    - rewrite USP, US0. clear - HPB LOA LO64. lia.
    - rewrite URA. exact (H_ROW L Y13).
    - exact F1.
    - rewrite URA. vm_compute. discriminate.
    - rewrite URA. unfold ABase.AFREE_PC. vm_compute. discriminate.
    - rewrite USP. clear - Y2. Z.div_mod_to_equations. lia.
    - intros st' RNG' t0' t1' t2' a0' a1' a2'' a3'' a4'' a5' a6' a7' t3' t4' t5' t6' m4 FPK SOE MI4 ST4 HPR HA4.
      rewrite USP in ST4, HPR.
      cbn [ZHooksD.replayD].
      match goal with |- ImplA.implMDA ?R _ ?s ?Q0 ?ms0 =>
        change (ExecF.evtF psegsAUS R
                  (Q0 ((0, gz_reset_m g),
                       ZliftSKitP.zexit
                         (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' (DslZlibS.zt_errno (DState.d_t d))
                            [ZHooksD.ZF bm])
                         (DState.sd_blocks d (ZHooksD.blk_remove bm (DState.d_blocks d)))) s R) ms0)
      end.
      rewrite gzrw_zexit_blocksAU. fold d1.
      rewrite (ret_pc_even (AddrAUS.f_gzrewind + 484) ltac:(clear - RAV; lia) ltac:(vm_compute; reflexivity)).
       
      assert (K1 : GzLeafRebuildAU.gz_stw_keepA (bmapA (DState.d_blocks d1) LBL) p g m2 m3).
      { eapply (GzFreeRouteKitAU.gz_stw_keep_munchA m2 m3 _ p g (LB ++ LBL) lo (bv_unsigned sp) [(p, p + 120)]);
          [ exact MU1
          | constructor; [right; cbn [fst snd]; intros a Ha; unfold GzStateP.gz_state_w; clear - Ha; lia | constructor]
          | rewrite D4; exact (GzEntryKitAU.gz_in_heap_appA _ g LB LBL HIH)
          | exact HB | exact Hap1 | exact RV | exact HP0 | exact HPB | exact LOA ]. }
      assert (SZC : Z.of_nat (cells_size (GzRewindWalkAU.gzrw_mid_cellsAU g pa ma ia oa
                                             (if GzStateP.gz_next_live g then oa + gz_next g else nx)
                                             st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) = 248)
        by (unfold GzRewindWalkAU.gzrw_mid_cellsAU; cbn [cells_size csize]; clear; lia).
      assert (SZF : Z.of_nat (cells_size [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) = 64)
        by reflexivity.
      assert (KD : 0 <= 64 <= DSTK) by (clear - DG; lia).
      destruct (GzFreeRouteKitAU.gz_free_m3A AI sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA rt_cellsS
                  glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep HL1 L3 L4 L6
                  DSTK TICKS 64 L RNG RNG' st st' m2 m3 m4 d1 LB LBL FK ra sp tp fc lo B p g bm pm ma nm _ _
                  KD REP2 HIH1 PRE2 Hbne Hkm1 K1 SZC SZF Hc3 FR3 HA3 FPK HPR HA4)
        as (ELB & (ks & Hks' & Hksm & Hkaa & Hkz) & Hc4 & FR4 & BLK4 & FPA4 & FSTK4 & FIMG4 & PB).
      pose proof HPR as HPRl. pose proof HA4 as HA4l. rewrite ELB in HPRl, HA4l.
      assert (INBs' : In (GzCallAU.to_ablockS ks)
                         (GzCallAU.gz_blocksA LB (LibBlkMapA.lremA bm (DState.d_blocks d1) LBL) FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
            exact (LibBlkMapA.bmapA_In _ _ _ _ Hks')).
      assert (SZ4 : u8ro psegsAUS m4 (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31)).
      { destruct BLK4 as (_ & SZb & _). unfold shz0 in SZb.
        rewrite (nshz_248 p ltac:(clear - Hp; lia) AL) in SZb. unfold shadow_of in SZb. exact SZb. }
       
      eapply (GzRewindWalkAU.gzrw_from_freeAU RNG' _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                _ _ t0' t1' t2' a0' a1' a2'' a3'' a4'' a5' a6' a7' t3' t4' t5' t6' F fc m4 lo p g pa ma ia oa _ st0 jk hw
                ef rs fn ni no ao pad1 pad2 zr1 zr2 Hp P2x Hmode Hc4 MI4 ST4 FR4 LO64 LOA SPHI FSTK4 FIMG4 AL SZ4 RV
                FPA4 SEP64).
      intros a1f a2f m' MU3 WM3 MI' ST' Hc'. apply ExecF.evtF_done.
      assert (K3 : GzLeafRebuildAU.gz_stw_keepA (bmapA (DState.d_blocks d1) LBL) p g m4 m').
      { eapply (GzFreeRouteKitAU.gz_stw_keep_munchA m4 m' _ p g (LB ++ LBL) lo (bv_unsigned sp) [(p + 16, p + 148)]);
          [ exact MU3
          | constructor; [right; cbn [fst snd]; intros a Ha; unfold GzStateP.gz_state_w; clear - Ha; lia | constructor]
          | rewrite D4; exact (GzEntryKitAU.gz_in_heap_appA _ g LB LBL HIH)
          | exact HB | exact Hap1 | exact RV | exact HP0 | exact HPB | exact LOA ]. }
      assert (AK : forall b0, In b0 (gz_blks (gz_reset_m g)) -> b0 <> bm /\ In b0 (gz_blks g))
        by (intros b0 H0; exact (gzrw_reset_keptAU g bm sm b0 Em (proj1 HIH) H0)).
      assert (OWNK : forall b0, In b0 (GzStateBlkA.gz_ownedA (gz_reset_m g)) ->
                b0 <> bm /\ In b0 (GzStateBlkA.gz_ownedA g)).
      { intros b0 H0. destruct (gzrw_reset_blks_msgAU g bm sm Em) as (E1 & E2).
        unfold GzStateBlkA.gz_ownedA in H0 |- *. rewrite E2 in H0. rewrite E1. cbn [app tl] in H0 |- *.
        split.
        - apply (AK b0). rewrite E2. cbn [app]. right. exact H0.
        - destruct H0 as [H0|H0]; [left; exact H0|]. right.
          apply in_app_or in H0. apply in_or_app. destruct H0 as [H0|H0]; [left; exact H0 | right; right; exact H0]. }
      destruct (GzFreeRouteKitAU.gz_free_keepA AI L RNG RNG' st st' m2 m3 m4 m' d1 LB LBL FK (bv_unsigned sp - 64) p g
                  (gz_reset_m g) bm OWNK Q2 Q3 K1 WM1 HA3 HPRl HA4l PB K3 WM3) as (WK & KP).
       
      assert (WOK3 : GzCallAU.gz_wr_okA (GzCallAU.gz_blocksA LB (LibBlkMapA.lremA bm (DState.d_blocks d1) LBL) FK) lo
                       (bv_unsigned sp) [(p + 16, p + 148)]).
      { unfold GzCallAU.gz_wr_okA.
        apply Forall_cons; [cbn [fst snd]; right; exists ks; split; [exact INBs' | clear - Hkaa Hkz; lia]
                           | apply Forall_nil]. }
      pose proof (GzFreeRouteKitAU.gz_free_callpostA AI apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
                    sys_cellsA errno_addrA sys_fpA rt_cellsS glob_shzS atraces_okS aresv_okS
                    HL1 HL2 L3 W_AHEAP W_RAUXV W_SCHED W_SYS W_ERRNO W_RT W_GLOB W_STKSH W_APRES
                    K_RAUXV K_SCHED K_SYS K_ERRNO K_RT K_GLOB K_STKSH A_TRANS A_MONO A_DROP A_BRIDGE S_BLOCKS
                    DSTK TICKS 64 L RNG RNG' m2 m3 m4 m' st st' d1 LB LBL FK ra sp tp fc lo B
                    (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) [(p, p + 120)] [(p + 16, p + 148)]
                    bm pm ma nm KD PRE2 Hkm1) as POST2.
      specialize (POST2
        ltac:(intros a Ha; right; exists bm, (pm, ma, nm); split; [exact Hbin | split; [exact Hbne | split; [exact Hkm |
                cbn [LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd]; exact Ha]]])
        MU1 WM1 WOK1
        ltac:(constructor; [right; cbn [fst snd]; intros a Ha; left; clear - Ha; lia | constructor])
        HA3 FPK HPR HA4l MU3 WM3 WOK3
        ltac:(constructor; [right; cbn [fst snd]; intros a Ha; left; clear - Ha; lia | constructor])
        MI' ST').
      rewrite D4 in POST2.
      pose proof (GzDpostSeqAU.gz_call_post_transA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                    errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST
                    DSTK sp tp L RNG RNG RNG' LB LBL LBL (LibBlkMapA.lremA bm (DState.d_blocks d) LBL) FK
                    (fun _ : Z => False) (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) lo B m m2 m'
                    st st' d1 (DState.sd_blocks d1 (ZHooksD.blk_remove bm (DState.d_blocks d))) fc fc POST1 POST2)
        as POST12.
      pose proof (GzDpostMonoAU.gz_call_post_monoA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                    errno_addrA sys_fpA rt_cellsS glob_shzS A_MONO
                    DSTK sp tp L RNG LB LBL FK _ (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) lo m st'
                    (DState.sd_blocks d1 (ZHooksD.blk_remove bm (DState.d_blocks d))) m'
                    (LibBlkMapA.lremA bm (DState.d_blocks d) LBL) fc B RNG' POST12
                    ltac:(intros a [F0|Ha]; [destruct F0 | exact Ha])) as POST.
       
      assert (EBk : forall (dd : DSA) X, DState.d_blocks (DState.sd_blocks dd X) = X)
        by (intros dd X; destruct dd; reflexivity).
      assert (LEQ : forall b0, b0 <> bm ->
                bmapA (ZHooksD.blk_remove bm (DState.d_blocks d)) (LibBlkMapA.lremA bm (DState.d_blocks d) LBL) b0
                = bmapA (DState.d_blocks d) LBL b0)
        by (intros b0 Hne; exact (LibBlkMapA.bmapA_rem bm _ LBL b0 P3 Hne P2)).
      unfold RewindSpecAU.gz_seek_postA. cbv beta iota.
      exists t0', t1', t2', a1f, a2f, a3'', a4'', a5', a6', a7', t3', t4', t5', t6', F, fc, m',
             (LibBlkMapA.lremA bm (DState.d_blocks d) LBL).
      rewrite !EBk.
      split; [reflexivity|].
      split; [exact POST|].
      split.
      { pose proof (GzLeafRebuildAU.gzrestA_munch_fp gz_defrep gz_infrep m m2 _ p g pa ma ia oa FDH FIH Hrest Hap WM
                      (gzrw_keepAU m m2 m2 _ p g (LB ++ LBL) lo sp tp MU (munch_refl _ m2) X1 LOA LD80
                         (GzEntryKitAU.gz_in_heap_appA _ g LB LBL HIH) HB XSk XSp Hap RV HP0 HPB)) as Hrest2.
        rewrite <- D4 in Hrest2.
        eapply (GzLeafKeepAU.gzrepA_rebuild_dropK gz_defrep gz_infrep m2 m' _ _ p g (gz_reset_m g) pa 0 ia oa _ st0 jk
                 hw ef rs fn _ no ao pad1 pad2 zr1 zr2 FDK FIK REP2 (GzStateRebuildP.gz_same_blocks_reset g)).
        - intros b0 Hb0. rewrite D4. apply LEQ. destruct Hb0 as [E|H0].
          + subst b0. intros E. apply Hbne. symmetry. exact E.
          + exact (proj1 (OWNK b0 H0)).
        - exact (gzrestA_reset0 gz_defrep gz_infrep m2 _ p g pa ma ia oa Hrest2).
        - exact (GzStateRebuildP.gz_ranges_reset g Hrg).
        - exact Hbf.
        - exact Hmd.
        - exact LL1.
        - exact LL2.
        - exact LL3.
        - exact LL4.
        - exact WK.
        - exact KP.
        - exact Hc'. }
      split.
      { destruct HIH as (ND & HIN & HINJ). destruct (gzrw_reset_blks_msgAU g bm sm Em) as (E1 & E2).
        split; [rewrite E2; rewrite E1 in ND; exact (GzFreeListSAU.NoDup_mid_dropS _ _ _ _ ND)|].
        split.
        - intros b0 H0. destruct (AK b0 H0) as (Hne & Hin0). destruct (HIN b0 Hin0) as (k & Hk & _).
          exists k. split; [rewrite (LEQ b0 Hne); exact Hk|].
          apply (LibBlkMapA.bmapA_In (ZHooksD.blk_remove bm (DState.d_blocks d)) _ b0). rewrite (LEQ b0 Hne). exact Hk.
        - intros b1 b2 k1 k2 H1 H2 Hk1 Hk2 Ef. destruct (AK b1 H1) as (N1 & I1). destruct (AK b2 H2) as (N2 & I2).
          rewrite (LEQ b1 N1) in Hk1. rewrite (LEQ b2 N2) in Hk2. exact (HINJ b1 b2 k1 k2 I1 I2 Hk1 Hk2 Ef). }
      split.
      { intros x e k H1 H2 Hk. rewrite EBk in H2.
        destruct (N.eq_dec x bm) as [E|Hne].
        - subst x. rewrite (ClearNativeAU.blk_lookup_remove_noneA bm _ P3) in H2. discriminate H2.
        - apply (LibBlkMapA.bmapA_In (ZHooksD.blk_remove bm (DState.d_blocks d)) _ x). rewrite (LEQ x Hne). exact Hk. }
      split; [intros _; apply GzSeekM.gz_rhinv_reset_m; exact (Hrd Hmode)|].
      intros Hw. exfalso. unfold gz_reset_m in Hw. rewrite Hmode in Hw. cbv zeta in Hw. cbn [gz_mode] in Hw.
      unfold GZ_READ, GZ_WRITE in Hw. clear - Hw. lia.
  Qed.

   
   
   
  Theorem gzrewind_spec_sAU :
    @RewindSpecAU.gzrewind_spec_sAU_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA LOCPS rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep DSTK.
  Proof.
    unfold RewindSpecAU.gzrewind_spec_sAU_stmt, RewindSpecAU.gzrewind_zA.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B PIN PRE.
    destruct (GzSeekM.gzrewind_ok g) eqn:HOK.
    2: { exact (gzrewind_refuse_routeAU L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                  s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g lo B HOK PRE). }
    destruct (SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g)
                (gz_start g) SysState.SEEK_SET) as [[r e'] s'] eqn:HLS.
    destruct (Z.eq_dec r (-1)) as [Er|Er].
    - subst r.
      exact (gzrewind_lsfail_routeAU L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g lo B e' s' HOK HLS PRE).
    - destruct (sys_lseek_ok_any_eA _ _ (DslZlibS.zt_errno (DState.d_t d)) _ _ _ _ _ _ HLS Er) as (HLS' & Ee).
      destruct (gz_msg g) as [|bm sm] eqn:Em.
      + exact (gzrewind_ok_nomsg_routeAU L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g lo B r s' HOK HLS' Er Em PRE).
      + exact (gzrewind_ok_msg_routeAU L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g lo B r s' bm sm HOK HLS' Er Em PIN PRE).
  Qed.
End GzRewindPfAU.
