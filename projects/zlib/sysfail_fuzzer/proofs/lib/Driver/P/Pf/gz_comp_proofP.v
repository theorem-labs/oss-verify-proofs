(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate gz_comp_proofP to the zlib scripted driver library. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem RunConst FP Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzStateS GzWrite_m GzErrorS GzRunFacts
  GzWriteRun StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg GzWriteS GzOpenS TrampSysStmt TrampSysStmtS
  StrErrorStmt GzCallP GzStateP GzDpostSeqP ZliftSKitP GzDeflCallS GzBmapLawsP GzStrKeptRoP GzRheapGapP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP GzCompWalkP.
Import ListNotations.
Open Scope Z_scope.

Module GW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteS.
Module GO := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzOpenS.
Module TS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.
Module SE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.StrErrorStmt.
Module AP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.
Module DI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.
Module GD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzDeflCallS.
Module GC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.
Module GSP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.
Module GS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.
Module WM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWrite_m.
Module ZH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.
Module ZK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZliftSKitP.
Module WR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.
Module KIT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzWalkKitP.
Module CW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
Module FR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.
Module LM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunCPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunPf GzWritePf GzRunS GzWokC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRdiSymLoU.
Module CRC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunCPf.
Module DRA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.
Module SCP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SysCellsP.



Ltac zarith_hyp T :=
  lazymatch T with
  | Z.le _ _ => idtac | Z.lt _ _ => idtac | Z.ge _ _ => idtac | Z.gt _ _ => idtac
  | @eq Z _ _ => idtac | @eq nat _ _ => idtac | @eq N _ _ => idtac
  | le _ _ => idtac | lt _ _ => idtac
  | and _ _ => idtac | or _ _ => idtac | not _ => idtac
  end.
Ltac zis_prop T := let s := type of T in constr_eq s Prop.
Ltac zclean := repeat match goal with H : ?T |- _ => zis_prop T; assert_fails (zarith_hyp T); clear H end.


Ltac zatom T :=
  lazymatch T with
  | Z.le _ _ => idtac | Z.lt _ _ => idtac | Z.ge _ _ => idtac | Z.gt _ _ => idtac
  | @eq Z _ _ => idtac | @eq nat _ _ => idtac | le _ _ => idtac | lt _ _ => idtac
  | and ?A ?B => zatom A; zatom B
  end.
Ltac zplain T :=
  lazymatch T with
  | context [Z.to_nat _] => fail | context [Z.min _ _] => fail | context [Z.max _ _] => fail
  | context [Z.modulo _ _] => fail | context [Z.div _ _] => fail
  | _ => idtac
  end.
Ltac zclean_strict :=
  repeat match goal with H : ?T |- _ => zis_prop T; assert_fails (zatom T; zplain T); clear H end.
Ltac zlia := first [zclean_strict; lia | zclean; lia].
 
Ltac zlits := try change (Z.of_nat 8) with 8 in *; try change (Z.of_nat 38) with 38 in *;
  try change (Z.of_nat 39) with 39 in *; try change (Z.of_nat 47) with 47 in *.

 
Lemma wr_direct_step : forall (f : nat) (g : GS.gzst) (ext : list Z) (gh : ZH.zgS),
  GS.gz_avail_in g <> 0 ->
  WM.wr_direct (ZH.hooksS ZHooksD.G0) (S f) g ext gh =
    (let bs := WM.zfirst (Z.min (GS.gz_avail_in g) WM.WMAX) (WM.in_src g ext) in
     let '(r, e', s') := SysState.sys_write (ZH.gs_sys gh) 0 (GS.gz_fd g) bs (Prelim.zlength bs) false in
     let gh1 := ZH.gs_with gh (ZH.gs_tick gh) s' e' (ZH.gs_log gh) in
     if r <? 0 then Prog.MRet ((false, GS.gz_set_again 0 g, ext), gh1)
     else let '(g2, ext2) := WM.in_adv (GS.gz_set_again 0 g) ext r in
          WM.wr_direct (ZH.hooksS ZHooksD.G0) f g2 ext2 gh1).
Proof.
  intros f g ext gh Hav. cbn [WM.wr_direct].
  replace (GS.gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hav).
  unfold WM.write0. cbn -[WM.in_adv WM.wr_direct WM.in_src WM.zfirst SysState.sys_write Prelim.zlength].
  unfold ZH.sys_step. cbn -[WM.in_adv WM.wr_direct WM.in_src WM.zfirst SysState.sys_write Prelim.zlength].
  destruct (SysState.sys_write (ZH.gs_sys gh) 0 _ _ _ _) as [[r e'] s'].
  cbn [Prog.mbind fst snd ZIface.sret ZIface.sbind]. unfold ZH.gs_with. cbn [ZH.gs_tick ZH.gs_log ZH.gs_sched32 ZH.gs_cfg].
  destruct (r <? 0); [reflexivity|]. destruct (WM.in_adv (GS.gz_set_again 0 g) ext r). reflexivity.
Qed.



Definition wnx (g : GS.gzst) : Z := GS.gz_next g.
Definition wno (g : GS.gzst) : Z := WM.ptr_off (GS.gz_next_out g).
Definition wsrc (g : GS.gzst) : list Z := WM.zfirst (wno g - wnx g) (WM.zskip (wnx g) (WM.buf_bytes (GS.gz_out g))).
Lemma wr_out_step : forall (f : nat) (g : GS.gzst) (gh : ZH.zgS),
  wnx g < wno g ->
  WM.wr_out (ZH.hooksS ZHooksD.G0) (S f) g gh =
    (let bs := WM.zfirst (Z.min (wno g - wnx g) WM.WMAX) (wsrc g) in
     let '(r, e', s') := SysState.sys_write (ZH.gs_sys gh) 0 (GS.gz_fd g) bs (Prelim.zlength bs) false in
     let gh1 := ZH.gs_with gh (ZH.gs_tick gh) s' e' (ZH.gs_log gh) in
     if r <? 0 then Prog.MRet ((false, GS.gz_set_again 0 g), gh1)
     else WM.wr_out (ZH.hooksS ZHooksD.G0) f (GS.gz_set_next (wnx g + r) (GS.gz_set_again 0 g)) gh1).
Proof.
  intros f g gh Hlt.
  assert (BS : WM.zfirst (Z.min (wno g - wnx g) WM.WMAX) (wsrc g)
               = WM.zfirst (Z.min (wno g - wnx g) WM.WMAX) (WM.zskip (wnx g) (WM.buf_bytes (GS.gz_out g)))).
  { unfold wsrc, WM.zfirst. rewrite firstn_firstn. f_equal. lia. }
  rewrite BS. unfold wnx, wno in *. cbn [WM.wr_out].
  replace (GS.gz_next g <? WM.ptr_off (GS.gz_next_out g)) with true by (symmetry; apply Z.ltb_lt; exact Hlt).
  unfold WM.write0. cbn -[WM.wr_out WM.zskip WM.zfirst WM.buf_bytes WM.ptr_off SysState.sys_write Prelim.zlength].
  unfold ZH.sys_step. cbn -[WM.wr_out WM.zskip WM.zfirst WM.buf_bytes WM.ptr_off SysState.sys_write Prelim.zlength].
  destruct (SysState.sys_write (ZH.gs_sys gh) 0 _ _ _ _) as [[r e'] s'].
  cbn [Prog.mbind fst snd ZIface.sret ZIface.sbind]. unfold ZH.gs_with. cbn [ZH.gs_tick ZH.gs_log ZH.gs_sched32 ZH.gs_cfg].
  destruct (r <? 0); reflexivity.
Qed.



Fixpoint comp_fl_endsx (flush : Z) (fuel : nat) (g : GS.gzst) (ext : list Z) : bool :=
  match fuel with
  | O => false
  | S f =>
      let g := if GS.gz_avail_out g =? 0
               then GS.gz_set_next 0 (GS.gz_set_next_out (GS.GpBuf 0) (GS.gz_set_avail_out (GS.gz_size g) g)) else g in
      let '(g', ext', rc, made) := WM.defl_step g ext flush in
      if (rc =? WM.ZW_STREAM_ERROR) || (made =? 0) then true else comp_fl_endsx flush f g' ext'
  end.

 
Lemma defl_step_na : forall (g : GS.gzst) (ext : list Z) (fl x y : Z),
  WM.defl_step (GS.gz_set_next x (GS.gz_set_again y g)) ext fl =
  (let '(g2, e, rc, mk) := WM.defl_step g ext fl in (GS.gz_set_next x (GS.gz_set_again y g2), e, rc, mk)).
Proof.
  intros g ext fl x y. destruct g.
  unfold WM.defl_step, WM.in_src, WM.in_adv.
  cbn [GS.gz_strm GS.gz_set_next GS.gz_set_again GS.gz_next_in GS.gz_avail_in GS.gz_in GS.gz_avail_out GS.gz_out
       GS.gz_next_out GS.gz_set_avail_in GS.gz_set_next_in].
  match goal with |- context [match ?s with GS.GzDef _ _ => _ | _ => _ end] => destruct s end; try reflexivity.
  match goal with |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm ?h ?d ?c ?f] =>
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm h d c f) end.
  reflexivity.
Qed.

 
Lemma comp_outside_app : forall (W1 W2 : list FR.ivl) (x : Z), FR.outside W1 x -> FR.outside W2 x -> FR.outside (W1 ++ W2) x.
Proof.
  induction W1 as [|[lo hi] W1 IH]; intros W2 x H1 H2; [exact H2|].
  cbn [app FR.outside] in *. destruct H1 as [N H1]. split; [exact N| exact (IH W2 x H1 H2)].
Qed.
Lemma comp_outside_blk_ivls : forall (L : N -> option block) (ids : list N) (x : Z),
  (forall d kd, In d ids -> L d = Some kd -> ~ (blk_addr kd <= x < blk_addr kd + blk_size kd)) ->
  FR.outside (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.blk_ivls L ids) x.
Proof.
  intros L ids x H. induction ids as [|d ids IH]; [exact I|].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.blk_ivls in *. cbn [flat_map].
  apply comp_outside_app.
  - destruct (L d) as [kd|] eqn:Ld; cbn [FR.outside]; [split; [exact (H d kd (or_introl eq_refl) Ld)| exact I]| exact I].
  - apply IH. intros d' kd' Hd' Ld'. exact (H d' kd' (or_intror Hd') Ld').
Qed.
 
Lemma comp_disj_app : forall (W1 W2 : list FR.ivl) (a n : Z),
  FR.disjoint_from (W1 ++ W2) a n <-> FR.disjoint_from W1 a n /\ FR.disjoint_from W2 a n.
Proof.
  induction W1 as [|[lo hi] W1 IH]; intros W2 a n; cbn [app FR.disjoint_from]; [tauto|].
  rewrite IH. tauto.
Qed.
Lemma comp_disj_drop_mid : forall (W1 : list FR.ivl) (x : FR.ivl) (W2 : list FR.ivl) (a n : Z),
  FR.disjoint_from (W1 ++ x :: W2) a n -> FR.disjoint_from (W1 ++ W2) a n.
Proof.
  intros W1 x W2 a n H. apply comp_disj_app in H. destruct H as (H1 & H2). apply comp_disj_app.
  split; [exact H1|]. destruct x as [lo hi]. cbn [FR.disjoint_from] in H2. exact (proj2 H2).
Qed.

 
Lemma comp_zcall_ok : forall (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (inp : list Z) (ao : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv z ds -> 0 <= ao < 2^32 ->
  (length inp < 2^32)%nat -> Forall (fun b => 0 <= b < 256) inp ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.RefDeflateRel.zcall_ok (ZIface.mkZCall inp ao z).
Proof.
  intros z ds inp ao (_ & _ & (AD & _) & (TI & TO & DT) & _) AO LI BI.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.RefDeflateRel.zcall_ok. cbn [ZIface.zc_strm ZIface.zc_avail_out ZIface.zc_input].
  split; [lia|]. split; [lia|]. split; [| exact BI].
  unfold ZIface.zlength. lia.
Qed.

 
Lemma comp_splice_len : forall (l src : list Z) (off : Z), 0 <= off -> off + WM.zlen src <= WM.zlen l ->
  WM.zlen (WM.splice l off src) = WM.zlen l.
Proof.
  intros l src off H0 H1. unfold WM.splice, WM.zfirst, WM.zskip, WM.zlen in *.
  rewrite !length_app, length_firstn, length_skipn. lia.
Qed.
 
Definition comp_winv (g : GS.gzst) (ext : list Z) : Prop :=
  GS.gz_mode g = GS.GZ_WRITE /\ GS.gz_size g <> 0 /\ GS.gz_size g = GS.gz_want g /\ GS.gz_direct g = 0
  /\ 2 * GS.gz_want g <= 8388640
  /\ (exists z ds, GS.gz_strm g = GS.GzDef z ds /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv z ds
        /\ DeflateState.ds_gzhead ds = 0
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck ds = false)
  /\ (exists b os q, GS.gz_out g = Some (b, os) /\ WM.zlen os = GS.gz_size g /\ Forall (fun x => 0 <= x < 256) os
        /\ GS.gz_next_out g = GS.GpBuf q /\ 0 <= GS.gz_next g <= q /\ q <= GS.gz_size g
        /\ GS.gz_avail_out g = GS.gz_size g - q)
  /\ (exists bi bsi, GS.gz_in g = Some (bi, bsi) /\ WM.zlen bsi = 2 * GS.gz_want g
        /\ Forall (fun x => 0 <= x < 256) bsi /\ 0 <= GS.gz_avail_in g < 2^31
        /\ ((exists qi, GS.gz_next_in g = GS.GpBuf qi /\ 0 <= qi /\ qi + GS.gz_avail_in g <= 2 * GS.gz_want g)
            \/ ((exists a, GS.gz_next_in g = GS.GpAt a) /\ Forall (fun x => 0 <= x < 256) ext)))
  /\ length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g).



Definition comp_nik (g : GS.gzst) (ia qi : Z) : Prop :=
  (GS.gz_next_in g = GS.GpBuf qi /\ 0 <= qi)
  \/ (GS.gz_next_in g = GS.GpAt 0 /\ GS.gz_avail_in g = 0 /\ ia + qi = 0).

 
Lemma comp_winv_na : forall g ext x y, comp_winv g ext ->
  (forall b os q, GS.gz_out g = Some (b, os) -> GS.gz_next_out g = GS.GpBuf q -> GS.gz_next g <= x <= q) ->
  comp_winv (GS.gz_set_next x (GS.gz_set_again y g)) ext.
Proof.
  intros g ext x y (MD & SZ & SW & DR & W2 & STRM & (b & os & q & EO & LO & BO & EQ & NX & QS & AO) & INB & LBS) HX.
  pose proof (HX b os q EO EQ) as Hx.
  split; [exact MD|]. split; [exact SZ|]. split; [exact SW|]. split; [exact DR|]. split; [exact W2|].
  split; [exact STRM|]. split; [| split; [exact INB| exact LBS]].
  exists b, os, q. cbn [GS.gz_out GS.gz_set_next GS.gz_set_again GS.gz_next_out GS.gz_next GS.gz_avail_out GS.gz_size].
  repeat split; try assumption; lia.
Qed.

 
Lemma comp_winv_reset : forall g ext, comp_winv g ext ->
  comp_winv (GS.gz_set_next 0 (GS.gz_set_next_out (GS.GpBuf 0) (GS.gz_set_avail_out (GS.gz_size g) g))) ext.
Proof.
  intros g ext (MD & SZ & SW & DR & W2 & STRM & (b & os & q & EO & LO & BO & EQ & NX & QS & AO) & INB & LBS).
  split; [exact MD|]. split; [exact SZ|]. split; [exact SW|]. split; [exact DR|]. split; [exact W2|].
  split; [exact STRM|]. split; [| split; [exact INB| exact LBS]].
  exists b, os, 0. cbn [GS.gz_out GS.gz_set_next GS.gz_set_next_out GS.gz_set_avail_out GS.gz_next_out GS.gz_next
                        GS.gz_avail_out GS.gz_size].
  repeat split; try assumption; lia.
Qed.

 
Lemma comp_winv_wokc : forall (g : GS.gzst) (q : Z), WR.gz_wokwc g -> GS.gz_size g <> 0 -> GS.gz_direct g = 0 ->
  (GS.gz_next_in g = GS.GpBuf q \/ (GS.gz_next_in g = GS.GpAt 0 /\ GS.gz_avail_in g = 0 /\ q = 0)) -> comp_winv g [].
Proof.
  intros g q (WK & WX) SZ DR [NIQ|(NIQ & A0 & Q0)].
  2: { pose proof WK as (MDW & W2 & W8 & _ & _ & _ & _ & _ & _ & SN).
       destruct (SN SZ) as (SZW & (bi & bsi & GIN & LBI & BLI) & _ & _ & DR0C).
       destruct (DR0C DR) as (b & os & z & ds & qo & EO & LO & BO & ES & GZH & _ & _ & _ & EQ & NX0 & NXQ & QS & AO).
       pose proof WX as (_ & WXS & _).
       destruct (WXS z ds ES) as (CK & WXR).
       assert (DINV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv z ds).
       { repeat match type of WXR with _ /\ _ => destruct WXR as (_ & WXR) end. exact WXR. }
       split; [exact MDW|]. split; [exact SZ|]. split; [exact SZW|]. split; [exact DR|]. split; [exact W8|].
       split; [exists z, ds; split; [exact ES| split; [exact DINV| split; [exact GZH| exact CK]]]|].
       split.
       { exists b, os, qo. split; [exact EO|]. split; [rewrite SZW; exact LO|]. split; [exact BO|]. split; [exact EQ|].
         split; [split; [exact NX0| exact NXQ]|]. split; [exact QS| exact AO]. }
       split.
       { exists bi, bsi. split; [exact GIN|]. split; [exact LBI|]. split; [exact BLI|].
         split; [rewrite A0; clear; lia|]. right. split; [exists 0; exact NIQ| constructor]. }
       unfold WM.in_src. rewrite NIQ, A0. reflexivity. }
  pose proof WK as (MDW & W2 & W8 & _ & _ & _ & _ & _ & _ & SN).
  destruct (SN SZ) as (SZW & (bi & bsi & GIN & LBI & BLI) & NIC & _ & DR0C).
  destruct (DR0C DR) as (b & os & z & ds & qo & EO & LO & BO & ES & GZH & _ & _ & _ & EQ & NX0 & NXQ & QS & AO).
  pose proof WX as (_ & WXS & _).
  destruct (WXS z ds ES) as (CK & WXR).
  assert (DINV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv z ds).
  { repeat match type of WXR with _ /\ _ => destruct WXR as (_ & WXR) end. exact WXR. }
  assert (QB : 0 <= q /\ 0 <= GS.gz_avail_in g /\ q + GS.gz_avail_in g <= 2 * GS.gz_want g).
  { destruct NIC as [(a & Ha)|[(A0 & q' & Hq & Q0)|(q' & Hq & Q0 & AP & QB)]].
    - rewrite NIQ in Ha. discriminate Ha.
    - rewrite NIQ in Hq. injection Hq as <-. clear - A0 Q0. lia.
    - rewrite NIQ in Hq. injection Hq as <-. clear - Q0 AP QB. lia. }
  split; [exact MDW|]. split; [exact SZ|]. split; [exact SZW|]. split; [exact DR|]. split; [exact W8|].
  split; [exists z, ds; split; [exact ES| split; [exact DINV| split; [exact GZH| exact CK]]]|].
  split.
  { exists b, os, qo. split; [exact EO|]. split; [rewrite SZW; exact LO|]. split; [exact BO|]. split; [exact EQ|].
    split; [split; [exact NX0| exact NXQ]|]. split; [exact QS| exact AO]. }
  split.
  { exists bi, bsi. split; [exact GIN|]. split; [exact LBI|]. split; [exact BLI|].
    split; [clear - QB W8; lia|]. left. exists q. split; [exact NIQ|]. clear - QB; lia. }
  unfold WM.in_src. rewrite NIQ, GIN. cbn [WM.buf_bytes]. unfold WM.zfirst, WM.zskip.
  rewrite length_firstn, length_skipn. unfold WM.zlen in LBI. clear - LBI QB. lia.
Qed.



Lemma comp_winv_wokc2 : forall (g : GS.gzst) (ext : list Z), WR.gz_wokwc g -> GS.gz_size g <> 0 -> GS.gz_direct g = 0 ->
  0 <= GS.gz_avail_in g ->
  (forall a, GS.gz_next_in g = GS.GpAt a -> 0 < GS.gz_avail_in g ->
     Forall (fun x => 0 <= x < 256) ext /\ GS.gz_avail_in g <= Z.of_nat (length ext) /\ GS.gz_avail_in g < 2^31) ->
  ((forall a, GS.gz_next_in g <> GS.GpAt a) \/ GS.gz_avail_in g = 0 -> ext = []) ->
  comp_winv g ext.
Proof.
  intros g ext WKC SZ DR AV0 HA EX.
  assert (NQx : exists v, GS.gz_next_in g = v) by (eexists; reflexivity).
  destruct NQx as (v & NQ). destruct v as [q|a].
  - assert (E : ext = []) by (apply EX; left; intros a' H; rewrite NQ in H; discriminate H). subst ext.
    exact (comp_winv_wokc g q WKC SZ DR (or_introl NQ)).
  - pose proof WKC as (WK & WX).
    pose proof WK as (MDW & W2 & W8 & _ & _ & _ & _ & _ & _ & SN).
    destruct (SN SZ) as (SZW & (bi & bsi & GIN & LBI & BLI) & _ & _ & DR0C).
    destruct (DR0C DR) as (b & os & z & ds & qo & EO & LO & BO & ES & GZH & _ & _ & _ & EQ & NX0 & NXQ & QS & AO).
    pose proof WX as (_ & WXS & _).
    destruct (WXS z ds ES) as (CK & WXR).
    assert (DINV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv z ds).
    { repeat match type of WXR with _ /\ _ => destruct WXR as (_ & WXR) end. exact WXR. }
    assert (IN : Forall (fun x => 0 <= x < 256) ext /\ GS.gz_avail_in g < 2^31
                 /\ length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g)).
    { destruct (Z.eq_dec (GS.gz_avail_in g) 0) as [A0|AN].
      - rewrite (EX (or_intror A0)). split; [constructor|]. split; [lia|].
        unfold WM.in_src. rewrite NQ, A0. reflexivity.
      - destruct (HA a NQ ltac:(lia)) as (BE & AL & AT).
        split; [exact BE|]. split; [exact AT|].
        unfold WM.in_src. rewrite NQ. cbv beta iota. unfold WM.zfirst. rewrite length_firstn. lia. }
    destruct IN as (BE & AT & LN).
    split; [exact MDW|]. split; [exact SZ|]. split; [exact SZW|]. split; [exact DR|]. split; [exact W8|].
    split; [exists z, ds; split; [exact ES| split; [exact DINV| split; [exact GZH| exact CK]]]|].
    split.
    { exists b, os, qo. split; [exact EO|]. split; [rewrite SZW; exact LO|]. split; [exact BO|]. split; [exact EQ|].
      split; [split; [exact NX0| exact NXQ]|]. split; [exact QS| exact AO]. }
    split.
    { exists bi, bsi. split; [exact GIN|]. split; [exact LBI|]. split; [exact BLI|].
      split; [lia|]. right. split; [exists a; exact NQ| exact BE]. }
    exact LN.
Qed.

 
Definition comp_g0 (g : GS.gzst) : GS.gzst :=
  if GS.gz_reset g =? 0 then g else GS.gz_set_reset 0 (WM.reset_strm g).
Lemma comp_g0_0 : forall g, GS.gz_reset g = 0 -> comp_g0 g = g.
Proof. intros g H. unfold comp_g0. rewrite H. reflexivity. Qed.
Lemma comp_g0_rst : forall g z ds ds' zr, GS.gz_reset g <> 0 -> GS.gz_strm g = GS.GzDef z ds ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.deflateReset14_m ds (ZIface.mkZCall [] 0 z) = (ds', zr) ->
  comp_g0 g = GS.gz_set_reset 0 (GS.gz_set_strm (GS.GzDef (ZIface.zr_strm zr) ds') g).
Proof.
  intros g z ds ds' zr RN ES DG. unfold comp_g0, WM.reset_strm.
  replace (GS.gz_reset g =? 0) with false by (symmetry; apply Z.eqb_neq; exact RN).
  rewrite ES. cbv beta iota. rewrite DG. reflexivity.
Qed.
 
Lemma comp_winv_strm : forall g ext z ds z' ds',
  comp_winv g ext -> GS.gz_strm g = GS.GzDef z ds ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv z' ds' -> DeflateState.ds_gzhead ds' = 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck ds' = false ->
  comp_winv (GS.gz_set_reset 0 (GS.gz_set_strm (GS.GzDef z' ds') g)) ext.
Proof.
  intros g ext z ds z' ds' (MD & SZ & SW & DR & W2 & STRM & OUT & INB & LBS) ES DV GH CK.
  split; [exact MD|]. split; [exact SZ|]. split; [exact SW|]. split; [exact DR|]. split; [exact W2|].
  split; [exists z', ds'; split; [reflexivity| split; [exact DV| split; [exact GH| exact CK]]]|].
  split; [exact OUT|]. split; [exact INB| exact LBS].
Qed.
 
Lemma comp_blks_strm : forall g z ds z' ds', GS.gz_strm g = GS.GzDef z ds -> GS.gz_def_blks ds' = GS.gz_def_blks ds ->
  GS.gz_blks (GS.gz_set_strm (GS.GzDef z' ds') g) = GS.gz_blks g.
Proof.
  intros g z ds z' ds' ES BL. unfold GS.gz_blks.
  change (GS.gz_strm_blks (GS.gz_strm (GS.gz_set_strm (GS.GzDef z' ds') g))) with (GS.gz_def_blks ds').
  rewrite ES, BL. reflexivity.
Qed.

 
Definition dl_need (g : GS.gzst) (fl rt : Z) : bool :=
  (GS.gz_avail_out g =? 0) || (negb (fl =? WM.ZW_NO_FLUSH) && (negb (fl =? WM.ZW_FINISH) || (rt =? WM.ZW_STREAM_END))).
 
Definition comp_g2 (g : GS.gzst) : GS.gzst :=
  if GS.gz_avail_out g =? 0
  then GS.gz_set_next 0 (GS.gz_set_next_out (GS.GpBuf 0) (GS.gz_set_avail_out (GS.gz_size g) g)) else g.
Definition dl_defl (f : nat) (g : GS.gzst) (ext : list Z) (fl : Z) (gh : ZH.zgS)
  : Prog.M ((WM.cout * GS.gzst * list Z) * ZH.zgS) :=
  let '(g3, ext3, rc, made) := WM.defl_step (comp_g2 g) ext fl in
  if rc =? WM.ZW_STREAM_ERROR then Prog.MRet ((WM.CoCorrupt, g3, ext3), gh)
  else if made =? 0 then Prog.MRet ((WM.CoOk, g3, ext3), gh)
  else WM.dloop (ZH.hooksS ZHooksD.G0) f g3 ext3 fl rc gh.
Lemma dloop_nowr : forall (f : nat) (g : GS.gzst) (ext : list Z) (fl rt : Z) (gh : ZH.zgS),
  dl_need g fl rt = false -> WM.dloop (ZH.hooksS ZHooksD.G0) (S f) g ext fl rt gh = dl_defl f g ext fl gh.
Proof.
  intros f g ext fl rt gh N. unfold dl_need in N. cbn [WM.dloop]. rewrite N.
  unfold dl_defl, comp_g2, ZIface.sbind, ZIface.sret. cbn [Prog.mbind fst snd negb].
  match goal with |- context [WM.defl_step ?h ext fl] => destruct (WM.defl_step h ext fl) as [[[g3 e3] rc] made] end.
  destruct (rc =? WM.ZW_STREAM_ERROR); [reflexivity|]. destruct (made =? 0); reflexivity.
Qed.
Lemma dloop_wr : forall (f : nat) (g : GS.gzst) (ext : list Z) (fl rt : Z) (gh : ZH.zgS) (ok : bool) (g1 : GS.gzst)
    (gh1 : ZH.zgS),
  dl_need g fl rt = true ->
  WM.wr_out (ZH.hooksS ZHooksD.G0) (S (Z.to_nat (wno g - wnx g))) g gh = Prog.MRet ((ok, g1), gh1) ->
  WM.dloop (ZH.hooksS ZHooksD.G0) (S f) g ext fl rt gh =
  (if ok then dl_defl f g1 ext fl gh1 else Prog.MRet ((WM.CoWrite rt, g1, ext), gh1)).
Proof.
  intros f g ext fl rt gh ok g1 gh1 N W. unfold dl_need in N. unfold wno, wnx in W. cbn [WM.dloop]. rewrite N.
  unfold ZIface.sbind. cbv beta iota. rewrite W. cbn [Prog.mbind fst snd].
  destruct ok; [| unfold ZIface.sret; reflexivity].
  unfold dl_defl, comp_g2, ZIface.sret. cbn [negb].
  match goal with |- context [WM.defl_step ?h ext fl] => destruct (WM.defl_step h ext fl) as [[[g3 e3] rc] made] end.
  destruct (rc =? WM.ZW_STREAM_ERROR); [reflexivity|]. destruct (made =? 0); reflexivity.
Qed.

 
Lemma comp_g2_eqs : forall g : GS.gzst,
  GS.gz_strm (comp_g2 g) = GS.gz_strm g /\ GS.gz_out (comp_g2 g) = GS.gz_out g
  /\ GS.gz_next_in (comp_g2 g) = GS.gz_next_in g /\ GS.gz_in (comp_g2 g) = GS.gz_in g
  /\ GS.gz_avail_in (comp_g2 g) = GS.gz_avail_in g /\ GS.gz_size (comp_g2 g) = GS.gz_size g
  /\ GS.gz_mode (comp_g2 g) = GS.gz_mode g /\ GS.gz_direct (comp_g2 g) = GS.gz_direct g
  /\ GS.gz_blks (comp_g2 g) = GS.gz_blks g.
Proof. intros g. unfold comp_g2. destruct (GS.gz_avail_out g =? 0); repeat split; reflexivity. Qed.
Lemma comp_g2_nout : forall (g : GS.gzst) (q : Z), GS.gz_next_out g = GS.GpBuf q ->
  GS.gz_next_out (comp_g2 g) = GS.GpBuf (if GS.gz_avail_out g =? 0 then 0 else q).
Proof. intros g q E. unfold comp_g2. destruct (GS.gz_avail_out g =? 0); [reflexivity| exact E]. Qed.
Lemma comp_g2_ao : forall g : GS.gzst,
  GS.gz_avail_out (comp_g2 g) = (if GS.gz_avail_out g =? 0 then GS.gz_size g else GS.gz_avail_out g).
Proof. intros g. unfold comp_g2. destruct (GS.gz_avail_out g =? 0); reflexivity. Qed.
Lemma comp_g2_nx : forall g : GS.gzst, GS.gz_next (comp_g2 g) = (if GS.gz_avail_out g =? 0 then 0 else GS.gz_next g).
Proof. intros g. unfold comp_g2. destruct (GS.gz_avail_out g =? 0); reflexivity. Qed.
Lemma comp_g2_winv : forall (g : GS.gzst) (ext : list Z), comp_winv g ext -> comp_winv (comp_g2 g) ext.
Proof. intros g ext W. unfold comp_g2. destruct (GS.gz_avail_out g =? 0); [apply comp_winv_reset|]; exact W. Qed.



Definition comp_dupd (g : GS.gzst) (z' : ZIface.zstrm) (ds' : DeflateState.deflate_state) (o : list Z) (c : Z)
  : GS.gzst :=
  let no := WM.ptr_off (GS.gz_next_out g) in
  let g1 := fst (WM.in_adv g [] c) in
  GS.gz_set_strm (GS.GzDef z' ds')
    (GS.gz_set_out (WM.buf_set (GS.gz_out g1) (WM.splice (WM.buf_bytes (GS.gz_out g1)) no o))
       (GS.gz_set_next_out (GS.GpBuf (no + WM.zlen o)) (GS.gz_set_avail_out (GS.gz_avail_out g1 - WM.zlen o) g1))).

 
Lemma defl_step_dupd : forall (g : GS.gzst) (ext : list Z) (fl : Z) (z : ZIface.zstrm) (ds : DeflateState.deflate_state),
  GS.gz_strm g = GS.GzDef z ds ->
  WM.defl_step g ext fl =
  (let '(ds', zr) := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header_zero ds
                       (ZIface.mkZCall (WM.in_src g ext) (GS.gz_avail_out g) z) fl in
   (comp_dupd g (ZIface.zr_strm zr) ds' (ZIface.zr_output zr) (ZIface.zr_consumed zr),
    snd (WM.in_adv g ext (ZIface.zr_consumed zr)), ZIface.zr_rc zr, WM.zlen (ZIface.zr_output zr))).
Proof.
  intros g ext fl z ds ES. unfold WM.defl_step. rewrite ES.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm _ _ _ _) as [ds' zr].
  unfold comp_dupd, WM.in_adv. reflexivity.
Qed.

 
Lemma in_adv_gpbuf : forall g ext q k, GS.gz_next_in g = GS.GpBuf q ->
  fst (WM.in_adv g ext k) = GS.gz_set_avail_in (GS.gz_avail_in g - k) (GS.gz_set_next_in (GS.GpBuf (q + k)) g).
Proof. intros g ext q k E. destruct g. cbn in *. subst. reflexivity. Qed.
 
Lemma in_adv_fst : forall g ext k,
  fst (WM.in_adv g ext k)
  = GS.gz_set_avail_in (GS.gz_avail_in g - k) (GS.gz_set_next_in (WM.ptr_add (GS.gz_next_in g) k) g).
Proof. reflexivity. Qed.
 
Lemma comp_dupd_next_in : forall g z' ds' o c,
  GS.gz_next_in (comp_dupd g z' ds' o c) = WM.ptr_add (GS.gz_next_in g) c.
Proof. reflexivity. Qed.
Lemma comp_dupd_avail_in : forall g z' ds' o c, GS.gz_avail_in (comp_dupd g z' ds' o c) = GS.gz_avail_in g - c.
Proof. reflexivity. Qed.

 
Lemma comp_nik_dupd : forall g z' ds' o c ia qi, comp_nik g ia qi -> 0 <= c <= GS.gz_avail_in g ->
  comp_nik (comp_dupd g z' ds' o c) ia (qi + c).
Proof.
  intros g z' ds' o c ia qi [(NQ & Q0)|(NQ & A0 & IZ)] C; unfold comp_nik;
    rewrite comp_dupd_next_in, NQ; cbn [WM.ptr_add].
  - left. split; [reflexivity| lia].
  - right. assert (CZ : c = 0) by lia. subst c.
    split; [reflexivity|]. split; [rewrite comp_dupd_avail_in, A0; reflexivity| lia].
Qed.
 
Lemma comp_dupd_blks2 : forall (g : GS.gzst) (z z' : ZIface.zstrm) (ds ds' : DeflateState.deflate_state) (o : list Z)
    (c : Z) (b : N) (os : list Z),
  GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) -> GS.gz_def_blks ds' = GS.gz_def_blks ds ->
  GS.gz_blks (comp_dupd g z' ds' o c) = GS.gz_blks g.
Proof.
  intros g z z' ds ds' o c b os ES EO DB.
  unfold comp_dupd, WM.in_adv. unfold GS.gz_blks. cbn -[GS.gz_def_blks WM.splice WM.ptr_add].
  rewrite EO, ES. cbn -[GS.gz_def_blks WM.splice WM.ptr_add]. rewrite DB. reflexivity.
Qed.

 
Lemma comp_dupd_blks : forall (g : GS.gzst) (z z' : ZIface.zstrm) (ds ds' : DeflateState.deflate_state) (o : list Z)
    (c qi : Z) (b : N) (os : list Z),
  GS.gz_strm g = GS.GzDef z ds -> GS.gz_next_in g = GS.GpBuf qi -> GS.gz_out g = Some (b, os) ->
  GS.gz_def_blks ds' = GS.gz_def_blks ds ->
  GS.gz_blks (comp_dupd g z' ds' o c) = GS.gz_blks g.
Proof.
  intros g z z' ds ds' o c qi b os ES NQ EO DB.
  unfold comp_dupd. rewrite (in_adv_gpbuf g [] qi c NQ).
  unfold GS.gz_blks. cbn -[GS.gz_def_blks WM.splice].
  rewrite EO, ES. cbn -[GS.gz_def_blks WM.splice]. rewrite DB. reflexivity.
Qed.

 
Lemma comp_in_heap_blks : forall (L : N -> option block) (g g' : GS.gzst) (LB : list block),
  GS.gz_blks g' = GS.gz_blks g -> GSP.gz_in_heap L g LB -> GSP.gz_in_heap L g' LB.
Proof. intros L g g' LB E H. unfold GSP.gz_in_heap in *. rewrite E. exact H. Qed.

 
Lemma ao_na : forall g x y, GS.gz_avail_out (GS.gz_set_next x (GS.gz_set_again y g)) = GS.gz_avail_out g.
Proof. reflexivity. Qed.
Lemma size_na : forall g x y, GS.gz_size (GS.gz_set_next x (GS.gz_set_again y g)) = GS.gz_size g.
Proof. reflexivity. Qed.
Lemma reset_na : forall g x y s,
  GS.gz_set_next 0 (GS.gz_set_next_out (GS.GpBuf 0) (GS.gz_set_avail_out s (GS.gz_set_next x (GS.gz_set_again y g))))
  = GS.gz_set_next 0 (GS.gz_set_again y (GS.gz_set_next 0 (GS.gz_set_next_out (GS.GpBuf 0) (GS.gz_set_avail_out s g)))).
Proof. reflexivity. Qed.
Lemma comp_fl_endsx_na : forall (flush : Z) (f : nat) (g : GS.gzst) (ext : list Z) (x y : Z),
  comp_fl_endsx flush f (GS.gz_set_next x (GS.gz_set_again y g)) ext = comp_fl_endsx flush f g ext.
Proof.
  intros flush f. induction f as [|f IH]; intros g ext x y; [reflexivity|].
  cbn [comp_fl_endsx]. rewrite ao_na, size_na.
  destruct (GS.gz_avail_out g =? 0); cbn beta iota.
  - rewrite reset_na, defl_step_na.
    destruct (WM.defl_step (GS.gz_set_next 0 (GS.gz_set_next_out (GS.GpBuf 0) (GS.gz_set_avail_out (GS.gz_size g) g)))
                ext flush) as [[[g2 e] rc] mk].
    cbn beta iota.
    destruct ((rc =? WM.ZW_STREAM_ERROR) || (mk =? 0)); [reflexivity| apply IH].
  - rewrite defl_step_na.
    destruct (WM.defl_step g ext flush) as [[[g2 e] rc] mk].
    cbn beta iota.
    destruct ((rc =? WM.ZW_STREAM_ERROR) || (mk =? 0)); [reflexivity| apply IH].
Qed.

 
Lemma comp_g2_na : forall (g : GS.gzst) (x y : Z),
  comp_g2 (GS.gz_set_next x (GS.gz_set_again y g))
  = GS.gz_set_next (if GS.gz_avail_out g =? 0 then 0 else x) (GS.gz_set_again y (comp_g2 g)).
Proof.
  intros g x y. unfold comp_g2. rewrite ao_na, size_na.
  destruct (GS.gz_avail_out g =? 0); [apply reset_na| reflexivity].
Qed.

 
Lemma wr_out_done : forall (f : nat) (g : GS.gzst) (gh : ZH.zgS),
  wno g <= wnx g -> WM.wr_out (ZH.hooksS ZHooksD.G0) (S f) g gh = Prog.MRet ((true, g), gh).
Proof.
  intros f g gh Hle. unfold wnx, wno in Hle. cbn [WM.wr_out].
  replace (GS.gz_next g <? WM.ptr_off (GS.gz_next_out g)) with false by (symmetry; apply Z.ltb_ge; exact Hle).
  reflexivity.
Qed.

 
Lemma wr_out_mret : forall (f : nat) (g : GS.gzst) (gh : ZH.zgS),
  exists ok g' gh', WM.wr_out (ZH.hooksS ZHooksD.G0) f g gh = Prog.MRet ((ok, g'), gh') /\ ZH.gs_log gh' = ZH.gs_log gh.
Proof.
  induction f as [|f IH]; intros g gh.
  - exists true, g, gh. split; reflexivity.
  - destruct (Z_lt_le_dec (wnx g) (wno g)) as [LT|GE].
    + rewrite (wr_out_step f g gh LT). cbv zeta.
      destruct (SysState.sys_write _ _ _ _ _ _) as [[r e'] s']. cbv beta iota.
      destruct (r <? 0).
      * eexists _, _, _. split; [reflexivity| reflexivity].
      * destruct (IH (GS.gz_set_next (wnx g + r) (GS.gz_set_again 0 g))
                    (ZH.gs_with gh (ZH.gs_tick gh) s' e' (ZH.gs_log gh))) as (ok & g' & gh' & EQ & LG).
        exists ok, g', gh'. split; [exact EQ|]. rewrite LG. reflexivity.
    + rewrite (wr_out_done f g gh GE). exists true, g, gh. split; reflexivity.
Qed.

 
Lemma dloop_mret : forall (f : nat) (g : GS.gzst) (ext : list Z) (fl rt : Z) (gh : ZH.zgS),
  exists r gh', WM.dloop (ZH.hooksS ZHooksD.G0) f g ext fl rt gh = Prog.MRet (r, gh') /\ ZH.gs_log gh' = ZH.gs_log gh.
Proof.
  induction f as [|f IH]; intros g ext fl rt gh.
  - eexists _, _. split; reflexivity.
  - destruct (dl_need g fl rt) eqn:N.
    + destruct (wr_out_mret (S (Z.to_nat (wno g - wnx g))) g gh) as (ok & g1 & gh1 & W & LW).
      rewrite (dloop_wr f g ext fl rt gh ok g1 gh1 N W).
      destruct ok.
      * unfold dl_defl. destruct (WM.defl_step (comp_g2 g1) ext fl) as [[[g3 e3] rc] made]. cbv beta iota.
        destruct (rc =? WM.ZW_STREAM_ERROR); [eexists _, _; split; [reflexivity| exact LW]|].
        destruct (made =? 0); [eexists _, _; split; [reflexivity| exact LW]|].
        destruct (IH g3 e3 fl rc gh1) as (r & gh' & E & L). exists r, gh'. split; [exact E|]. rewrite L. exact LW.
      * eexists _, _. split; [reflexivity| exact LW].
    + rewrite (dloop_nowr f g ext fl rt gh N). unfold dl_defl.
      destruct (WM.defl_step (comp_g2 g) ext fl) as [[[g3 e3] rc] made]. cbv beta iota.
      destruct (rc =? WM.ZW_STREAM_ERROR); [eexists _, _; split; reflexivity|].
      destruct (made =? 0); [eexists _, _; split; reflexivity|].
      destruct (IH g3 e3 fl rc gh) as (r & gh' & E & L). exists r, gh'. split; [exact E| exact L].
Qed.

 
Lemma wr_out_sc : forall (f : nat) (g : GS.gzst) (gh : ZH.zgS) (ok : bool) (g' : GS.gzst) (gh' : ZH.zgS),
  WM.wr_out (ZH.hooksS ZHooksD.G0) f g gh = Prog.MRet ((ok, g'), gh') ->
  ZH.gs_sched32 gh' = ZH.gs_sched32 gh /\ ZH.gs_cfg gh' = ZH.gs_cfg gh /\ ZH.gs_log gh' = ZH.gs_log gh.
Proof.
  induction f as [|f IH]; intros g gh ok g' gh' E.
  - cbn in E. injection E as _ _ <-. split; [reflexivity| split; reflexivity].
  - destruct (Z_lt_le_dec (wnx g) (wno g)) as [LT|GE].
    + rewrite (wr_out_step f g gh LT) in E. cbv zeta in E. revert E.
      destruct (SysState.sys_write _ _ _ _ _ _) as [[r e1] s1]. cbv beta iota. intros E. revert E.
      destruct (r <? 0); intros E.
      * injection E as _ _ <-. split; [reflexivity| split; reflexivity].
      * destruct (IH _ _ _ _ _ E) as (S1 & C1 & L1). exact (conj S1 (conj C1 L1)).
    + rewrite (wr_out_done f g gh GE) in E. injection E as _ _ <-. split; [reflexivity| split; reflexivity].
Qed.
Lemma dloop_sc : forall (f : nat) (g : GS.gzst) (ext : list Z) (fl rt : Z) (gh : ZH.zgS) r (gh' : ZH.zgS),
  WM.dloop (ZH.hooksS ZHooksD.G0) f g ext fl rt gh = Prog.MRet (r, gh') ->
  ZH.gs_sched32 gh' = ZH.gs_sched32 gh /\ ZH.gs_cfg gh' = ZH.gs_cfg gh /\ ZH.gs_log gh' = ZH.gs_log gh.
Proof.
  induction f as [|f IH]; intros g ext fl rt gh r gh' E.
  - cbn in E. injection E as _ <-. split; [reflexivity| split; reflexivity].
  - destruct (dl_need g fl rt) eqn:N.
    + destruct (wr_out_mret (S (Z.to_nat (wno g - wnx g))) g gh) as (ok & g1 & gh1 & W & _).
      destruct (wr_out_sc _ _ _ _ _ _ W) as (SW & CW1 & LW).
      rewrite (dloop_wr f g ext fl rt gh ok g1 gh1 N W) in E. revert E.
      destruct ok; intros E.
      * unfold dl_defl in E. revert E. destruct (WM.defl_step (comp_g2 g1) ext fl) as [[[g3 e3] rc] made].
        cbv beta iota. intros E. revert E.
        destruct (rc =? WM.ZW_STREAM_ERROR); intros E; cbv iota in E;
          [injection E as _ <-; exact (conj SW (conj CW1 LW))|].
        revert E. destruct (made =? 0); intros E; cbv iota in E; [injection E as _ <-; exact (conj SW (conj CW1 LW))|].
        destruct (IH _ _ _ _ _ _ _ E) as (S1 & C1 & L1).
        exact (conj (eq_trans S1 SW) (conj (eq_trans C1 CW1) (eq_trans L1 LW))).
      * cbv iota in E. injection E as _ <-. exact (conj SW (conj CW1 LW)).
    + rewrite (dloop_nowr f g ext fl rt gh N) in E. unfold dl_defl in E. revert E.
      destruct (WM.defl_step (comp_g2 g) ext fl) as [[[g3 e3] rc] made]. cbv beta iota. intros E. revert E.
      destruct (rc =? WM.ZW_STREAM_ERROR); intros E; cbv iota in E;
        [injection E as _ <-; split; [reflexivity| split; reflexivity]|].
      revert E. destruct (made =? 0); intros E; cbv iota in E;
        [injection E as _ <-; split; [reflexivity| split; reflexivity]|].
      exact (IH _ _ _ _ _ _ _ E).
Qed.

 
Definition gz_keep7 (g g' : GS.gzst) : Prop :=
  GS.gz_mode g' = GS.gz_mode g /\ GS.gz_have g' = GS.gz_have g /\ GS.gz_size g' = GS.gz_size g
  /\ GS.gz_in g' = GS.gz_in g /\ GS.gz_msg g' = GS.gz_msg g /\ GS.gz_err g' = GS.gz_err g
  /\ GS.gz_self g' = GS.gz_self g.
Lemma keep7_refl : forall g, gz_keep7 g g.
Proof. intros g. unfold gz_keep7. repeat split. Qed.
Lemma keep7_trans : forall g1 g2 g3, gz_keep7 g1 g2 -> gz_keep7 g2 g3 -> gz_keep7 g1 g3.
Proof.
  intros g1 g2 g3 (A1 & B1 & C1 & D1 & E1 & F1 & G1) (A2 & B2 & C2 & D2 & E2 & F2 & G2).
  unfold gz_keep7. repeat split; congruence.
Qed.
Lemma comp_g2_keep7 : forall g, gz_keep7 g (comp_g2 g).
Proof. intros g. unfold comp_g2. destruct (GS.gz_avail_out g =? 0); unfold gz_keep7; repeat split. Qed.
Lemma wr_out_keep7 : forall (f : nat) (g : GS.gzst) (gh : ZH.zgS) (ok : bool) (g' : GS.gzst) (gh' : ZH.zgS),
  WM.wr_out (ZH.hooksS ZHooksD.G0) f g gh = Prog.MRet ((ok, g'), gh') -> gz_keep7 g g'.
Proof.
  induction f as [|f IH]; intros g gh ok g' gh' E.
  - cbn in E. injection E as _ <- _. apply keep7_refl.
  - destruct (Z_lt_le_dec (wnx g) (wno g)) as [LT|GE].
    + rewrite (wr_out_step f g gh LT) in E. cbv zeta in E. revert E.
      destruct (SysState.sys_write _ _ _ _ _ _) as [[r e1] s1]. cbv beta iota. intros E. revert E.
      destruct (r <? 0); intros E.
      * injection E as _ <- _. unfold gz_keep7. repeat split.
      * refine (keep7_trans _ _ _ _ (IH _ _ _ _ _ E)). unfold gz_keep7. repeat split.
    + rewrite (wr_out_done f g gh GE) in E. injection E as _ <- _. apply keep7_refl.
Qed.
Lemma defl_step_keep7 : forall (g : GS.gzst) (ext : list Z) (fl : Z) (g' : GS.gzst) (e' : list Z) (rc mk : Z),
  WM.defl_step g ext fl = (g', e', rc, mk) -> gz_keep7 g g'.
Proof.
  intros g ext fl g' e' rc mk E. unfold WM.defl_step, WM.in_adv in E. revert E.
  destruct (GS.gz_strm g) as [|z ds|z s0]; cbv beta iota.
  - intros E. injection E as <- _ _ _. apply keep7_refl.
  - destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm _ _ _ _) as [ds' zr].
    cbv beta iota zeta. intros E. injection E as <- _ _ _. unfold gz_keep7. repeat split.
  - intros E. injection E as <- _ _ _. apply keep7_refl.
Qed.
Lemma dloop_keep7 : forall (f : nat) (g : GS.gzst) (ext : list Z) (fl rt : Z) (gh : ZH.zgS) (co : WM.cout)
    (g' : GS.gzst) (e' : list Z) (gh' : ZH.zgS),
  WM.dloop (ZH.hooksS ZHooksD.G0) f g ext fl rt gh = Prog.MRet ((co, g', e'), gh') -> gz_keep7 g g'.
Proof.
  induction f as [|f IH]; intros g ext fl rt gh co g' e' gh' E.
  - cbn in E. injection E as _ <- _ _. apply keep7_refl.
  - destruct (dl_need g fl rt) eqn:N.
    + destruct (wr_out_mret (S (Z.to_nat (wno g - wnx g))) g gh) as (ok & g1 & gh1 & W & _).
      pose proof (wr_out_keep7 _ _ _ _ _ _ W) as KW.
      rewrite (dloop_wr f g ext fl rt gh ok g1 gh1 N W) in E. revert E.
      destruct ok; intros E.
      * unfold dl_defl in E. revert E.
        destruct (WM.defl_step (comp_g2 g1) ext fl) as [[[g3 e3] rc] made] eqn:DS. cbv beta iota. intros E.
        pose proof (keep7_trans _ _ _ KW (keep7_trans _ _ _ (comp_g2_keep7 g1) (defl_step_keep7 _ _ _ _ _ _ _ DS))) as K3.
        revert E. destruct (rc =? WM.ZW_STREAM_ERROR); intros E; cbv iota in E; [injection E as _ <- _ _; exact K3|].
        revert E. destruct (made =? 0); intros E; cbv iota in E; [injection E as _ <- _ _; exact K3|].
        exact (keep7_trans _ _ _ K3 (IH _ _ _ _ _ _ _ _ _ E)).
      * cbv iota in E. injection E as _ <- _ _. exact KW.
    + rewrite (dloop_nowr f g ext fl rt gh N) in E. unfold dl_defl in E. revert E.
      destruct (WM.defl_step (comp_g2 g) ext fl) as [[[g3 e3] rc] made] eqn:DS. cbv beta iota. intros E.
      pose proof (keep7_trans _ _ _ (comp_g2_keep7 g) (defl_step_keep7 _ _ _ _ _ _ _ DS)) as K3.
      revert E. destruct (rc =? WM.ZW_STREAM_ERROR); intros E; cbv iota in E; [injection E as _ <- _ _; exact K3|].
      revert E. destruct (made =? 0); intros E; cbv iota in E; [injection E as _ <- _ _; exact K3|].
      exact (keep7_trans _ _ _ K3 (IH _ _ _ _ _ _ _ _ _ E)).
Qed.

 
Lemma comp_g0_keep7 : forall g, gz_keep7 g (comp_g0 g).
Proof.
  intros g. unfold comp_g0, WM.reset_strm. destruct (GS.gz_reset g =? 0); [apply keep7_refl|].
  destruct (GS.gz_strm g) as [|z ds|z s]; [unfold gz_keep7; repeat split| |unfold gz_keep7; repeat split].
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.deflateReset14_m ds (ZIface.mkZCall [] 0 z)) as [ds' zr].
  unfold gz_keep7. repeat split.
Qed.

 
Lemma gz_na_eta : forall g : GS.gzst, GS.gz_set_next (GS.gz_next g) (GS.gz_set_again (GS.gz_again g) g) = g.
Proof. intros g. destruct g. reflexivity. Qed.

 
Lemma wsrc_adv : forall (g : GS.gzst) (r : Z), 0 <= wnx g -> 0 <= r <= wno g - wnx g ->
  wsrc (GS.gz_set_next (wnx g + r) (GS.gz_set_again 0 g)) = skipn (Z.to_nat r) (wsrc g).
Proof.
  intros g r H0 Hr. unfold wsrc, wnx, wno, WM.zfirst, WM.zskip in *. cbn [GS.gz_next GS.gz_set_next GS.gz_set_again
    GS.gz_next_out GS.gz_out].
  rewrite skipn_firstn_comm, skipn_skipn. f_equal; [lia| f_equal; lia].
Qed.

 
Lemma forall_skipn_keep {A : Type} (P : A -> Prop) : forall (n : nat) (l : list A),
  Forall P l -> Forall P (skipn n l).
Proof.
  induction n as [|n IH]; intros l H; [exact H|]. destruct l as [|x l]; [exact H|].
  inversion H as [|? ? Hx Hl]. exact (IH l Hl).
Qed.

 
Lemma bytes_unsigned: forall bs : list Z, Forall (fun b => 0 <= b < 256) bs ->
  map bv_unsigned (map (Z_to_bv 8) bs) = bs.
Proof.
  induction bs as [|b bs IH]; intros H; [reflexivity|]. inversion H as [|? ? Hb Hbs]; subst.
  cbn [map]. f_equal; [| exact (IH Hbs)]. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. lia.
Qed.

 
Lemma gz_set3_collapse : forall g a1 a2 n1 n2 v1 v2,
  GS.gz_set_avail_in a2 (GS.gz_set_next_in n2 (GS.gz_set_again v2
    (GS.gz_set_avail_in a1 (GS.gz_set_next_in n1 (GS.gz_set_again v1 g)))))
  = GS.gz_set_avail_in a2 (GS.gz_set_next_in n2 (GS.gz_set_again v2 g)).
Proof. intros. destruct g. reflexivity. Qed.
Lemma gz_set_again_collapse : forall g a1 n1 v1 v2,
  GS.gz_set_again v2 (GS.gz_set_avail_in a1 (GS.gz_set_next_in n1 (GS.gz_set_again v1 g)))
  = GS.gz_set_avail_in a1 (GS.gz_set_next_in n1 (GS.gz_set_again v2 g)).
Proof. intros. destruct g. reflexivity. Qed.

 
Lemma gz_set_self : forall g q v, GS.gz_next_in g = GS.GpBuf q ->
  GS.gz_set_again v g = GS.gz_set_avail_in (GS.gz_avail_in g) (GS.gz_set_next_in (GS.GpBuf q) (GS.gz_set_again v g)).
Proof. intros g q v E. destruct g. cbn in *. subst. reflexivity. Qed.

 
Definition keep (P : Prop) : Prop := P.

 
Definition in_addr (ia : Z) (g : GS.gzst) : Z :=
  match GS.gz_next_in g with GS.GpBuf q => ia + q | GS.GpAt a => a end.

 
Definition gz_samex (g g' : GS.gzst) : Prop :=
  GS.gz_mode g' = GS.gz_mode g /\ GS.gz_have g' = GS.gz_have g /\ GS.gz_size g' = GS.gz_size g
  /\ GS.gz_in g' = GS.gz_in g /\ GS.gz_out g' = GS.gz_out g /\ GS.gz_msg g' = GS.gz_msg g
  /\ GS.gz_err g' = GS.gz_err g /\ GS.gz_blks g' = GS.gz_blks g /\ GS.gz_self g' = GS.gz_self g.
 
Definition gz_samexo (g g' : GS.gzst) : Prop :=
  GS.gz_mode g' = GS.gz_mode g /\ GS.gz_have g' = GS.gz_have g /\ GS.gz_size g' = GS.gz_size g
  /\ GS.gz_in g' = GS.gz_in g /\ GS.gz_msg g' = GS.gz_msg g
  /\ GS.gz_err g' = GS.gz_err g /\ GS.gz_blks g' = GS.gz_blks g /\ GS.gz_self g' = GS.gz_self g.
Lemma samex_samexo : forall g g', gz_samex g g' -> gz_samexo g g'.
Proof.
  intros g g' (Hm & Hh & Hs & Hi & _ & Hg & He & Hb & Hf).
  exact (conj Hm (conj Hh (conj Hs (conj Hi (conj Hg (conj He (conj Hb Hf))))))).
Qed.
Lemma samex_in_adv : forall g ext r, gz_samex g (fst (WM.in_adv (GS.gz_set_again 0 g) ext r)).
Proof.
  intros g ext r. unfold gz_samex, WM.in_adv. destruct g. cbn. destruct gz_next_in; cbn;
    repeat split; reflexivity.
Qed.
Lemma samex_again : forall g v, gz_samex g (GS.gz_set_again v g).
Proof. intros g v. unfold gz_samex. destruct g. cbn. repeat split; reflexivity. Qed.
Lemma samex_trans : forall g g1 g2, gz_samex g g1 -> gz_samex g1 g2 -> gz_samex g g2.
Proof. intros g g1 g2 H1 H2. unfold gz_samex in *. intuition congruence. Qed.

 
Lemma gz_error_m_errmsg : forall g err s alloc, err <> ZIface.Z_MEM_ERROR ->
  exists e' mm, GS.gz_error_m g err (Some s) alloc = GS.gz_set_errmsg e' mm g
    /\ (e' = ZIface.Z_MEM_ERROR -> mm = GS.GzNoMsg).
Proof.
  intros g err s alloc NE. unfold GS.gz_error_m. rewrite (proj2 (Z.eqb_neq _ _) NE).
  destruct alloc as [b|].
  - eexists _, _. split; [reflexivity| intros E; contradiction].
  - eexists _, _. split; [reflexivity| intros _; reflexivity].
Qed.

 
Lemma g1_norm : forall g ext q k v, GS.gz_next_in g = GS.GpBuf q ->
  GS.gz_set_again v (fst (WM.in_adv (GS.gz_set_again 0 g) ext k))
  = GS.gz_set_avail_in (GS.gz_avail_in g - k) (GS.gz_set_next_in (GS.GpBuf (q + k)) (GS.gz_set_again v g))
  /\ fst (WM.in_adv (GS.gz_set_again 0 g) ext k)
  = GS.gz_set_avail_in (GS.gz_avail_in g - k) (GS.gz_set_next_in (GS.GpBuf (q + k)) (GS.gz_set_again 0 g)).
Proof. intros g ext q k v E. destruct g. cbn in E |- *. subst gz_next_in. split; reflexivity. Qed.

 
Lemma wokc_dir_step : forall g q k v, GzWokC.gz_wokc g -> GS.gz_size g <> 0 ->
  GS.gz_next_in g = GS.GpBuf q -> 0 <= k < GS.gz_avail_in g -> (v = 0 \/ v = 1) ->
  GzWokC.gz_wokc (GS.gz_set_avail_in (GS.gz_avail_in g - k) (GS.gz_set_next_in (GS.GpBuf (q + k)) (GS.gz_set_again v g))).
Proof.
  intros g q k v W SZ NIQ K V. unfold GzWokC.gz_wokc in *.
  destruct g. cbn in *. subst gz_next_in.
  destruct W as (HM & HW & HW2 & HD & HS & HA & HR & HF & H0 & H1).
  refine (conj HM (conj HW (conj HW2 (conj HD (conj HS (conj V (conj HR (conj HF (conj (fun Hs => False_ind _ (SZ Hs)) _))))))))).
  intros _. destruct (H1 SZ) as (HSZ & HIN & HP & HDR & HDF).
  split; [exact HSZ|]. split; [exact HIN|]. split; [| split; [exact HDR| exact HDF]].
  right. right. exists (q + k).
  destruct HP as [(a & Ha)|[(HA0 & _)|(q' & Hq & Hq0 & Ha & Hb)]]; [discriminate Ha| lia|].
  injection Hq as <-. split; [reflexivity|]. split; [lia| split; lia].
Qed.
Lemma wok_dir_step : forall g q k v, GzWrite_m.gz_wok g -> GS.gz_size g <> 0 ->
  GS.gz_next_in g = GS.GpBuf q -> 0 <= k < GS.gz_avail_in g -> (v = 0 \/ v = 1) ->
  GzWrite_m.gz_wok (GS.gz_set_avail_in (GS.gz_avail_in g - k) (GS.gz_set_next_in (GS.GpBuf (q + k)) (GS.gz_set_again v g))).
Proof.
  intros g q k v W SZ NIQ K V. unfold GzWrite_m.gz_wok in *.
  destruct g. cbn in *. subst gz_next_in.
  destruct W as (HM & HW & HW2 & HD & HS & HA & HR & HF & H0 & H1).
  refine (conj HM (conj HW (conj HW2 (conj HD (conj HS (conj V (conj HR (conj HF (conj (fun Hs => False_ind _ (SZ Hs)) _))))))))).
  intros _. destruct (H1 SZ) as (HSZ & HIN & HP & HDR & HDF).
  split; [exact HSZ|]. split; [exact HIN|]. split; [| split; [exact HDR| exact HDF]].
  right. exists (q + k).
  destruct HP as [(HA0 & _)|(q' & Hq & Hq0 & Ha & Hb)]; [lia|].
  injection Hq as <-. split; [reflexivity|]. split; [lia| split; lia].
Qed.

 
Lemma wokc_dirdone : forall g q, GzWokC.gz_wokc g -> GS.gz_size g <> 0 -> GS.gz_next_in g = GS.GpBuf q ->
  0 < GS.gz_avail_in g ->
  GzWokC.gz_wokc (GS.gz_set_avail_in 0 (GS.gz_set_next_in (GS.GpBuf (q + GS.gz_avail_in g)) (GS.gz_set_again 0 g))).
Proof.
  intros g q W SZ NIQ AV. unfold GzWokC.gz_wokc in *.
  destruct g. cbn in *. subst gz_next_in.
  destruct W as (HM & HW & HW2 & HD & HS & HA & HR & HF & H0 & H1).
  refine (conj HM (conj HW (conj HW2 (conj HD (conj HS (conj (or_introl eq_refl) (conj HR (conj HF
            (conj (fun Hs => False_ind _ (SZ Hs)) _))))))))).
  intros _. destruct (H1 SZ) as (HSZ & HIN & HP & HDR & HDF).
  split; [exact HSZ|]. split; [exact HIN|]. split; [| split; [exact HDR| exact HDF]].
  right. left. split; [reflexivity|]. exists (q + gz_avail_in).
  destruct HP as [(a & Ha)|[(HA0 & _)|(q' & Hq & Hq0 & Ha & Hb)]]; [discriminate Ha| lia|].
  injection Hq as <-. split; [reflexivity| lia].
Qed.

 
Lemma in_ne_msg : forall g b s b' s', List.NoDup (GS.gz_blks g) -> GS.gz_in g = Some (b, s) -> GS.gz_msg g = GS.GzMsg b' s' ->
  b <> b'.
Proof.
  intros g b s b' s' ND Ei Em E. subst b'. unfold GS.gz_blks in ND. rewrite Ei, Em in ND.
  cbn [app] in ND. apply NoDup_cons_iff in ND as [_ ND]. apply NoDup_cons_iff in ND as [_ ND].
  apply NoDup_cons_iff in ND as [NI _]. apply NI. apply in_or_app. right. left. reflexivity.
Qed.
Lemma out_ne_msg : forall g b s b' s', List.NoDup (GS.gz_blks g) -> GS.gz_out g = Some (b, s) ->
  GS.gz_msg g = GS.GzMsg b' s' -> b <> b'.
Proof.
  intros g b s b' s' ND Eo Em E. subst b'. unfold GS.gz_blks in ND. rewrite Eo, Em in ND.
  cbn [app] in ND. apply NoDup_cons_iff in ND as [_ ND]. apply NoDup_cons_iff in ND as [_ ND].
  apply NoDup_app_remove_l in ND. apply NoDup_cons_iff in ND as [NI _]. apply NI. left. reflexivity.
Qed.

 
Lemma in_adv_facts : forall ia g ext r, 0 <= WM.ptr_off (GS.gz_next_in g) -> 0 <= r <= GS.gz_avail_in g ->
  length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g) ->
  WM.in_src (fst (WM.in_adv (GS.gz_set_again 0 g) ext r)) (snd (WM.in_adv (GS.gz_set_again 0 g) ext r))
    = skipn (Z.to_nat r) (WM.in_src g ext)
  /\ in_addr ia (fst (WM.in_adv (GS.gz_set_again 0 g) ext r)) = in_addr ia g + r
  /\ GS.gz_avail_in (fst (WM.in_adv (GS.gz_set_again 0 g) ext r)) = GS.gz_avail_in g - r
  /\ 0 <= WM.ptr_off (GS.gz_next_in (fst (WM.in_adv (GS.gz_set_again 0 g) ext r)))
  /\ GS.gz_fd (fst (WM.in_adv (GS.gz_set_again 0 g) ext r)) = GS.gz_fd g.
Proof.
  intros ia g ext r Hq Hr Hl. unfold WM.in_adv, WM.in_src, in_addr in *.
  destruct g. cbn in *. destruct gz_next_in as [q|a]; cbn in *.
  - split; [| split; [lia| split; [lia| split; [lia| reflexivity]]]].
    unfold WM.zfirst, WM.zskip in *. rewrite skipn_firstn_comm, skipn_skipn.
    replace (Z.to_nat (gz_avail_in - r)) with (Z.to_nat gz_avail_in - Z.to_nat r)%nat by lia.
    replace (Z.to_nat (q + r)) with (Z.to_nat r + Z.to_nat q)%nat by lia. reflexivity.
  - split; [| split; [lia| split; [lia| split; [lia| reflexivity]]]].
    unfold WM.zfirst, WM.zskip in *. rewrite skipn_firstn_comm.
    replace (Z.to_nat (gz_avail_in - r)) with (Z.to_nat gz_avail_in - Z.to_nat r)%nat by lia. reflexivity.
Qed.

 
Lemma in_adv_zero : forall g ext, WM.in_adv (GS.gz_set_again 0 g) ext 0 = (GS.gz_set_again 0 g, ext).
Proof.
  intros g ext. unfold WM.in_adv. destruct g. destruct gz_next_in; cbn; rewrite ?Z.add_0_r, ?Z.sub_0_r; reflexivity.
Qed.

 
Lemma in_adv_compose : forall g ext r s ga eb, 0 <= r -> 0 <= s ->
  WM.in_adv (GS.gz_set_again 0 g) ext r = (ga, eb) ->
  WM.in_adv (GS.gz_set_again 0 ga) eb s = WM.in_adv (GS.gz_set_again 0 g) ext (r + s).
Proof.
  intros g ext r s ga eb Hr Hs E. unfold WM.in_adv in *.
  destruct g. cbn in *. destruct gz_next_in as [q|a]; cbn in *; injection E as <- <-; cbn.
  - rewrite Z.add_assoc, Z.sub_add_distr. reflexivity.
  - rewrite Z.add_assoc, Z.sub_add_distr. unfold WM.zskip. rewrite skipn_skipn.
    replace (Z.to_nat s + Z.to_nat r)%nat with (Z.to_nat (r + s)) by lia. reflexivity.
Qed.

 
Lemma nth_error_skipn_l {A : Type} : forall (n : nat) (l : list A) (i : nat),
  nth_error (skipn n l) i = nth_error l (n + i).
Proof.
  induction n as [|n IH]; intros l i; [reflexivity|]. destruct l as [|x l]; [destruct i; reflexivity|].
  cbn [skipn]. rewrite IH. reflexivity.
Qed.

 
Lemma cells_cb_drop : forall (segs : list Segment) (m : word -> option byte) (A : Z) (bs : list Z) (r : Z),
  0 <= r <= Z.of_nat (length bs) ->
  rw_cells segs m A [CB (length bs) (map (Z_to_bv 8) bs)] ->
  rw_cells segs m (A + r) [CB (length bs - Z.to_nat r) (map (Z_to_bv 8) (skipn (Z.to_nat r) bs))].
Proof.
  intros segs m A bs r Hr H.
  apply (rw_cells_split_CB segs m A [] (length bs) _ [] [Z.to_nat r; (length bs - Z.to_nat r)%nat]) in H;
    [| cbn [sum_nat]; lia].
  cbn [mk_CB_cells app] in H.
  destruct (KIT.gzk_cells_split segs m A [CB (Z.to_nat r) (firstn (Z.to_nat r) (map (Z_to_bv 8) bs))] _ [] H)
    as (_ & H2 & _).
  cbn [cells_size csize] in H2. rewrite Nat.add_0_r, Z2Nat.id in H2 by lia.
  rewrite firstn_all2 in H2 by (rewrite length_skipn, length_map; lia).
  rewrite skipn_map in H2. exact H2.
Qed.

 
Lemma munch2_agree : forall (l1 h1 l2 h2 : Z) (m m' : word -> option byte), FR.munch [(l1, h1); (l2, h2)] m m' ->
  forall a, 0 <= a < 2^64 -> ~ (l1 <= a < h1) -> ~ (l2 <= a < h2) -> m' (wa a) = m (wa a).
Proof.
  intros l1 h1 l2 h2 m m' MU a Ha N1 N2. apply MU. rewrite LM.wa_unsigned by lia.
  cbn [FR.outside]. split; [exact N1|]. split; [exact N2| exact I].
Qed.
Lemma munch1_agree : forall (l1 h1 : Z) (m m' : word -> option byte), FR.munch [(l1, h1)] m m' ->
  forall a, 0 <= a < 2^64 -> ~ (l1 <= a < h1) -> m' (wa a) = m (wa a).
Proof.
  intros l1 h1 m m' MU a Ha N1. apply MU. rewrite LM.wa_unsigned by lia.
  cbn [FR.outside]. split; [exact N1| exact I].
Qed.
Lemma munch1_magree : forall (segs : list Segment) (l1 h1 : Z) (m m' : word -> option byte),
  FR.munch [(l1, h1)] m m' -> FR.wmono segs m m' -> DRA.magree segs (fun a => ~ (l1 <= a < h1)) m m'.
Proof.
  intros segs l1 h1 m m' MU WM a Ha N1.
  split; [exact (munch1_agree l1 h1 m m' MU a Ha N1)| apply WM].
Qed.
Lemma munch2_magree : forall (segs : list Segment) (l1 h1 l2 h2 : Z) (m m' : word -> option byte),
  FR.munch [(l1, h1); (l2, h2)] m m' -> FR.wmono segs m m' ->
  DRA.magree segs (fun a => ~ (l1 <= a < h1) /\ ~ (l2 <= a < h2)) m m'.
Proof.
  intros segs l1 h1 l2 h2 m m' MU WM a Ha [N1 N2].
  split; [exact (munch2_agree l1 h1 l2 h2 m m' MU a Ha N1 N2)| apply WM].
Qed.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma bytes_at_agree : forall (segs : list Segment) (m m' : mem) (A : Z) (bs : list byte),
  bytes_at segs m A bs -> (forall x, A <= x < A + Z.of_nat (length bs) -> m' (wa x) = m (wa x)) ->
  bytes_at segs m' A bs.
Proof.
  intros segs m m' A bs (Ha & Hl & H) AG. split; [exact Ha|]. split; [exact Hl|].
  intros i Hi. unfold LM.mrd. rewrite (AG (A + Z.of_nat i)) by lia. exact (H i Hi).
Qed.

 
Lemma bytes_at_skip : forall (segs : list Segment) (m : mem) (A : Z) (bs : list byte) (n : nat),
  (n <= length bs)%nat -> bytes_at segs m A bs -> bytes_at segs m (A + Z.of_nat n) (skipn n bs).
Proof.
  intros segs m A bs n Hn (Ha & Hl & H). unfold bytes_at. rewrite length_skipn.
  split; [lia|]. split; [lia|]. intros i Hi.
  rewrite nth_error_skipn_l. replace (A + Z.of_nat n + Z.of_nat i) with (A + Z.of_nat (n + i)) by lia.
  apply H. lia.
Qed.

 
Lemma nodup_map_eq {A B : Type} (f : A -> B) : forall (l : list A) (x y : A),
  List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  induction l as [|a l IH]; intros x y ND Hx Hy E; [destruct Hx|].
  cbn [map] in ND. apply List.NoDup_cons_iff in ND. destruct ND as (Na & ND).
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy].
  - reflexivity.
  - exfalso. apply Na. rewrite E. apply in_map. exact Hy.
  - exfalso. apply Na. rewrite <- E. apply in_map. exact Hx.
  - exact (IH x y ND Hx Hy E).
Qed.
 
Lemma skipn_map_comm {A B : Type} (f : A -> B) : forall (n : nat) (l : list A), skipn n (map f l) = map f (skipn n l).
Proof. induction n as [|n IH]; intros l; [reflexivity|]. destruct l as [|x l]; [reflexivity|]. cbn [skipn map]. apply IH. Qed.
 
Lemma firstn_map_comm {A B : Type} (f : A -> B) : forall (n : nat) (l : list A), firstn n (map f l) = map f (firstn n l).
Proof. induction n as [|n IH]; intros l; [reflexivity|]. destruct l as [|x l]; [reflexivity|]. cbn [firstn map]. f_equal. apply IH. Qed.
 
Lemma nth_error_firstn_lt {A : Type} : forall (n i : nat) (l : list A), (i < n)%nat -> nth_error (firstn n l) i = nth_error l i.
Proof.
  induction n as [|n IH]; intros i l Hi; [lia|]. destruct l as [|x l]; [reflexivity|].
  destruct i as [|i]; [reflexivity|]. cbn [firstn nth_error]. apply IH. lia.
Qed.
 
Lemma nodup_app_both {A : Type} : forall (l1 l2 : list A) (x : A), List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|a l1 IH]; intros l2 x ND H1 H2; [destruct H1|].
  cbn [app] in ND. apply List.NoDup_cons_iff in ND. destruct ND as (Na & ND).
  destruct H1 as [<-|H1]; [apply Na; apply in_or_app; right; exact H2| exact (IH l2 x ND H1 H2)].
Qed.

 
Lemma bytes_at_firstn : forall (segs : list Segment) (m : mem) (A : Z) (bs : list byte) (n : nat),
  bytes_at segs m A bs -> bytes_at segs m A (firstn n bs).
Proof.
  intros segs m A bs n (Ha & Hl & H). unfold bytes_at. rewrite length_firstn.
  split; [lia|]. split; [lia|]. intros i Hi. rewrite nth_error_firstn_lt by lia. apply H. lia.
Qed.

 
Lemma forall_firstn_keep {A : Type} (P : A -> Prop) : forall (n : nat) (l : list A),
  Forall P l -> Forall P (firstn n l).
Proof.
  induction n as [|n IH]; intros l H; [constructor|]. destruct l as [|x l]; [constructor|].
  inversion H as [|? ? Hx Hl]. cbn [firstn]. constructor; [exact Hx| exact (IH l Hl)].
Qed.

 
Lemma comp_splice_bytes : forall (l src : list Z) (off : Z),
  Forall (fun b => 0 <= b < 256) l -> Forall (fun b => 0 <= b < 256) src ->
  Forall (fun b => 0 <= b < 256) (WM.splice l off src).
Proof.
  intros l src off Hl Hs. unfold WM.splice, WM.zfirst, WM.zskip.
  apply Forall_app. split; [apply forall_firstn_keep; exact Hl|].
  apply Forall_app. split; [exact Hs| apply forall_skipn_keep; exact Hl].
Qed.

 
Lemma comp_in_src_bytes : forall g ext bi bsi qi, GS.gz_in g = Some (bi, bsi) -> GS.gz_next_in g = GS.GpBuf qi ->
  Forall (fun x => 0 <= x < 256) bsi -> Forall (fun x => 0 <= x < 256) (WM.in_src g ext).
Proof.
  intros g ext bi bsi qi EI NQ B. unfold WM.in_src. rewrite NQ, EI. cbn [WM.buf_bytes]. unfold WM.zfirst, WM.zskip.
  apply forall_firstn_keep, forall_skipn_keep. exact B.
Qed.
 
Lemma comp_winv_bytes : forall g ext bi bsi, GS.gz_in g = Some (bi, bsi) ->
  ((exists qi, GS.gz_next_in g = GS.GpBuf qi /\ 0 <= qi /\ qi + GS.gz_avail_in g <= 2 * GS.gz_want g)
   \/ ((exists a, GS.gz_next_in g = GS.GpAt a) /\ Forall (fun x => 0 <= x < 256) ext)) ->
  Forall (fun x => 0 <= x < 256) bsi -> Forall (fun x => 0 <= x < 256) (WM.in_src g ext).
Proof.
  intros g ext bi bsi EI [(qi & NQ & _)|((a & NQ) & BE)] B.
  - exact (comp_in_src_bytes g ext bi bsi qi EI NQ B).
  - unfold WM.in_src. rewrite NQ. cbv beta iota. unfold WM.zfirst. apply forall_firstn_keep. exact BE.
Qed.
Lemma comp_winv_src_bytes : forall g ext, comp_winv g ext -> Forall (fun x => 0 <= x < 256) (WM.in_src g ext).
Proof.
  intros g ext (_ & _ & _ & _ & _ & _ & _ & (bi & bsi & EI & _ & BI & _ & NQ) & _).
  exact (comp_winv_bytes g ext bi bsi EI NQ BI).
Qed.

 
Lemma comp_winv_dupd : forall (g : GS.gzst) (ext : list Z) (fl : Z) (z : ZIface.zstrm)
    (ds ds' : DeflateState.deflate_state) (zr : ZIface.ZRet),
  comp_winv g ext -> GS.gz_strm g = GS.GzDef z ds ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header_zero ds
    (ZIface.mkZCall (WM.in_src g ext) (GS.gz_avail_out g) z) fl = (ds', zr) ->
  0 <= fl < 16 -> 0 <= ZIface.zr_consumed zr <= GS.gz_avail_in g ->
  WM.zlen (ZIface.zr_output zr) <= GS.gz_avail_out g -> Forall (fun x => 0 <= x < 256) (ZIface.zr_output zr) ->
  comp_winv (comp_dupd g (ZIface.zr_strm zr) ds' (ZIface.zr_output zr) (ZIface.zr_consumed zr))
            (snd (WM.in_adv g ext (ZIface.zr_consumed zr))).
Proof.
  intros g ext fl z ds ds' zr WV ES DG FLR C0 OL OB.
  pose proof WV as (MD & SZ & SW & DR & W2 & (z0 & ds0 & ES0 & DV & GH & CK) & (b & os & q & EO & LO & BO & EQ & NX & QS & AO)
                    & (bi & bsi & EI & LI & BI & AI & NQ) & LBS).
  rewrite ES in ES0. injection ES0 as <- <-.
  assert (ZC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.RefDeflateRel.zcall_ok
                 (ZIface.mkZCall (WM.in_src g ext) (GS.gz_avail_out g) z)).
  { apply (comp_zcall_ok z ds); [exact DV| lia| rewrite LBS; lia| exact (comp_winv_bytes g ext bi bsi EI NQ BI)]. }
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvFacts.defl_gm_keep z ds (WM.in_src g ext)
              (GS.gz_avail_out g) fl ds' zr DV GH CK ZC FLR DG) as (DV' & GH' & CK' & _).
  clear DG ZC.
  set (c := ZIface.zr_consumed zr) in *. set (o := ZIface.zr_output zr) in *.
  assert (SPL : WM.zlen (WM.splice os q o) = WM.zlen os) by (apply comp_splice_len; unfold WM.zlen in *; lia).
  assert (SPB : Forall (fun x => 0 <= x < 256) (WM.splice os q o)) by (apply comp_splice_bytes; assumption).
  unfold comp_dupd, WM.in_adv. rewrite EQ. cbn [fst WM.ptr_off].
  split; [exact MD|]. split; [exact SZ|]. split; [exact SW|]. split; [exact DR|]. split; [exact W2|].
  split.
  { exists (ZIface.zr_strm zr), ds'. split; [reflexivity|]. split; [exact DV'|]. split; [exact GH'| exact CK']. }
  split.
  { exists b, (WM.splice os q o), (q + WM.zlen o).
    cbn [GS.gz_out GS.gz_set_strm GS.gz_set_out GS.gz_set_next_out GS.gz_set_avail_out GS.gz_set_avail_in
         GS.gz_set_next_in GS.gz_next_out GS.gz_next GS.gz_avail_out GS.gz_size WM.buf_set WM.buf_bytes].
    rewrite EO. cbn [WM.buf_set WM.buf_bytes].
    split; [reflexivity|]. split; [rewrite SPL; exact LO|]. split; [exact SPB|]. split; [reflexivity|].
    split; [unfold WM.zlen in *; lia|]. split; [unfold WM.zlen in *; lia|]. unfold WM.zlen in *; lia. }
  split.
  { exists bi, bsi.
    cbn [GS.gz_in GS.gz_set_strm GS.gz_set_out GS.gz_set_next_out GS.gz_set_avail_out GS.gz_set_avail_in
         GS.gz_set_next_in GS.gz_next_in GS.gz_avail_in GS.gz_want].
    split; [exact EI|]. split; [exact LI|]. split; [exact BI|]. split; [lia|].
    destruct NQ as [(qi & NQ & QI & QA)|((a & NQ) & BE)]; rewrite NQ; cbn [WM.ptr_add snd].
    - left. exists (qi + c). split; [reflexivity| lia].
    - right. split; [exists (a + c); reflexivity|]. unfold WM.zskip. apply forall_skipn_keep. exact BE. }
  pose proof LBS as LBS0.
  unfold WM.in_src.
  cbn [GS.gz_in GS.gz_set_strm GS.gz_set_out GS.gz_set_next_out GS.gz_set_avail_out GS.gz_set_avail_in
       GS.gz_set_next_in GS.gz_next_in GS.gz_avail_in].
  destruct NQ as [(qi & NQ & QI & QA)|((a & NQ) & BE)]; rewrite NQ; cbn [WM.ptr_add snd].
  - rewrite EI. cbn [WM.buf_bytes]. unfold WM.zfirst, WM.zskip. rewrite length_firstn, length_skipn.
    unfold WM.zlen in LI. lia.
  - unfold WM.in_src in LBS0. rewrite NQ in LBS0. cbv beta iota in LBS0. unfold WM.zfirst in LBS0.
    rewrite length_firstn in LBS0.
    unfold WM.zfirst, WM.zskip. rewrite length_firstn, length_skipn. lia.
Qed.

 
Lemma in_adv_buf_fst : forall g ext q k, GS.gz_next_in g = GS.GpBuf q ->
  fst (WM.in_adv (GS.gz_set_again 0 g) ext k)
  = GS.gz_set_avail_in (GS.gz_avail_in g - k) (GS.gz_set_next_in (GS.GpBuf (q + k)) (GS.gz_set_again 0 g)).
Proof. intros g ext q k E. destruct g. cbn in *. subst. reflexivity. Qed.

 
Lemma wz_unsigned : forall w : word, wz (bv_unsigned w) = w.
Proof.
  intros w. apply bv_eq. pose proof (bv_unsigned_in_range _ w) as R. unfold bv_modulus in R.
  rewrite unsigned_lit by lia. reflexivity.
Qed.

 
Lemma comp_wz_flush : forall (a1 : word) (fl : Z), bv_signed a1 = fl -> 0 <= fl -> a1 = wz fl.
Proof.
  intros a1 fl E H. rewrite (zb_signed a1) in E. pose proof (bv_unsigned_in_range _ a1) as R. unfold bv_modulus in R.
  destruct (Z.lt_ge_cases (bv_unsigned a1) (2^63)) as [L|L].
  - rewrite (proj2 (Z.ltb_lt _ _) L) in E. cbv iota in E. rewrite <- E. symmetry. apply wz_unsigned.
  - rewrite (proj2 (Z.ltb_ge _ _) L) in E. cbv iota in E. exfalso. clear - E H R. lia.
Qed.

 
Local Ltac zb_facts :=
  repeat match goal with
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (_ >? _) = true |- _ => rewrite Z.gtb_ltb in H; apply Z.ltb_lt in H
  | H : (_ >? _) = false |- _ => rewrite Z.gtb_ltb in H; apply Z.ltb_ge in H
  | H : (_ >=? _) = true |- _ => rewrite Z.geb_leb in H; apply Z.leb_le in H
  | H : (_ >=? _) = false |- _ => rewrite Z.geb_leb in H; apply Z.leb_gt in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
  end.

 
Lemma short_count_pos : forall w a, 2 <= w -> 1 <= SysState.short_count w a.
Proof.
  intros w a H. unfold SysState.short_count. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end; zb_facts; lia.
Qed.

 
Lemma sys_write_pos : forall s e fd src n, 1 <= n -> fst (fst (SysState.sys_write s e fd src n false)) <> 0.
Proof.
  intros s e fd src n Hn. unfold SysState.sys_write.
  destruct (SysState.tick s SysState.K_WRITE) as [en s1]. cbv zeta.
  destruct (SysState.desc_of s1 fd) as [dd|]; [|cbn; lia].
  repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end;
    repeat match goal with E : ?c = ?b, H : context [if ?c then _ else _] |- _ => rewrite E in H; cbv beta iota in H end;
    cbn [fst]; zb_facts; try (unfold SysState.MAX_RW_COUNT in *); try lia.
  all: match goal with |- SysState.short_count ?w ?a <> 0 => pose proof (short_count_pos w a ltac:(lia)); lia end.
Qed.

 
Lemma sys_write_errno_range : forall s e fd src n bn, -2^31 <= e < 2^31 ->
  -2^31 <= snd (fst (SysState.sys_write s e fd src n bn)) < 2^31.
Proof.
  intros s e fd src n bn He. unfold SysState.sys_write.
  destruct (SysState.tick s SysState.K_WRITE) as [en s1]. cbv zeta.
  destruct (SysState.desc_of s1 fd) as [dd|]; [| cbn; unfold SysState.EBADF; lia].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst snd];
    unfold SysState.EBADF, SysState.EFAULT, SysState.EINVAL, SysState.ENOSPC, SysState.EIO, SysState.EINTR,
      SysState.EAGAIN, SysState.EFBIG in *; lia.
Qed.

 
Lemma wr_direct_ghost : forall (f : nat) (g : GS.gzst) (ext : list Z) (gh : ZH.zgS) (ok : bool) (g' : GS.gzst)
    (e' : list Z) (gh' : ZH.zgS),
  WM.wr_direct (ZH.hooksS ZHooksD.G0) f g ext gh = Prog.MRet ((ok, g', e'), gh') ->
  ZH.gs_log gh' = ZH.gs_log gh /\ ZH.gs_sched32 gh' = ZH.gs_sched32 gh /\ ZH.gs_cfg gh' = ZH.gs_cfg gh
  /\ (ok = false -> -2^31 <= ZH.gs_errno gh' < 2^31).
Proof.
  induction f as [|f IH]; intros g ext gh ok g' e' gh' E.
  - cbn in E. injection E as <- _ _ <-.
    split; [| split; [| split]]; try reflexivity. intros H; discriminate H.
  - destruct (Z.eq_dec (GS.gz_avail_in g) 0) as [Z0|NZ].
    + cbn [WM.wr_direct] in E. rewrite Z0 in E. cbn in E. injection E as <- _ _ <-.
      split; [| split; [| split]]; try reflexivity. intros H; discriminate H.
    + rewrite (wr_direct_step f g ext gh NZ) in E. cbv zeta in E.
      pose proof (sys_write_errno_range (ZH.gs_sys gh) 0 (GS.gz_fd g)
                    (WM.zfirst (Z.min (GS.gz_avail_in g) WM.WMAX) (WM.in_src g ext))
                    (Prelim.zlength (WM.zfirst (Z.min (GS.gz_avail_in g) WM.WMAX) (WM.in_src g ext))) false
                    ltac:(lia)) as ER.
      revert E ER. destruct (SysState.sys_write _ _ _ _ _ _) as [[r e1] s1]. intros E ER. cbn [fst snd] in ER.
      revert E. destruct (r <? 0); intros E.
      * injection E as <- _ _ <-. cbn. split; [| split; [| split]]; try reflexivity. intros _. exact ER.
      * revert E. destruct (WM.in_adv (GS.gz_set_again 0 g) ext r) as [g2 ext2]. intros E.
        destruct (IH _ _ _ _ _ _ _ E) as (L1 & S1 & C1 & R1). cbn in L1, S1, C1.
        split; [| split; [| split]]; [exact L1| exact S1| exact C1| exact R1].
Qed.

 
Lemma wr_out_errno : forall (f : nat) (g : GS.gzst) (gh : ZH.zgS) (ok : bool) (g' : GS.gzst) (gh' : ZH.zgS),
  WM.wr_out (ZH.hooksS ZHooksD.G0) f g gh = Prog.MRet ((ok, g'), gh') -> ok = false -> -2^31 <= ZH.gs_errno gh' < 2^31.
Proof.
  induction f as [|f IH]; intros g gh ok g' gh' E.
  - cbn in E. injection E as <- _ _. intros H; discriminate H.
  - destruct (Z_lt_le_dec (wnx g) (wno g)) as [LT|GE].
    + rewrite (wr_out_step f g gh LT) in E. cbv zeta in E.
      match type of E with context [SysState.sys_write ?s ?e ?fd ?src ?n ?bn] =>
        pose proof (sys_write_errno_range s e fd src n bn ltac:(lia)) as ER end.
      revert E ER. destruct (SysState.sys_write _ _ _ _ _ _) as [[r e1] s1]. intros E ER. cbn [fst snd] in ER.
      revert E. destruct (r <? 0); intros E.
      * injection E as _ _ <-. intros _. cbn. exact ER.
      * exact (IH _ _ _ _ _ E).
    + rewrite (wr_out_done f g gh GE) in E. injection E as <- _ _. intros H; discriminate H.
Qed.
Lemma dloop_errno : forall (f : nat) (g : GS.gzst) (ext : list Z) (fl rt : Z) (gh : ZH.zgS) (rt' : Z) (g' : GS.gzst)
    (e' : list Z) (gh' : ZH.zgS),
  WM.dloop (ZH.hooksS ZHooksD.G0) f g ext fl rt gh = Prog.MRet ((WM.CoWrite rt', g', e'), gh') ->
  -2^31 <= ZH.gs_errno gh' < 2^31.
Proof.
  induction f as [|f IH]; intros g ext fl rt gh rt' g' e' gh' E.
  - cbn in E. discriminate E.
  - destruct (dl_need g fl rt) eqn:N.
    + destruct (wr_out_mret (S (Z.to_nat (wno g - wnx g))) g gh) as (ok & g1 & gh1 & W & _).
      rewrite (dloop_wr f g ext fl rt gh ok g1 gh1 N W) in E. revert E.
      destruct ok; intros E.
      * unfold dl_defl in E. revert E. destruct (WM.defl_step (comp_g2 g1) ext fl) as [[[g3 e3] rc] made].
        cbv beta iota. intros E. revert E.
        destruct (rc =? WM.ZW_STREAM_ERROR); intros E; cbv iota in E; [discriminate E|].
        revert E. destruct (made =? 0); intros E; cbv iota in E; [discriminate E|].
        exact (IH _ _ _ _ _ _ _ _ _ E).
      * cbv iota in E. injection E as _ _ _ <-. exact (wr_out_errno _ _ _ _ _ _ W eq_refl).
    + rewrite (dloop_nowr f g ext fl rt gh N) in E. unfold dl_defl in E. revert E.
      destruct (WM.defl_step (comp_g2 g) ext fl) as [[[g3 e3] rc] made]. cbv beta iota. intros E. revert E.
      destruct (rc =? WM.ZW_STREAM_ERROR); intros E; cbv iota in E; [discriminate E|].
      revert E. destruct (made =? 0); intros E; cbv iota in E; [discriminate E|].
      exact (IH _ _ _ _ _ _ _ _ _ E).
Qed.

 
Lemma lfr_gz_error_ret : forall (g1 : GS.gzst) (err : Z) (msg : option (list Z)) (rest : GS.gzst -> Z * GS.gzst * list Z),
  GzRunFacts.gz_lfr ZHooksD.G0
    (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g1 err msg) (fun g2 => ZIface.sret (rest g2))).
Proof.
  intros g1 err msg rest. apply GzRunFacts.gz_lfr_bind; [| intros a; apply GzRunFacts.gz_lfr_ret].
  unfold GzErrorS.gz_error_h. apply GzRunFacts.gz_lfr_bind.
  - unfold GzErrorS.gz_msg_free_h.
    match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x end;
      [apply GzRunFacts.gz_lfr_free| apply GzRunFacts.gz_lfr_ret].
  - intros _. destruct msg as [s|]; [| apply GzRunFacts.gz_lfr_ret].
    match goal with |- context [if ?c then _ else _] => destruct c end; [apply GzRunFacts.gz_lfr_ret|].
    apply GzRunFacts.gz_lfr_bind; [apply GzRunFacts.gz_lfr_malloc| intros r; apply GzRunFacts.gz_lfr_ret].
Qed.

 
Definition run_ok {A : Type} (m : ZH.gzhooks ZH.zgS -> ZIface.SM ZH.zgS A) : Prop :=
  forall gh, exists a gh', m (ZH.hooksS ZHooksD.G0) gh = Prog.MRet (a, gh')
    /\ ZH.gs_sched32 gh' = ZH.gs_sched32 gh /\ ZH.gs_cfg gh' = ZH.gs_cfg gh.
Lemma run_ok_ret : forall {A : Type} (a : A), run_ok (fun _ => ZIface.sret a).
Proof. intros A a gh. exists a, gh. split; [reflexivity| split; reflexivity]. Qed.
Lemma run_ok_bind : forall {A B : Type} (m : ZH.gzhooks ZH.zgS -> ZIface.SM ZH.zgS A)
    (k : A -> ZH.gzhooks ZH.zgS -> ZIface.SM ZH.zgS B),
  run_ok m -> (forall a, run_ok (k a)) -> run_ok (fun hk => ZIface.sbind (m hk) (fun a => k a hk)).
Proof.
  intros A B m k Hm Hk gh. destruct (Hm gh) as (a & gh1 & E1 & S1 & C1). destruct (Hk a gh1) as (b & gh2 & E2 & S2 & C2).
  exists b, gh2. split; [| split; [rewrite S2; exact S1| rewrite C2; exact C1]].
  unfold ZIface.sbind. rewrite E1. exact E2.
Qed.
Lemma run_ok_free : forall b, run_ok (fun hk => ZH.gh_free hk b).
Proof. intros b gh. eexists _, _. split; [reflexivity| split; reflexivity]. Qed.
Lemma run_ok_malloc : forall n, run_ok (fun hk => ZH.gh_malloc hk n).
Proof.
  intros n gh. cbn [ZH.gh_malloc ZH.hooksS]. unfold ZH.tramp_alloc. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end;
    eexists _, _; (split; [reflexivity| split; reflexivity]).
Qed.

 
Lemma gz_error_ret_run : forall (g1 : GS.gzst) (err : Z) (msg : option (list Z))
    (rest : GS.gzst -> Z * GS.gzst * list Z),
  run_ok (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g1 err msg) (fun g2 => ZIface.sret (rest g2))).
Proof.
  intros g1 err msg rest. apply run_ok_bind; [| intros a; apply run_ok_ret].
  unfold GzErrorS.gz_error_h. apply run_ok_bind.
  - unfold GzErrorS.gz_msg_free_h.
    match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x end;
      [apply run_ok_free| apply run_ok_ret].
  - intros _. destruct msg as [s|]; [| apply run_ok_ret].
    match goal with |- context [if ?c then _ else _] => destruct c end; [apply run_ok_ret|].
    apply run_ok_bind; [apply run_ok_malloc| intros r; apply run_ok_ret].
Qed.



Lemma gz_error_h_run : forall (g1 : GS.gzst) (err : Z) (msg : option (list Z)),
  run_ok (fun hk => GzErrorS.gz_error_h hk g1 err msg).
Proof.
  intros g1 err msg. unfold GzErrorS.gz_error_h. apply run_ok_bind.
  - unfold GzErrorS.gz_msg_free_h.
    match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x end;
      [apply run_ok_free| apply run_ok_ret].
  - intros _. destruct msg as [s|]; [| apply run_ok_ret].
    match goal with |- context [if ?c then _ else _] => destruct c end; [apply run_ok_ret|].
    apply run_ok_bind; [apply run_ok_malloc| intros r; apply run_ok_ret].
Qed.
 
Lemma gzc_mbind_ret_inv : forall {A B : Type} (m : Prog.M A) (f : A -> Prog.M B) (b : B),
  Prog.mbind m f = Prog.MRet b -> exists a, m = Prog.MRet a /\ f a = Prog.MRet b.
Proof.
  intros A B m f b E. destruct m; cbn in E; try discriminate.
  eexists; split; [reflexivity| exact E].
Qed.
Lemma gz_error_h_result : forall (g1 : GS.gzst) (err : Z) (msg : option (list Z)) (gh : ZH.zgS) (a : GS.gzst)
    (gh' : ZH.zgS),
  GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) g1 err msg gh = Prog.MRet (a, gh') ->
  exists alloc, a = GS.gz_error_m g1 err msg alloc.
Proof.
  intros g1 err msg gh a gh' E. unfold GzErrorS.gz_error_h, ZIface.sbind in E. cbv beta in E.
  apply gzc_mbind_ret_inv in E. destruct E as ([u gh1] & _ & E). cbn [fst snd] in E.
  destruct msg as [s|].
  - destruct (err =? ZIface.Z_MEM_ERROR).
    + unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. exists None; reflexivity.
    + cbv beta iota in E. apply gzc_mbind_ret_inv in E. destruct E as ([r gh2] & _ & E). cbn [fst snd] in E.
      unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. exists (option_map fst r); reflexivity.
  - unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. exists None; reflexivity.
Qed.

 
Lemma comp_x_direrr : forall (g : GS.gzst) (ext : list Z) (flush : Z) (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj)
    (gf : GS.gzst) (ef : list Z) (gh1 : ZH.zgS),
  GS.gz_size g <> 0 -> GS.gz_direct g <> 0 ->
  WM.wr_direct (ZH.hooksS ZHooksD.G0) (S (Z.to_nat (GS.gz_avail_in g))) g ext (ZH.gs0 d)
    = Prog.MRet ((false, gf, ef), gh1) ->
  WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g ext flush (ZH.gs0 d)
  = ZIface.sbind (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)
                    (if ZH.gs_errno gh1 =? WM.EAGAIN_W then GS.gz_set_again 1 gf else gf) WM.ZW_ERRNO
                    (Some (StrError.strerror_m (ZH.gs_errno gh1))))
      (fun g2 => ZIface.sret (-1, g2, ef)) gh1.
Proof.
  intros g ext flush d gf ef gh1 SZ DR WD.
  unfold WM.gz_comp_x.
  destruct (Z.eqb_spec (GS.gz_size g) 0) as [E|_]; [contradiction|].
  cbn -[WM.wr_direct WM.gz_comp_tail ZH.hooksS ZH.gs0 GzErrorS.gz_error_h WM.werr].
  destruct (Z.eqb_spec (GS.gz_direct g) 0) as [E|_]; [contradiction|].
  cbn -[WM.wr_direct WM.gz_comp_tail ZH.hooksS ZH.gs0 GzErrorS.gz_error_h WM.werr].
  unfold ZIface.sbind at 1. cbv beta. rewrite WD. reflexivity.
Qed.



Lemma comp_x_deflok : forall (g : GS.gzst) (ext : list Z) (flush : Z) (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj)
    (gf : GS.gzst) (ef : list Z) (gh1 : ZH.zgS),
  GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g = 0 ->
  negb (GS.gz_reset g =? 0) && (GS.gz_avail_in g =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
  WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g)) (comp_g0 g) ext flush 0 (ZH.gs0 d) = Prog.MRet ((WM.CoOk, gf, ef), gh1) ->
  WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g ext flush (ZH.gs0 d)
  = Prog.MRet ((0, if flush =? WM.ZW_FINISH then GS.gz_set_reset 1 gf else gf, ef), gh1).
Proof.
  intros g ext flush d gf ef gh1 SZ DR FN RS DL.
  unfold WM.gz_comp_x.
  destruct (Z.eqb_spec (GS.gz_size g) 0) as [E|_]; [contradiction|].
  cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS ZH.gs0 GzErrorS.gz_error_h WM.werr].
  rewrite DR, FN. cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS ZH.gs0 GzErrorS.gz_error_h WM.werr].
  unfold WM.gz_comp_tail. rewrite RS. cbn -[WM.dloop ZH.hooksS ZH.gs0 GzErrorS.gz_error_h].
  try (unfold ZIface.sbind at 1). cbv beta.
  match goal with |- context [WM.dloop ?h ?n ?g1 ?e ?f ?r ?s] =>
    replace (WM.dloop h n g1 e f r s) with (Prog.MRet ((WM.CoOk, gf, ef), gh1)) by (symmetry; exact DL) end.
  reflexivity.
Qed.



Lemma comp_x_deflcor : forall (g : GS.gzst) (ext : list Z) (flush : Z) (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj)
    (gf : GS.gzst) (ef : list Z) (gh1 : ZH.zgS),
  GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g = 0 ->
  negb (GS.gz_reset g =? 0) && (GS.gz_avail_in g =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
  WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g)) (comp_g0 g) ext flush 0 (ZH.gs0 d) = Prog.MRet ((WM.CoCorrupt, gf, ef), gh1) ->
  WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g ext flush (ZH.gs0 d)
  = ZIface.sbind (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) gf WM.ZW_STREAM_ERROR (Some WM.MSG_CORRUPT))
      (fun g2 => ZIface.sret (-1, g2, ef)) gh1.
Proof.
  intros g ext flush d gf ef gh1 SZ DR FN RS DL.
  unfold WM.gz_comp_x.
  destruct (Z.eqb_spec (GS.gz_size g) 0) as [E|_]; [contradiction|].
  cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS ZH.gs0 GzErrorS.gz_error_h WM.werr].
  rewrite DR, FN. cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS ZH.gs0 GzErrorS.gz_error_h WM.werr].
  unfold WM.gz_comp_tail. rewrite RS. cbn -[WM.dloop ZH.hooksS ZH.gs0 GzErrorS.gz_error_h].
  try (unfold ZIface.sbind at 1). cbv beta.
  match goal with |- context [WM.dloop ?h ?n ?g1 ?e ?f ?r ?s] =>
    replace (WM.dloop h n g1 e f r s) with (Prog.MRet ((WM.CoCorrupt, gf, ef), gh1)) by (symmetry; exact DL) end.
  reflexivity.
Qed.



Definition comp_wrg (fl rt e : Z) (g : GS.gzst) : GS.gzst :=
  let g1 := if e =? WM.EAGAIN_W then GS.gz_set_again 1 g else g in
  if fl =? WM.ZW_FINISH then (if rt =? WM.ZW_STREAM_END then GS.gz_set_reset 1 g1 else GS.gz_set_finish 1 g1) else g1.
Lemma comp_wrg_fields : forall fl rt e g,
  gz_samex g (comp_wrg fl rt e g) /\ GS.gz_next_in (comp_wrg fl rt e g) = GS.gz_next_in g
  /\ GS.gz_avail_in (comp_wrg fl rt e g) = GS.gz_avail_in g.
Proof.
  intros fl rt e g. unfold comp_wrg, gz_samex.
  destruct (e =? WM.EAGAIN_W), (fl =? WM.ZW_FINISH), (rt =? WM.ZW_STREAM_END); repeat split.
Qed.



Lemma comp_x_deflwr : forall (g : GS.gzst) (ext : list Z) (flush : Z) (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj)
    (rt : Z) (gf : GS.gzst) (ef : list Z) (gh1 : ZH.zgS),
  GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g = 0 ->
  negb (GS.gz_reset g =? 0) && (GS.gz_avail_in g =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
  WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g)) (comp_g0 g) ext flush 0 (ZH.gs0 d) = Prog.MRet ((WM.CoWrite rt, gf, ef), gh1) ->
  WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g ext flush (ZH.gs0 d)
  = ZIface.sbind (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) (comp_wrg flush rt (ZH.gs_errno gh1) gf) WM.ZW_ERRNO
                    (Some (StrError.strerror_m (ZH.gs_errno gh1))))
      (fun g2 => ZIface.sret (-1, g2, ef)) gh1.
Proof.
  intros g ext flush d rt gf ef gh1 SZ DR FN RS DL.
  unfold WM.gz_comp_x.
  destruct (Z.eqb_spec (GS.gz_size g) 0) as [E|_]; [contradiction|].
  cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS ZH.gs0 GzErrorS.gz_error_h WM.werr].
  rewrite DR, FN. cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS ZH.gs0 GzErrorS.gz_error_h WM.werr].
  unfold WM.gz_comp_tail. rewrite RS. cbn -[WM.dloop ZH.hooksS ZH.gs0 GzErrorS.gz_error_h].
  try (unfold ZIface.sbind at 1). cbv beta.
  match goal with |- context [WM.dloop ?h ?n ?g1 ?e ?f ?r ?s] =>
    replace (WM.dloop h n g1 e f r s) with (Prog.MRet ((WM.CoWrite rt, gf, ef), gh1)) by (symmetry; exact DL) end.
  reflexivity.
Qed.

 
Lemma comp_x_fin1S : forall (g : GS.gzst) (ext : list Z) (s : ZH.zgS),
  GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g <> 0 -> GS.gz_avail_in g = 0 ->
  WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g ext
    WM.ZW_FINISH s
  = WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
      (GS.gz_set_finish 0 g) ext WM.ZW_FINISH s.
Proof.
  intros g ext s SZ DR FN A0.
  unfold WM.gz_comp_x. cbn [GS.gz_size GS.gz_set_finish].
  destruct (Z.eqb_spec (GS.gz_size g) 0) as [E|_]; [contradiction|].
  cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS GzErrorS.gz_error_h WM.werr].
  rewrite DR. cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS GzErrorS.gz_error_h WM.werr].
  replace (GS.gz_finish g =? 0) with false by (symmetry; apply Z.eqb_neq; exact FN).
  rewrite A0. cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS GzErrorS.gz_error_h WM.werr].
  reflexivity.
Qed.

 
Lemma comp_x_tail : forall (g : GS.gzst) (ext : list Z) (flush : Z) (s : ZH.zgS),
  GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g = 0 ->
  WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g ext flush s
  = WM.gz_comp_tail (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g ext flush s.
Proof.
  intros g ext flush s SZ DR FN.
  unfold WM.gz_comp_x.
  destruct (Z.eqb_spec (GS.gz_size g) 0) as [E|_]; [contradiction|].
  cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS GzErrorS.gz_error_h WM.werr].
  rewrite DR, FN. cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS GzErrorS.gz_error_h WM.werr].
  reflexivity.
Qed.



Lemma comp_x_finN : forall (g : GS.gzst) (ext : list Z) (flush : Z) (s : ZH.zgS),
  GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g <> 0 ->
  (GS.gz_avail_in g =? 0) && (flush =? WM.ZW_FINISH) = false ->
  WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g ext flush s
  = ZIface.sbind
      (WM.gz_comp_tail (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
         (GS.gz_set_avail_in 0 (GS.gz_set_finish 0 g)) [] WM.ZW_FINISH)
      (fun rf => let '(r1, g1, _) := rf in
                 if r1 =? -1 then ZIface.sret (-1, GS.gz_set_avail_in (GS.gz_avail_in g) g1, ext)
                 else WM.gz_comp_tail (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0))
                        StrError.strerror_m (GS.gz_set_avail_in (GS.gz_avail_in g) g1) ext flush) s.
Proof.
  intros g ext flush s SZ DR FN NS.
  unfold WM.gz_comp_x.
  destruct (Z.eqb_spec (GS.gz_size g) 0) as [E|_]; [contradiction|].
  cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS GzErrorS.gz_error_h WM.werr].
  rewrite DR. cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS GzErrorS.gz_error_h WM.werr].
  replace (GS.gz_finish g =? 0) with false by (symmetry; apply Z.eqb_neq; exact FN).
  cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS GzErrorS.gz_error_h WM.werr].
  try unfold WM.ZW_FINISH in *. rewrite NS. reflexivity.
Qed.

 
Lemma wr_out_tick : forall (f : nat) (g : GS.gzst) (gh : ZH.zgS) (ok : bool) (g' : GS.gzst) (gh' : ZH.zgS),
  WM.wr_out (ZH.hooksS ZHooksD.G0) f g gh = Prog.MRet ((ok, g'), gh') -> ZH.gs_tick gh' = ZH.gs_tick gh.
Proof.
  induction f as [|f IH]; intros g gh ok g' gh' E.
  - cbn in E. injection E as _ _ <-. reflexivity.
  - destruct (Z_lt_le_dec (wnx g) (wno g)) as [LT|GE].
    + rewrite (wr_out_step f g gh LT) in E. cbv zeta in E. revert E.
      destruct (SysState.sys_write _ _ _ _ _ _) as [[r e1] s1]. cbv beta iota. intros E. revert E.
      destruct (r <? 0); intros E.
      * injection E as _ _ <-. reflexivity.
      * exact (IH _ _ _ _ _ E).
    + rewrite (wr_out_done f g gh GE) in E. injection E as _ _ <-. reflexivity.
Qed.
Lemma dloop_tick : forall (f : nat) (g : GS.gzst) (ext : list Z) (fl rt : Z) (gh : ZH.zgS) r (gh' : ZH.zgS),
  WM.dloop (ZH.hooksS ZHooksD.G0) f g ext fl rt gh = Prog.MRet (r, gh') -> ZH.gs_tick gh' = ZH.gs_tick gh.
Proof.
  induction f as [|f IH]; intros g ext fl rt gh r gh' E.
  - cbn in E. injection E as _ <-. reflexivity.
  - destruct (dl_need g fl rt) eqn:N.
    + destruct (wr_out_mret (S (Z.to_nat (wno g - wnx g))) g gh) as (ok & g1 & gh1 & W & _).
      pose proof (wr_out_tick _ _ _ _ _ _ W) as TW.
      rewrite (dloop_wr f g ext fl rt gh ok g1 gh1 N W) in E. revert E.
      destruct ok; intros E.
      * unfold dl_defl in E. revert E. destruct (WM.defl_step (comp_g2 g1) ext fl) as [[[g3 e3] rc] made].
        cbv beta iota. intros E. revert E.
        destruct (rc =? WM.ZW_STREAM_ERROR); intros E; cbv iota in E; [injection E as _ <-; exact TW|].
        revert E. destruct (made =? 0); intros E; cbv iota in E; [injection E as _ <-; exact TW|].
        rewrite (IH _ _ _ _ _ _ _ E). exact TW.
      * cbv iota in E. injection E as _ <-. exact TW.
    + rewrite (dloop_nowr f g ext fl rt gh N) in E. unfold dl_defl in E. revert E.
      destruct (WM.defl_step (comp_g2 g) ext fl) as [[[g3 e3] rc] made]. cbv beta iota. intros E. revert E.
      destruct (rc =? WM.ZW_STREAM_ERROR); intros E; cbv iota in E; [injection E as _ <-; reflexivity|].
      revert E. destruct (made =? 0); intros E; cbv iota in E; [injection E as _ <-; reflexivity|].
      exact (IH _ _ _ _ _ _ _ E).
Qed.
Lemma fin_g2 : forall g, GS.gz_finish (comp_g2 g) = GS.gz_finish g.
Proof. intros g. unfold comp_g2. destruct (GS.gz_avail_out g =? 0); reflexivity. Qed.
Lemma wr_out_fin : forall (f : nat) (g : GS.gzst) (gh : ZH.zgS) (ok : bool) (g' : GS.gzst) (gh' : ZH.zgS),
  WM.wr_out (ZH.hooksS ZHooksD.G0) f g gh = Prog.MRet ((ok, g'), gh') -> GS.gz_finish g' = GS.gz_finish g.
Proof.
  induction f as [|f IH]; intros g gh ok g' gh' E.
  - cbn in E. injection E as _ <- _. reflexivity.
  - destruct (Z_lt_le_dec (wnx g) (wno g)) as [LT|GE].
    + rewrite (wr_out_step f g gh LT) in E. cbv zeta in E. revert E.
      destruct (SysState.sys_write _ _ _ _ _ _) as [[r e1] s1]. cbv beta iota. intros E. revert E.
      destruct (r <? 0); intros E.
      * injection E as _ <- _. reflexivity.
      * exact (IH _ _ _ _ _ E).
    + rewrite (wr_out_done f g gh GE) in E. injection E as _ <- _. reflexivity.
Qed.
Lemma defl_step_fin : forall (g : GS.gzst) (ext : list Z) (fl : Z) (g' : GS.gzst) (e' : list Z) (rc mk : Z),
  WM.defl_step g ext fl = (g', e', rc, mk) -> GS.gz_finish g' = GS.gz_finish g.
Proof.
  intros g ext fl g' e' rc mk E. unfold WM.defl_step, WM.in_adv in E. revert E.
  destruct (GS.gz_strm g) as [|z ds|z s0]; cbv beta iota.
  - intros E. injection E as <- _ _ _. reflexivity.
  - destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm _ _ _ _) as [ds' zr].
    cbv beta iota zeta. intros E. injection E as <- _ _ _. reflexivity.
  - intros E. injection E as <- _ _ _. reflexivity.
Qed.
Lemma dloop_fin : forall (f : nat) (g : GS.gzst) (ext : list Z) (fl rt : Z) (gh : ZH.zgS) (co : WM.cout)
    (g' : GS.gzst) (e' : list Z) (gh' : ZH.zgS),
  WM.dloop (ZH.hooksS ZHooksD.G0) f g ext fl rt gh = Prog.MRet ((co, g', e'), gh') -> GS.gz_finish g' = GS.gz_finish g.
Proof.
  induction f as [|f IH]; intros g ext fl rt gh co g' e' gh' E.
  - cbn in E. injection E as _ <- _ _. reflexivity.
  - destruct (dl_need g fl rt) eqn:N.
    + destruct (wr_out_mret (S (Z.to_nat (wno g - wnx g))) g gh) as (ok & g1 & gh1 & W & _).
      pose proof (wr_out_fin _ _ _ _ _ _ W) as KW.
      rewrite (dloop_wr f g ext fl rt gh ok g1 gh1 N W) in E. revert E.
      destruct ok; intros E.
      * unfold dl_defl in E. revert E.
        destruct (WM.defl_step (comp_g2 g1) ext fl) as [[[g3 e3] rc] made] eqn:DS. cbv beta iota. intros E.
        assert (K3 : GS.gz_finish g3 = GS.gz_finish g)
          by (rewrite (defl_step_fin _ _ _ _ _ _ _ DS), fin_g2; exact KW).
        revert E. destruct (rc =? WM.ZW_STREAM_ERROR); intros E; cbv iota in E; [injection E as _ <- _ _; exact K3|].
        revert E. destruct (made =? 0); intros E; cbv iota in E; [injection E as _ <- _ _; exact K3|].
        rewrite (IH _ _ _ _ _ _ _ _ _ E). exact K3.
      * cbv iota in E. injection E as _ <- _ _. exact KW.
    + rewrite (dloop_nowr f g ext fl rt gh N) in E. unfold dl_defl in E. revert E.
      destruct (WM.defl_step (comp_g2 g) ext fl) as [[[g3 e3] rc] made] eqn:DS. cbv beta iota. intros E.
      assert (K3 : GS.gz_finish g3 = GS.gz_finish g) by (rewrite (defl_step_fin _ _ _ _ _ _ _ DS), fin_g2; reflexivity).
      revert E. destruct (rc =? WM.ZW_STREAM_ERROR); intros E; cbv iota in E; [injection E as _ <- _ _; exact K3|].
      revert E. destruct (made =? 0); intros E; cbv iota in E; [injection E as _ <- _ _; exact K3|].
      rewrite (IH _ _ _ _ _ _ _ _ _ E). exact K3.
Qed.
Lemma comp_g0_fin : forall g, GS.gz_finish (comp_g0 g) = GS.gz_finish g.
Proof.
  intros g. unfold comp_g0, WM.reset_strm. destruct (GS.gz_reset g =? 0); [reflexivity|].
  destruct (GS.gz_strm g) as [|z ds|z s]; [reflexivity| |reflexivity].
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.deflateReset14_m ds (ZIface.mkZCall [] 0 z)) as [ds' zr].
  reflexivity.
Qed.
 
Lemma err_ret_m1 : forall (g1 : GS.gzst) (err : Z) (msg : option (list Z)) (ef : list Z) (gh : ZH.zgS) (r : Z)
    (G : GS.gzst) (e : list Z) (gh' : ZH.zgS),
  ZIface.sbind (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) g1 err msg) (fun g2 => ZIface.sret (-1, g2, ef)) gh
  = Prog.MRet ((r, G, e), gh') -> r = -1.
Proof.
  intros g1 err msg ef gh r G e gh' E. unfold ZIface.sbind in E.
  apply gzc_mbind_ret_inv in E. destruct E as ([a gh2] & _ & E). cbn [fst snd] in E.
  unfold ZIface.sret in E. injection E as <- _ _ _. reflexivity.
Qed.


Lemma nest_ok : forall (g : GS.gzst) (d : DS) (r : Z) (G : GS.gzst) (e : list Z) (gh' : ZH.zgS),
  GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g = 0 ->
  WM.gz_comp_tail (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g []
    WM.ZW_FINISH (ZH.gs0 d) = Prog.MRet ((r, G, e), gh') -> r <> -1 ->
  r = 0 /\ ZH.gs_log gh' = [] /\ ZH.gs_tick gh' = DState.d_alloc_n d /\ ZH.gs_sched32 gh' = DState.d_sched32 d
  /\ ZH.gs_cfg gh' = DState.d_cfg d /\ GS.gz_finish G = 0.
Proof.
  intros g d r G e gh' SZ DR FN RUN RN.
  rewrite <- (comp_x_tail g [] WM.ZW_FINISH (ZH.gs0 d) SZ DR FN) in RUN.
  assert (RS : negb (GS.gz_reset g =? 0) && (GS.gz_avail_in g =? 0) && (WM.ZW_FINISH =? WM.ZW_NO_FLUSH) = false)
    by (destruct (negb (GS.gz_reset g =? 0)), (GS.gz_avail_in g =? 0); reflexivity).
  destruct (dloop_mret (WM.dfuel (comp_g0 g)) (comp_g0 g) [] WM.ZW_FINISH 0 (ZH.gs0 d)) as ([[co gf] ef] & gh1 & DL & _).
  pose proof (dloop_sc _ _ _ _ _ _ _ _ DL) as (S1 & C1 & L1).
  pose proof (dloop_tick _ _ _ _ _ _ _ _ DL) as T1.
  pose proof (dloop_fin _ _ _ _ _ _ _ _ _ _ DL) as F1. rewrite comp_g0_fin, FN in F1.
  destruct co as [|rt|].
  - rewrite (comp_x_deflok g [] WM.ZW_FINISH d gf ef gh1 SZ DR FN RS DL) in RUN.
    injection RUN as <- <- _ <-.
    split; [reflexivity|]. split; [exact L1|]. split; [exact T1|]. split; [exact S1|]. split; [exact C1|].
    exact F1.
  - rewrite (comp_x_deflwr g [] WM.ZW_FINISH d rt gf ef gh1 SZ DR FN RS DL) in RUN.
    exfalso. exact (RN (err_ret_m1 _ _ _ _ _ _ _ _ _ RUN)).
  - rewrite (comp_x_deflcor g [] WM.ZW_FINISH d gf ef gh1 SZ DR FN RS DL) in RUN.
    exfalso. exact (RN (err_ret_m1 _ _ _ _ _ _ _ _ _ RUN)).
Qed.
 
Lemma wok_fa0 : forall g, WM.gz_wok g -> GS.gz_size g <> 0 -> WM.gz_wok (GS.gz_set_avail_in 0 (GS.gz_set_finish 0 g)).
Proof.
  intros g W SZ. pose proof W as (M & W1 & W2 & D & S & A & R & F & Z0 & ZN).
  refine (conj M (conj W1 (conj W2 (conj D (conj S (conj A (conj R (conj (or_introl eq_refl) (conj _ _))))))))).
  - intros H. exfalso. exact (SZ H).
  - intros _. destruct (ZN SZ) as (SZW & IN & HP & D1 & D0).
    split; [exact SZW|]. split; [exact IN|]. split; [| split; [exact D1| exact D0]].
    destruct HP as [(A0 & H)|(q & Eq & Q0 & AP & QA)].
    + left. split; [reflexivity| exact H].
    + left. split; [reflexivity|]. right. exists q. split; [exact Eq|].
      change (0 <= q <= 2 * GS.gz_want g). clear - Q0 AP QA SZW. lia.
Qed.
 
Lemma wokc_restore : forall g G, GzWokC.gz_wokc G -> GzWokC.gz_wokc g -> GS.gz_size g <> 0 ->
  GS.gz_size G = GS.gz_size g -> GS.gz_want G = GS.gz_want g -> GS.gz_next_in G = GS.gz_next_in g ->
  GzWokC.gz_wokc (GS.gz_set_avail_in (GS.gz_avail_in g) G).
Proof.
  intros g G WG Wg SZ ES EW ENI.
  pose proof WG as (M & W1 & W2 & D & S & A & R & F & Z0 & ZN).
  assert (SZG : GS.gz_size G <> 0) by (rewrite ES; exact SZ).
  pose proof Wg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZNg). destruct (ZNg SZ) as (_ & _ & HPg & _ & _).
  refine (conj M (conj W1 (conj W2 (conj D (conj S (conj A (conj R (conj F (conj _ _))))))))).
  - intros H. exfalso. exact (SZG H).
  - intros _. destruct (ZN SZG) as (SZW & IN & _ & D1 & D0).
    split; [exact SZW|]. split; [exact IN|]. split; [| split; [exact D1| exact D0]].
    destruct HPg as [(a & Ea)|[(A0 & q & Eq & Q)|(q & Eq & Q0 & AP & QA)]].
    + left. exists a. change (GS.gz_next_in G = GS.GpAt a). rewrite ENI. exact Ea.
    + right. left. split; [exact A0|]. exists q.
      split; [change (GS.gz_next_in G = GS.GpBuf q); rewrite ENI; exact Eq|].
      change (0 <= q <= 2 * GS.gz_want G). rewrite EW. exact Q.
    + right. right. exists q. split; [change (GS.gz_next_in G = GS.GpBuf q); rewrite ENI; exact Eq|].
      split; [exact Q0|]. split; [exact AP|]. change (q + GS.gz_avail_in g <= 2 * GS.gz_want G). rewrite EW. exact QA.
Qed.
Lemma wok_restore : forall g G, WM.gz_wok G -> WM.gz_wok g -> GS.gz_size g <> 0 ->
  GS.gz_size G = GS.gz_size g -> GS.gz_want G = GS.gz_want g -> GS.gz_next_in G = GS.gz_next_in g ->
  WM.gz_wok (GS.gz_set_avail_in (GS.gz_avail_in g) G).
Proof.
  intros g G WG Wg SZ ES EW ENI.
  pose proof WG as (M & W1 & W2 & D & S & A & R & F & Z0 & ZN).
  assert (SZG : GS.gz_size G <> 0) by (rewrite ES; exact SZ).
  pose proof Wg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZNg). destruct (ZNg SZ) as (_ & _ & HPg & _ & _).
  refine (conj M (conj W1 (conj W2 (conj D (conj S (conj A (conj R (conj F (conj _ _))))))))).
  - intros H. exfalso. exact (SZG H).
  - intros _. destruct (ZN SZG) as (SZW & IN & _ & D1 & D0).
    split; [exact SZW|]. split; [exact IN|]. split; [| split; [exact D1| exact D0]].
    destruct HPg as [(A0 & [Ea|(q & Eq & Q)])|(q & Eq & Q0 & AP & QA)].
    + left. split; [exact A0|]. left. change (GS.gz_next_in G = GS.GpAt 0). rewrite ENI. exact Ea.
    + left. split; [exact A0|]. right. exists q.
      split; [change (GS.gz_next_in G = GS.GpBuf q); rewrite ENI; exact Eq|].
      change (0 <= q <= 2 * GS.gz_want G). rewrite EW. exact Q.
    + right. exists q. split; [change (GS.gz_next_in G = GS.GpBuf q); rewrite ENI; exact Eq|].
      split; [exact Q0|]. split; [exact AP|]. change (q + GS.gz_avail_in g <= GS.gz_size G). rewrite ES. exact QA.
Qed.


Lemma nest_run : forall (g : GS.gzst) (gh : ZH.zgS),
  WR.gz_wokwc g -> GS.gz_size g <> 0 -> GS.gz_avail_in g = 0 -> SysState.sys_wf (ZH.gs_sys gh) ->
  exists (r : Z) (G : GS.gzst) (e : list Z) (gh' : ZH.zgS) (es : list ZHooksD.zev),
    WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g []
      WM.ZW_FINISH gh = Prog.MRet ((r, G, e), gh')
    /\ ZH.gs_log gh' = rev es ++ ZH.gs_log gh /\ ZH.gs_sched32 gh' = ZH.gs_sched32 gh /\ ZH.gs_cfg gh' = ZH.gs_cfg gh
    /\ SysState.sys_wf (ZH.gs_sys gh')
    /\ Permutation (GS.gz_blks G) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_kept (GS.gz_blks g) es)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.cr g G
    /\ ((r = 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_kept (GS.gz_blks g) es = GS.gz_blks g)
        \/ r = -1)
    /\ (WR.gz_wokw g -> WR.gz_wokw G).
Proof.
  intros g gh (WC & WX) SZ A0 SW.
  assert (FL : 0 <= WM.ZW_FINISH <= 5) by (cbv; split; discriminate).
  assert (WWW : WR.gz_wokw g -> exists a2 gh2,
             WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g []
               WM.ZW_FINISH gh = Prog.MRet (a2, gh2) /\ WR.gz_wokw (snd (fst a2))).
  { intros WW.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.comp_x_nz g WM.ZW_FINISH (GS.gz_blks g) WW FL SZ
                (Permutation_refl _) gh SW)
      as (a2 & gh2 & es2 & E2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & (W2 & _)).
    exists a2, gh2. split; [exact E2| exact W2]. }
  destruct (GS.gz_next_in g) as [q|a] eqn:EN.
  - assert (WB : CRC.wokBw g).
    { split; [| exact WX]. apply CRC.wokB_of_wokc; [exact WC|].
      intros a E. rewrite EN in E. discriminate E. }
    destruct (CRC.comp_x_nz g WM.ZW_FINISH (GS.gz_blks g) WB FL SZ (Permutation_refl _) gh SW)
      as ([[r G] e] & gh' & es & E & L & S1 & C1 & _ & _ & _ & _ & _ & SW' & (W & P & C & _ & RR)).
    cbv beta in E.
    exists r, G, e, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S1|]. split; [exact C1|].
    split; [exact SW'|]. split; [exact P|]. split; [exact C|].
    split; [destruct RR as [(R0 & K)|(R1 & _)]; [left; split; [exact R0| exact K]| right; exact R1]|].
    intros WW. destruct (WWW WW) as (a2 & gh2 & E2 & W2). rewrite E in E2. injection E2 as <- _. exact W2.
  - assert (DW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWdir_q2.dwok g []).
    { split; [exact (CRC.wokr_of_wokc g WC)|]. split; [exact WX|]. split; [exists a; exact EN|].
      rewrite A0. split; [lia|]. split; [exact (CRC.zlen_nn [])|].
      first [constructor| reflexivity| exact I| (red; constructor)| (unfold WM.byte_list; constructor)]. }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWdir_q2.comp_x_d g [] WM.ZW_FINISH (GS.gz_blks g)
                DW FL SZ (Permutation_refl _) gh SW)
      as ([[r G] e] & gh' & es & E & L & S1 & C1 & _ & _ & _ & _ & _ & SW' & (W & P & C & _ & RR)).
    cbv beta in E.
    exists r, G, e, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S1|]. split; [exact C1|].
    split; [exact SW'|]. split; [exact P|]. split; [exact C|].
    split; [destruct RR as [(R0 & K)|(R1 & _)]; [left; split; [exact R0| exact K]| right; exact R1]|].
    intros WW. destruct (WWW WW) as (a2 & gh2 & E2 & W2). rewrite E in E2. injection E2 as <- _. exact W2.
Qed.

 
Lemma strerror_table40 :
  forallb (fun s => Nat.leb (length (StrError.bytes_of_string s)) 40) StrError.errmsg_strings = true.
Proof. vm_compute. reflexivity. Qed.
Lemma strerror_len40 : forall e, (length (StrError.strerror_m e) <= 40)%nat.
Proof.
  intros e. unfold StrError.strerror_m. generalize (Z.to_nat (StrError.strerror_idx e)) as i. intros i.
  destruct (Nat.lt_ge_cases i (length StrError.errmsg_strings)) as [Hi|Hi].
  - apply Nat.leb_le. refine (proj1 (forallb_forall _ _) strerror_table40 _ _). apply nth_In. exact Hi.
  - rewrite nth_overflow by exact Hi. cbn. lia.
Qed.



Lemma errmsg_table_ro :
  forallb (fun i => LM.ro_addr DI.psegsS (Z_to_bv 64 (AP.d_errmsgstr + Z.of_nat i)))
    (seq 0 (Z.to_nat (AP.dz_errmsgstr + 8))) = true.
Proof. vm_compute. reflexivity. Qed.

 
Lemma strerror_table_chars :
  forallb (fun s => forallb (fun c => (0 <? c) && (c <? 256)) (StrError.bytes_of_string s)) StrError.errmsg_strings = true.
Proof. vm_compute. reflexivity. Qed.
Lemma strerror_chars : forall e, Forall (fun c => 0 < c < 256) (StrError.strerror_m e).
Proof.
  intros e. unfold StrError.strerror_m. generalize (Z.to_nat (StrError.strerror_idx e)) as i. intros i.
  destruct (Nat.lt_ge_cases i (length StrError.errmsg_strings)) as [Hi|Hi].
  - apply Forall_forall. intros c Hc.
    match type of Hc with In _ (StrError.bytes_of_string (nth i StrError.errmsg_strings ?d)) =>
      pose proof (proj1 (forallb_forall _ _) strerror_table_chars _ (@nth_In _ i StrError.errmsg_strings d Hi)) as H end.
    cbv beta in H. pose proof (proj1 (forallb_forall _ _) H c Hc) as Hc'. apply andb_prop in Hc' as [H1 H2].
    apply Z.ltb_lt in H1. apply Z.ltb_lt in H2. lia.
  - rewrite nth_overflow by exact Hi. cbn. constructor.
Qed.

 
Definition errtab_bytes : list byte :=
  map (fun i => match seg_rom DI.psegsS (LM.wa (AP.d_errmsgstr + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end)
      (seq 0 (Z.to_nat (AP.dz_errmsgstr + 8))).
Lemma errtab_ro_b : ro_bytes_b DI.psegsS AP.d_errmsgstr errtab_bytes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma errtab_len : length errtab_bytes = Z.to_nat (AP.dz_errmsgstr + 8).
Proof. unfold errtab_bytes. rewrite length_map, length_seq. reflexivity. Qed.
Lemma errtab_ro : LM.ro_bytes DI.psegsS AP.d_errmsgstr errtab_bytes.
Proof. exact (ro_bytes_b_sound DI.psegsS _ _ errtab_ro_b). Qed.

 
Lemma ro_bytes_skipn : forall (segs : list Segment) (n : nat) (bs : list byte) (a : Z),
  LM.ro_bytes segs a bs -> LM.ro_bytes segs (a + Z.of_nat n) (skipn n bs).
Proof.
  intros segs n. induction n as [|n IH]; intros bs a H.
  - rewrite Z.add_0_r. exact H.
  - destruct bs as [|b bs]; [exact I|]. cbn [skipn]. destruct H as [_ H].
    replace (a + Z.of_nat (S n)) with (a + 1 + Z.of_nat n) by lia. apply IH. exact H.
Qed.
Lemma ro_bytes_firstn : forall (segs : list Segment) (n : nat) (bs : list byte) (a : Z),
  LM.ro_bytes segs a bs -> LM.ro_bytes segs a (firstn n bs).
Proof.
  intros segs n. induction n as [|n IH]; intros bs a H; [exact I|].
  destruct bs as [|b bs]; [exact I|]. cbn [firstn]. destruct H as [H1 H2]. split; [exact H1| apply IH; exact H2].
Qed.

 
Lemma errtab_addr : forall x, AP.d_errmsgstr <= x < AP.d_errmsgstr + AP.dz_errmsgstr + 8 ->
  LM.ro_addr DI.psegsS (Z_to_bv 64 x) = true.
Proof.
  intros x Hx.
  assert (Hi : (Z.to_nat (x - AP.d_errmsgstr) < length errtab_bytes)%nat) by (rewrite errtab_len; lia).
  destruct (nth_error errtab_bytes (Z.to_nat (x - AP.d_errmsgstr))) as [b|] eqn:E.
  - pose proof (LM.ro_bytes_nth DI.psegsS _ _ _ _ errtab_ro E) as (_ & R).
    rewrite Z2Nat.id in R by lia. replace (AP.d_errmsgstr + (x - AP.d_errmsgstr)) with x in R by ring.
    exact R.
  - apply nth_error_None in E. lia.
Qed.

 
Definition errtab_slack (a : Z) : list byte := firstn 8 (skipn (Z.to_nat (a - AP.d_errmsgstr)) errtab_bytes).
Lemma errtab_slack_len : forall a, AP.d_errmsgstr <= a <= AP.d_errmsgstr + AP.dz_errmsgstr ->
  length (errtab_slack a) = 8%nat.
Proof.
  intros a Ha. unfold errtab_slack. rewrite length_firstn, length_skipn, errtab_len. lia.
Qed.
Lemma errtab_slack_ro : forall a, AP.d_errmsgstr <= a -> LM.ro_bytes DI.psegsS a (errtab_slack a).
Proof.
  intros a Ha. unfold errtab_slack. apply ro_bytes_firstn.
  pose proof (ro_bytes_skipn DI.psegsS (Z.to_nat (a - AP.d_errmsgstr)) _ _ errtab_ro) as H.
  rewrite Z2Nat.id in H by lia. replace (AP.d_errmsgstr + (a - AP.d_errmsgstr)) with a in H by ring. exact H.
Qed.



Definition cormsg_bytes : list byte :=
  map (fun i => match seg_rom DI.psegsS (LM.wa (CW.COMP_MSGC + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end)
      (seq 0 47).
Lemma cormsg_ro_b : ro_bytes_b DI.psegsS CW.COMP_MSGC cormsg_bytes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cormsg_ro : LM.ro_bytes DI.psegsS CW.COMP_MSGC cormsg_bytes.
Proof. exact (ro_bytes_b_sound DI.psegsS _ _ cormsg_ro_b). Qed.
Lemma cormsg_len : length cormsg_bytes = 47%nat.
Proof. unfold cormsg_bytes. rewrite length_map, length_seq. reflexivity. Qed.
Lemma cormsg_len38 : length WM.MSG_CORRUPT = 38%nat.
Proof. reflexivity. Qed.
Lemma cormsg_text_b : map bv_unsigned (firstn 39 cormsg_bytes) = WM.MSG_CORRUPT ++ [0].
Proof. vm_compute. reflexivity. Qed.
Lemma cormsg_text : firstn 39 cormsg_bytes = map (Z_to_bv 8) (WM.MSG_CORRUPT ++ [0]).
Proof.
  rewrite <- cormsg_text_b, map_map.
  rewrite (map_ext (fun b => Z_to_bv 8 (bv_unsigned b)) (fun b => b))
    by (intros b; apply bv_eq; rewrite Z_to_bv_unsigned; apply bv_wrap_small; apply bv_unsigned_in_range).
  symmetry. apply map_id.
Qed.
Lemma cormsg_chars : Forall (fun c => 0 < c < 256) WM.MSG_CORRUPT.
Proof.
  assert (H : forallb (fun c => (0 <? c) && (c <? 256)) WM.MSG_CORRUPT = true) by (vm_compute; reflexivity).
  apply Forall_forall. intros c Hc. pose proof (proj1 (forallb_forall _ _) H c Hc) as Hc'.
  apply andb_prop in Hc' as [H1 H2]. apply Z.ltb_lt in H1. apply Z.ltb_lt in H2. lia.
Qed.
Lemma cormsg_bounds : 0 < CW.COMP_MSGC /\ CW.COMP_MSGC + 47 <= 2^47.
Proof. split; [vm_compute; reflexivity| vm_compute; discriminate]. Qed.
Lemma cormsg_addr : forall x, CW.COMP_MSGC <= x < CW.COMP_MSGC + 47 -> LM.ro_addr DI.psegsS (Z_to_bv 64 x) = true.
Proof.
  intros x Hx.
  assert (Hi : (Z.to_nat (x - CW.COMP_MSGC) < length cormsg_bytes)%nat) by (rewrite cormsg_len; lia).
  destruct (nth_error cormsg_bytes (Z.to_nat (x - CW.COMP_MSGC))) as [b|] eqn:E.
  - pose proof (LM.ro_bytes_nth DI.psegsS _ _ _ _ cormsg_ro E) as (_ & R).
    rewrite Z2Nat.id in R by lia. replace (CW.COMP_MSGC + (x - CW.COMP_MSGC)) with x in R by ring.
    exact R.
  - apply nth_error_None in E. lia.
Qed.

 
Lemma rw_cells_not_ro : forall (m : mem) (A : Z) (cs : list cell) (x : Z),
  rw_cells DI.psegsS m A cs -> LM.mem_inv DI.psegsS m -> A <= x < A + Z.of_nat (cells_size cs) ->
  LM.ro_addr DI.psegsS (Z_to_bv 64 x) = false.
Proof.
  intros m A cs x (_ & (_ & _ & W)) MI Hx.
  pose proof (W (x - A) ltac:(lia)) as V. replace (A + (x - A)) with x in V by ring. unfold LM.wa in V.
  destruct (m (Z_to_bv 64 x)) eqn:E; [exact (MI _ _ E)| exact (LM.wview_not_ro DI.psegsS m _ V E)].
Qed.

 
Lemma zliftS_ext_gs0 : forall {A : Type} (m m' : ZH.gzhooks ZH.zgS -> ZIface.SM ZH.zgS A) (d : DS),
  m (ZH.hooksS ZHooksD.G0) (ZH.gs0 d) = m' (ZH.hooksS ZHooksD.G0) (ZH.gs0 d) ->
  ZH.zliftS raw_malloc raw_free ZHooksD.G0 m d = ZH.zliftS raw_malloc raw_free ZHooksD.G0 m' d.
Proof. intros A m m' d E. rewrite !(ZK.zliftS_gs0 raw_malloc raw_free). rewrite E. reflexivity. Qed.

 
Definition ghost_of (d : DS) : ZH.zgS :=
  ZH.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) (DslZlibS.zt_sys (DState.d_t d))
          (DslZlibS.zt_errno (DState.d_t d)) [].

 
Lemma zexit_zexit : forall (g1 g2 : ZH.zgS) (d : DS), ZK.zexit g2 (ZK.zexit g1 d) = ZK.zexit g2 d.
Proof. intros g1 g2 d. destruct d. destruct d_t. reflexivity. Qed.

 
Lemma wr_direct_mret : forall (f : nat) (g : GS.gzst) (ext : list Z) (gh : ZH.zgS),
  exists ok g' e' gh', WM.wr_direct (ZH.hooksS ZHooksD.G0) f g ext gh = Prog.MRet ((ok, g', e'), gh')
                      /\ ZH.gs_log gh' = ZH.gs_log gh.
Proof.
  induction f as [|f IH]; intros g ext gh.
  - exists true, g, ext, gh. split; reflexivity.
  - destruct (Z.eq_dec (GS.gz_avail_in g) 0) as [E|E].
    + exists true, g, ext, gh. cbn [WM.wr_direct]. rewrite E. split; reflexivity.
    + rewrite (wr_direct_step f g ext gh E). cbv zeta.
      destruct (SysState.sys_write _ _ _ _ _ _) as [[r e'] s'].
      destruct (r <? 0).
      * eexists _, _, _, _. split; [reflexivity| reflexivity].
      * destruct (WM.in_adv (GS.gz_set_again 0 g) ext r) as [g2 ext2].
        destruct (IH g2 ext2 (ZH.gs_with gh (ZH.gs_tick gh) s' e' (ZH.gs_log gh))) as (ok & g' & e2 & gh' & EQ & LG).
        exists ok, g', e2, gh'. split; [exact EQ|]. rewrite LG. reflexivity.
Qed.

 
Lemma cells_upd3 : forall (segs : list Segment) (m m' : mem) (A o1 o2 o3 : Z) (P1 P2 P3 : list cell)
    (c1 c2 c3 d1 d2 d3 : cell),
  rw_cells segs m A (P1 ++ c1 :: P2 ++ c2 :: c3 :: P3) -> FR.wmono segs m m' ->
  Z.of_nat (cells_size P1) = o1 -> o1 + Z.of_nat (csize c1) + Z.of_nat (cells_size P2) = o2 ->
  o2 + Z.of_nat (csize c2) + Z.of_nat (csize c3) = o3 ->
  csize d1 = csize c1 -> csize d2 = csize c2 -> csize d3 = csize c3 ->
  (forall a, A <= a < A + o1 -> m' (wa a) = m (wa a)) ->
  (forall a, A + o1 + Z.of_nat (csize c1) <= a < A + o2 -> m' (wa a) = m (wa a)) ->
  (forall a, A + o3 <= a < A + o3 + Z.of_nat (cells_size P3) -> m' (wa a) = m (wa a)) ->
  rw_cells segs m' (A + o1) [d1] -> rw_cells segs m' (A + o2) [d2] ->
  rw_cells segs m' (A + o2 + Z.of_nat (csize c2)) [d3] ->
  rw_cells segs m' A (P1 ++ d1 :: P2 ++ d2 :: d3 :: P3).
Proof.
  intros segs m m' A o1 o2 o3 P1 P2 P3 c1 c2 c3 d1 d2 d3 H WM E1 E2 E3 S1 S2 S3 AG1 AG2 AG3 D1 D2 D3.
  destruct (KIT.gzk_cells_split segs m A P1 c1 (P2 ++ c2 :: c3 :: P3) H) as (H1 & _ & H23).
  destruct (KIT.gzk_cells_split segs m _ P2 c2 (c3 :: P3) H23) as (H2 & _ & H3a).
  destruct (KIT.gzk_cells_split segs m _ [] c3 P3 H3a) as (H0 & _ & H3).
  cbn [cells_size Z.of_nat] in H3. rewrite Z.add_0_r in H3.
  apply (KIT.gzk_cells_join segs m' A P1 d1 (P2 ++ d2 :: d3 :: P3)).
  - apply (GSP.rw_cells_agree segs m m' A P1 H1 WM). intros a Ha. apply AG1. lia.
  - rewrite E1. exact D1.
  - rewrite S1. apply (KIT.gzk_cells_join segs m' _ P2 d2 (d3 :: P3)).
    + apply (GSP.rw_cells_agree segs m m' _ P2 H2 WM). intros a Ha. apply AG2. lia.
    + replace (A + Z.of_nat (cells_size P1) + Z.of_nat (csize c1) + Z.of_nat (cells_size P2)) with (A + o2) by lia.
      exact D2.
    + rewrite S2. apply (KIT.gzk_cells_join segs m' _ [] d3 P3).
      * apply (GSP.rw_cells_agree segs m m' _ [] H0 WM). intros a Ha. cbn [cells_size Z.of_nat] in Ha. lia.
      * cbn [cells_size Z.of_nat]. rewrite Z.add_0_r.
        replace (A + Z.of_nat (cells_size P1) + Z.of_nat (csize c1) + Z.of_nat (cells_size P2) + Z.of_nat (csize c2))
          with (A + o2 + Z.of_nat (csize c2)) by lia.
        exact D3.
      * cbn [cells_size Z.of_nat]. rewrite Z.add_0_r, S3.
        apply (GSP.rw_cells_agree segs m m' _ P3 H3 WM). intros a Ha. apply AG3. lia.
Qed.

 
Lemma cells_upd2 : forall (segs : list Segment) (m m' : mem) (A o1 o2 : Z) (P1 P2 P3 : list cell) (c1 c2 d1 d2 : cell),
  rw_cells segs m A (P1 ++ c1 :: P2 ++ c2 :: P3) -> FR.wmono segs m m' ->
  Z.of_nat (cells_size P1) = o1 -> o1 + Z.of_nat (csize c1) + Z.of_nat (cells_size P2) = o2 ->
  csize d1 = csize c1 -> csize d2 = csize c2 ->
  (forall a, A <= a < A + o1 -> m' (wa a) = m (wa a)) ->
  (forall a, A + o1 + Z.of_nat (csize c1) <= a < A + o2 -> m' (wa a) = m (wa a)) ->
  (forall a, A + o2 + Z.of_nat (csize c2) <= a < A + o2 + Z.of_nat (csize c2) + Z.of_nat (cells_size P3) ->
     m' (wa a) = m (wa a)) ->
  rw_cells segs m' (A + o1) [d1] -> rw_cells segs m' (A + o2) [d2] ->
  rw_cells segs m' A (P1 ++ d1 :: P2 ++ d2 :: P3).
Proof.
  intros segs m m' A o1 o2 P1 P2 P3 c1 c2 d1 d2 H WM E1 E2 S1 S2 AG1 AG2 AG3 D1 D2.
  destruct (KIT.gzk_cells_split segs m A P1 c1 (P2 ++ c2 :: P3) H) as (H1 & _ & H23).
  destruct (KIT.gzk_cells_split segs m _ P2 c2 P3 H23) as (H2 & _ & H3).
  apply (KIT.gzk_cells_join segs m' A P1 d1 (P2 ++ d2 :: P3)).
  - apply (GSP.rw_cells_agree segs m m' A P1 H1 WM). intros a Ha. apply AG1. lia.
  - rewrite E1. exact D1.
  - rewrite S1. apply (KIT.gzk_cells_join segs m' _ P2 d2 P3).
    + apply (GSP.rw_cells_agree segs m m' _ P2 H2 WM). intros a Ha. apply AG2. lia.
    + replace (A + Z.of_nat (cells_size P1) + Z.of_nat (csize c1) + Z.of_nat (cells_size P2)) with (A + o2) by lia.
      exact D2.
    + rewrite S2. apply (GSP.rw_cells_agree segs m m' _ P3 H3 WM). intros a Ha. apply AG3. lia.
Qed.

 
Lemma cells_upd1 : forall (segs : list Segment) (m m' : mem) (A o1 : Z) (P1 P3 : list cell) (c1 d1 : cell),
  rw_cells segs m A (P1 ++ c1 :: P3) -> FR.wmono segs m m' ->
  Z.of_nat (cells_size P1) = o1 -> csize d1 = csize c1 ->
  (forall a, A <= a < A + o1 -> m' (wa a) = m (wa a)) ->
  (forall a, A + o1 + Z.of_nat (csize c1) <= a < A + o1 + Z.of_nat (csize c1) + Z.of_nat (cells_size P3) ->
     m' (wa a) = m (wa a)) ->
  rw_cells segs m' (A + o1) [d1] ->
  rw_cells segs m' A (P1 ++ d1 :: P3).
Proof.
  intros segs m m' A o1 P1 P3 c1 d1 H WM E1 S1 AG1 AG3 D1.
  destruct (KIT.gzk_cells_split segs m A P1 c1 P3 H) as (H1 & _ & H3).
  apply (KIT.gzk_cells_join segs m' A P1 d1 P3).
  - apply (GSP.rw_cells_agree segs m m' A P1 H1 WM). intros a Ha. apply AG1. lia.
  - rewrite E1. exact D1.
  - rewrite S1. apply (GSP.rw_cells_agree segs m m' _ P3 H3 WM). intros a Ha. apply AG3. lia.
Qed.

 
Lemma ranges_reset : forall (g : GS.gzst),
  GS.gz_ranges g -> GS.gz_ranges (GS.gz_set_reset 1 g).
Proof.
  intros g H. destruct g. unfold GS.gz_ranges in *.
  cbn -[GS.gz_bytes_ok GS.gz_posbound GS.gz_u32 GS.gz_s32 GS.gz_s64] in *.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19
                 & H20 & H21 & H22 & H23).
  do 21 (split; [unfold GS.gz_u32, GS.gz_s32, GS.gz_s64 in *; lia|]). split; [exact H22| exact H23].
Qed.
Lemma ranges_reset0 : forall (g : GS.gzst),
  GS.gz_ranges g -> GS.gz_ranges (GS.gz_set_reset 0 g).
Proof.
  intros g H. destruct g. unfold GS.gz_ranges in *.
  cbn -[GS.gz_bytes_ok GS.gz_posbound GS.gz_u32 GS.gz_s32 GS.gz_s64] in *.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19
                 & H20 & H21 & H22 & H23).
  do 21 (split; [unfold GS.gz_u32, GS.gz_s32, GS.gz_s64 in *; lia|]). split; [exact H22| exact H23].
Qed.

 
Lemma ranges_again1 : forall (g : GS.gzst),
  GS.gz_ranges g -> GS.gz_ranges (GS.gz_set_again 1 g).
Proof.
  intros g H. destruct g. unfold GS.gz_ranges in *.
  cbn -[GS.gz_bytes_ok GS.gz_posbound GS.gz_u32 GS.gz_s32 GS.gz_s64] in *.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19
                 & H20 & H21 & H22 & H23).
  do 21 (split; [unfold GS.gz_u32, GS.gz_s32, GS.gz_s64 in *; lia|]). split; [exact H22| exact H23].
Qed.
Lemma ranges_finish1 : forall (g : GS.gzst),
  GS.gz_ranges g -> GS.gz_ranges (GS.gz_set_finish 1 g).
Proof.
  intros g H. destruct g. unfold GS.gz_ranges in *.
  cbn -[GS.gz_bytes_ok GS.gz_posbound GS.gz_u32 GS.gz_s32 GS.gz_s64] in *.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19
                 & H20 & H21 & H22 & H23).
  do 21 (split; [unfold GS.gz_u32, GS.gz_s32, GS.gz_s64 in *; lia|]). split; [exact H22| exact H23].
Qed.
Lemma ranges_finish0 : forall (g : GS.gzst),
  GS.gz_ranges g -> GS.gz_ranges (GS.gz_set_finish 0 g).
Proof.
  intros g H. destruct g. unfold GS.gz_ranges in *.
  cbn -[GS.gz_bytes_ok GS.gz_posbound GS.gz_u32 GS.gz_s32 GS.gz_s64] in *.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19
                 & H20 & H21 & H22 & H23).
  do 21 (split; [unfold GS.gz_u32, GS.gz_s32, GS.gz_s64 in *; lia|]). split; [exact H22| exact H23].
Qed.
Lemma ranges_wout : forall (g : GS.gzst) (v : Z),
  GS.gz_ranges g -> GS.gz_ranges (GS.gz_set_next v (GS.gz_set_again 0 g)).
Proof.
  intros g v H. destruct g. unfold GS.gz_ranges in *.
  cbn -[GS.gz_bytes_ok GS.gz_posbound GS.gz_u32 GS.gz_s32 GS.gz_s64] in *.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19
                 & H20 & H21 & H22 & H23).
  do 21 (split; [unfold GS.gz_u32, GS.gz_s32, GS.gz_s64 in *; lia|]). split; [exact H22| exact H23].
Qed.

 
Lemma ranges_bufr : forall (g : GS.gzst),
  GS.gz_ranges g ->
  GS.gz_ranges (GS.gz_set_next 0 (GS.gz_set_next_out (GS.GpBuf 0) (GS.gz_set_avail_out (GS.gz_size g) g))).
Proof.
  intros g H. destruct g. unfold GS.gz_ranges in *.
  cbn -[GS.gz_bytes_ok GS.gz_posbound GS.gz_u32 GS.gz_s32 GS.gz_s64] in *.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19
                 & H20 & H21 & H22 & H23).
  do 21 (split; [unfold GS.gz_u32, GS.gz_s32, GS.gz_s64 in *; lia|]). split; [exact H22| exact H23].
Qed.

 
Lemma ranges_dirdone : forall (g : GS.gzst) (n : GS.gzptr),
  GS.gz_ranges g -> GS.gz_ranges (GS.gz_set_avail_in 0 (GS.gz_set_next_in n (GS.gz_set_again 0 g))).
Proof.
  intros g n H. destruct g. unfold GS.gz_ranges in *.
  cbn -[GS.gz_bytes_ok GS.gz_posbound GS.gz_u32 GS.gz_s32 GS.gz_s64] in *.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19
                 & H20 & H21 & H22 & H23).
  do 21 (split; [unfold GS.gz_u32, GS.gz_s32, GS.gz_s64 in *; lia|]). split; [exact H22| exact H23].
Qed.

 
Lemma ranges_dir : forall (g : GS.gzst) (n : GS.gzptr) (v a : Z),
  GS.gz_s32 v -> 0 <= a <= GS.gz_avail_in g ->
  GS.gz_ranges g -> GS.gz_ranges (GS.gz_set_avail_in a (GS.gz_set_next_in n (GS.gz_set_again v g))).
Proof.
  intros g n v a Hv Ha H. destruct g. unfold GS.gz_ranges in *.
  cbn -[GS.gz_bytes_ok GS.gz_posbound GS.gz_u32 GS.gz_s32 GS.gz_s64] in *.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19
                 & H20 & H21 & H22 & H23).
  do 21 (split; [unfold GS.gz_u32, GS.gz_s32, GS.gz_s64 in *; lia|]). split; [exact H22| exact H23].
Qed.

 
Lemma wok_dirdone : forall (g : GS.gzst) (q : Z),
  WR.gz_wokw g -> GS.gz_next_in g = GS.GpBuf q -> 0 <= q -> 0 <= GS.gz_avail_in g ->
  q + GS.gz_avail_in g <= 2 * GS.gz_want g ->
  WR.gz_wokw (GS.gz_set_avail_in 0 (GS.gz_set_next_in (GS.GpBuf (q + GS.gz_avail_in g)) (GS.gz_set_again 0 g))).
Proof.
  intros g q (W & X) NI Q0 A0 QB. split; [| exact X].
  destruct W as (M & W1 & W2 & DR & SK & AG & RS & FN & S0 & SN).
  split; [exact M|]. split; [exact W1|]. split; [exact W2|]. split; [exact DR|]. split; [exact SK|].
  split; [left; reflexivity|]. split; [exact RS|]. split; [exact FN|].
  split.
  - intros HS. destruct (S0 HS) as (I0 & O0 & T0 & _). split; [exact I0|]. split; [exact O0|].
    split; [exact T0| reflexivity].
  - intros HS. destruct (SN HS) as (SZ & IB & _ & REST). split; [exact SZ|]. split; [exact IB|].
    split; [| exact REST].
    left. split; [reflexivity|]. right. exists (q + GS.gz_avail_in g). split; [reflexivity|].
    cbn [GS.gz_want GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again]. clear - Q0 A0 QB. lia.
Qed.

 
Lemma evt_wz_sp : forall (segs : list Segment) (Q : machine_state -> Prop)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (pc : word) (fc : bv 32) (m : mem) r,
  evt segs Q (MS (mkR x1 (wz (bv_unsigned x2)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                      x23 x24 x25 x26 x27 x28 x29 x30 x31) F pc fc None m r) ->
  evt segs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                      x28 x29 x30 x31) F pc fc None m r).
Proof. intros until r. intros H. rewrite wz_unsigned in H. exact H. Qed.

 
Lemma evt_wz_tp : forall (segs : list Segment) (Q : machine_state -> Prop)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (pc : word) (fc : bv 32) (m : mem) r,
  evt segs Q (MS (mkR x1 x2 x3 (wz (bv_unsigned x4)) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                      x23 x24 x25 x26 x27 x28 x29 x30 x31) F pc fc None m r) ->
  evt segs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                      x28 x29 x30 x31) F pc fc None m r).
Proof. intros until r. intros H. rewrite wz_unsigned in H. exact H. Qed.
Lemma evt_unwz_tp : forall (segs : list Segment) (Q : machine_state -> Prop)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (pc : word) (fc : bv 32) (m : mem) r,
  evt segs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                      x28 x29 x30 x31) F pc fc None m r) ->
  evt segs Q (MS (mkR x1 x2 x3 (wz (bv_unsigned x4)) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                      x23 x24 x25 x26 x27 x28 x29 x30 x31) F pc fc None m r).
Proof. intros until r. intros H. rewrite wz_unsigned. exact H. Qed.

 
Section CompWriteCall.
  Variable SYS_B : Z.
  Hypothesis H_WRITE : TS.tramp_sys_write_stmt DI.psegsS SYS_B AP.f_tramp_sys_write.

  Lemma comp_wcall90 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (s : SysState.sysS) (errv : word) (fd n : Z) (src : list byte) (lo : Z)
      (x1 sp gp tp x5 x6 x7 x8 x9 a1 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    TS.sys_cells DI.psegsS SYS_B m s ->
    rw_cells DI.psegsS m (errno_addr tp) [C4 errv] ->
    stk DI.psegsS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - TS.WRITE_DEPTH ->
    -2^31 <= fd < 2^31 -> 0 <= n < 2^64 ->
    (bv_unsigned a1 <> 0 -> bytes_at DI.psegsS m (bv_unsigned a1) src /\ length src = Z.to_nat (TS.write_src_len n)) ->
    mem_inv DI.psegsS m ->
    (errno_addr tp + 4 <= bv_unsigned sp - TS.WRITE_DEPTH \/ bv_unsigned sp <= errno_addr tp) ->
    (TS.SYS_END SYS_B <= bv_unsigned sp - TS.WRITE_DEPTH \/ bv_unsigned sp <= TS.PLAN_TAB SYS_B) ->
    (TS.SYS_END SYS_B <= errno_addr tp \/ errno_addr tp + 4 <= TS.PLAN_TAB SYS_B) ->
    (bv_unsigned a1 <> 0 ->
       (bv_unsigned a1 + TS.write_src_len n <= TS.PLAN_TAB SYS_B \/ TS.SYS_END SYS_B <= bv_unsigned a1) /\
       (bv_unsigned a1 + TS.write_src_len n <= bv_unsigned sp - TS.WRITE_DEPTH \/ bv_unsigned sp <= bv_unsigned a1) /\
       (bv_unsigned a1 + TS.write_src_len n <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a1)) ->
    164 <= bv_unsigned tp ->
    (let '(r, e', s') := SysState.sys_write s (bv_unsigned errv) fd (map bv_unsigned src) n (bv_unsigned a1 =? 0) in
     forall (t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 : word) (m' : mem),
       FR.munch [(bv_unsigned sp - TS.WRITE_DEPTH, bv_unsigned sp); (TS.PLAN_TAB SYS_B, TS.SYS_END SYS_B);
                 (errno_addr tp, errno_addr tp + 4)] m m' ->
       FR.wmono DI.psegsS m m' -> mem_inv DI.psegsS m' -> stk DI.psegsS m' lo (bv_unsigned sp) ->
       TS.sys_cells DI.psegsS SYS_B m' s' -> rw_cells DI.psegsS m' (errno_addr tp) [C4 (wz e')] ->
       evt DI.psegsS Q (MS (mkR (wz CW.COMP_94) sp gp tp t0 t1 t2 x8 x9 (wz r) b1 b2 b3 b4 b5 b6 b7 x18 x19 x20 x21 x22
                                x23 x24 x25 x26 x27 t3 t4 t5 t6)
                         F (wz CW.COMP_94) fc None m' (seg_rom DI.psegsS))) ->
    evt DI.psegsS Q (MS (mkR x1 sp gp tp x5 x6 x7 x8 x9 (wz fd) a1 (wz n) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                             x25 x26 x27 x28 x29 x30 x31)
                     F (wz CW.COMP_90) fc None m (seg_rom DI.psegsS)).
  Proof.
    intros Q m F fc s errv fd n src lo x1 sp gp tp x5 x6 x7 x8 x9 a1 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
           x26 x27 x28 x29 x30 x31 SC EC ST LO FR NR SRC MI S1 S2 S3 S4 TPR K.
    pose proof (H_WRITE (wz CW.COMP_94) sp gp tp x5 x6 x7 x8 x9 (wz fd) a1 (wz n) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                  x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m s errv fd n src lo SC EC ST LO eq_refl FR eq_refl NR SRC MI
                  S1 S2 S3 S4 TPR) as HW.
    destruct (SysState.sys_write s (bv_unsigned errv) fd (map bv_unsigned src) n (bv_unsigned a1 =? 0)) as [[r e'] s'].
    unfold CW.COMP_90 in *. zstep.
    eapply evt_cut; [exact HW|].
    intros ms' (t0 & t1 & t2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m' & E & MU & WM & MI' & ST' & SC' & EC').
    subst ms'. unfold CW.COMP_94 in *.
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    exact (K t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 m' MU WM MI' ST' SC' EC').
  Qed.

   
  Lemma comp_wcall198 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (s : SysState.sysS) (errv : word) (fd n : Z) (src : list byte) (lo : Z)
      (x1 sp gp tp x5 x6 x7 x8 x9 a1 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    TS.sys_cells DI.psegsS SYS_B m s ->
    rw_cells DI.psegsS m (errno_addr tp) [C4 errv] ->
    stk DI.psegsS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - TS.WRITE_DEPTH ->
    -2^31 <= fd < 2^31 -> 0 <= n < 2^64 ->
    (bv_unsigned a1 <> 0 -> bytes_at DI.psegsS m (bv_unsigned a1) src /\ length src = Z.to_nat (TS.write_src_len n)) ->
    mem_inv DI.psegsS m ->
    (errno_addr tp + 4 <= bv_unsigned sp - TS.WRITE_DEPTH \/ bv_unsigned sp <= errno_addr tp) ->
    (TS.SYS_END SYS_B <= bv_unsigned sp - TS.WRITE_DEPTH \/ bv_unsigned sp <= TS.PLAN_TAB SYS_B) ->
    (TS.SYS_END SYS_B <= errno_addr tp \/ errno_addr tp + 4 <= TS.PLAN_TAB SYS_B) ->
    (bv_unsigned a1 <> 0 ->
       (bv_unsigned a1 + TS.write_src_len n <= TS.PLAN_TAB SYS_B \/ TS.SYS_END SYS_B <= bv_unsigned a1) /\
       (bv_unsigned a1 + TS.write_src_len n <= bv_unsigned sp - TS.WRITE_DEPTH \/ bv_unsigned sp <= bv_unsigned a1) /\
       (bv_unsigned a1 + TS.write_src_len n <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a1)) ->
    164 <= bv_unsigned tp ->
    (let '(r, e', s') := SysState.sys_write s (bv_unsigned errv) fd (map bv_unsigned src) n (bv_unsigned a1 =? 0) in
     forall (t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 : word) (m' : mem),
       FR.munch [(bv_unsigned sp - TS.WRITE_DEPTH, bv_unsigned sp); (TS.PLAN_TAB SYS_B, TS.SYS_END SYS_B);
                 (errno_addr tp, errno_addr tp + 4)] m m' ->
       FR.wmono DI.psegsS m m' -> mem_inv DI.psegsS m' -> stk DI.psegsS m' lo (bv_unsigned sp) ->
       TS.sys_cells DI.psegsS SYS_B m' s' -> rw_cells DI.psegsS m' (errno_addr tp) [C4 (wz e')] ->
       evt DI.psegsS Q (MS (mkR (wz CW.COMP_19c) sp gp tp t0 t1 t2 x8 x9 (wz r) b1 b2 b3 b4 b5 b6 b7 x18 x19 x20 x21 x22
                                x23 x24 x25 x26 x27 t3 t4 t5 t6)
                         F (wz CW.COMP_19c) fc None m' (seg_rom DI.psegsS))) ->
    evt DI.psegsS Q (MS (mkR x1 sp gp tp x5 x6 x7 x8 x9 (wz fd) a1 (wz n) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                             x25 x26 x27 x28 x29 x30 x31)
                     F (wz CW.COMP_198) fc None m (seg_rom DI.psegsS)).
  Proof.
    intros Q m F fc s errv fd n src lo x1 sp gp tp x5 x6 x7 x8 x9 a1 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
           x26 x27 x28 x29 x30 x31 SC EC ST LO FR NR SRC MI S1 S2 S3 S4 TPR K.
    pose proof (H_WRITE (wz CW.COMP_19c) sp gp tp x5 x6 x7 x8 x9 (wz fd) a1 (wz n) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                  x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m s errv fd n src lo SC EC ST LO eq_refl FR eq_refl NR SRC MI
                  S1 S2 S3 S4 TPR) as HW.
    destruct (SysState.sys_write s (bv_unsigned errv) fd (map bv_unsigned src) n (bv_unsigned a1 =? 0)) as [[r e'] s'].
    unfold CW.COMP_198 in *. zstep.
    eapply evt_cut; [exact HW|].
    intros ms' (t0 & t1 & t2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m' & E & MU & WM & MI' & ST' & SC' & EC').
    subst ms'. unfold CW.COMP_19c in *.
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    exact (K t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 m' MU WM MI' ST' SC' EC').
  Qed.
End CompWriteCall.



Lemma comp_weD : forall (Q : machine_state -> Prop) (p E e : Z) (c76 : word) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= p -> p + 248 <= 2^64 -> 0 <= E -> E + 4 <= 2^64 -> (E + 4 <= p \/ p + 248 <= E) -> -2^31 <= e < 2^31 ->
  rw_cells DI.psegsS m E [C4 (wz e)] -> rw_cells DI.psegsS m (p + 76) [C4 c76] -> mem_inv DI.psegsS m ->
  (forall m' : mem,
     FR.munch [(p + 76, p + 80)] m m' -> FR.wmono DI.psegsS m m' -> mem_inv DI.psegsS m' ->
     rw_cells DI.psegsS m' E [C4 (wz e)] -> rw_cells DI.psegsS m' (p + 76) [C4 (if e =? 11 then wz 1 else c76)] ->
     evt DI.psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz E) (wz e) (wz 11) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                              x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                       F (wz CW.COMP_274) fc None m' (seg_rom DI.psegsS))) ->
  evt DI.psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz E) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                           x25 x26 x27 x28 x29 x30 x31)
                   F (wz CW.COMP_21c) fc None m (seg_rom DI.psegsS)).
Proof.
  intros Q p E e c76 m F fc x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
         x28 x29 x30 x31 P0 PB E0 EB SEP ER CE CG MI K.
  destruct (Z.eq_dec e 11) as [->|NE].
  - apply (CW.comp_weDa _ p E c76 m F fc); [exact P0| exact PB| exact E0| exact EB| exact SEP| exact CE| exact CG| exact MI|].
    intros m' MU WM MI' CE' CG'. exact (K m' MU WM MI' CE' CG').
  - apply (CW.comp_weDn _ E e m F fc); [exact E0| exact EB| exact ER| exact NE| exact CE|].
    replace (if e =? 11 then wz 1 else c76) with c76 in K by (destruct (Z.eqb_spec e 11); [contradiction| reflexivity]).
    exact (K m (FR.munch_refl _ m) (FR.wmono_refl DI.psegsS m) MI CE CG).
Qed.

 
Lemma comp_weL : forall (Q : machine_state -> Prop) (p E e : Z) (c76 : word) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= p -> p + 248 <= 2^64 -> 0 <= E -> E + 4 <= 2^64 -> (E + 4 <= p \/ p + 248 <= E) -> -2^31 <= e < 2^31 ->
  rw_cells DI.psegsS m E [C4 (wz e)] -> rw_cells DI.psegsS m (p + 76) [C4 c76] -> mem_inv DI.psegsS m ->
  (forall m' : mem,
     FR.munch [(p + 76, p + 80)] m m' -> FR.wmono DI.psegsS m m' -> mem_inv DI.psegsS m' ->
     rw_cells DI.psegsS m' E [C4 (wz e)] -> rw_cells DI.psegsS m' (p + 76) [C4 (if e =? 11 then wz 1 else c76)] ->
     (e <> 11 -> m' = m) ->
     evt DI.psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (if e =? 11 then wz 1 else wz e) (wz 11) x12 x13 x14 x15 x16
                              x17 x18 (wz E) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                       F (wz CW.COMP_24c) fc None m' (seg_rom DI.psegsS))) ->
  evt DI.psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz E) x20 x21 x22 x23 x24
                           x25 x26 x27 x28 x29 x30 x31)
                   F (wz CW.COMP_238) fc None m (seg_rom DI.psegsS)).
Proof.
  intros Q p E e c76 m F fc x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27
         x28 x29 x30 x31 P0 PB E0 EB SEP ER CE CG MI K.
  destruct (Z.eq_dec e 11) as [->|NE].
  - apply (CW.comp_weLa _ p E c76 m F fc); [exact P0| exact PB| exact E0| exact EB| exact SEP| exact CE| exact CG| exact MI|].
    intros m' MU WM MI' CE' CG'. exact (K m' MU WM MI' CE' CG' (fun H => False_ind _ (H eq_refl))).
  - apply (CW.comp_weLn _ E e m F fc); [exact E0| exact EB| exact ER| exact NE| exact CE|].
    replace (if e =? 11 then wz 1 else c76) with c76 in K by (destruct (Z.eqb_spec e 11); [contradiction| reflexivity]).
    replace (if e =? 11 then wz 1 else wz e) with (wz e) in K
      by (destruct (Z.eqb_spec e 11); [contradiction| reflexivity]).
    exact (K m (FR.munch_refl _ m) (FR.wmono_refl DI.psegsS m) MI CE CG (fun _ => eq_refl)).
Qed.



Section CompStrCall.
  Hypothesis H_STRERR : SE.strerror_stmt.

  Lemma comp_scall274 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32) (e : Z) (L c : word)
      (x1 sp gp tp x5 x6 x7 x8 x9 a0 a1 a2 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    a0 = wz e -> -2^31 <= e < 2^31 -> 48 <= bv_unsigned tp ->
    ro_cells DI.psegsS m (bv_unsigned tp - 48) [C8 L] -> ro_cells DI.psegsS m (bv_unsigned L + 40) [C8 c] ->
    mem_inv DI.psegsS m ->
    (forall b0 b1 b2 : word,
       AP.d_errmsgstr <= bv_unsigned b0 ->
       bv_unsigned b0 + Z.of_nat (length (StrError.strerror_m e)) + 1 <= AP.d_errmsgstr + AP.dz_errmsgstr ->
       bytes_at DI.psegsS m (bv_unsigned b0) (map (Z_to_bv 8) (StrError.strerror_m e ++ [0])) ->
       evt DI.psegsS Q (MS (mkR (wz CW.COMP_278) sp gp tp x5 x6 x7 x8 x9 b0 b1 b2 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                                x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz CW.COMP_278) fc None m (seg_rom DI.psegsS))) ->
    evt DI.psegsS Q (MS (mkR x1 sp gp tp x5 x6 x7 x8 x9 a0 a1 a2 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                             x25 x26 x27 x28 x29 x30 x31)
                     F (wz CW.COMP_274) fc None m (seg_rom DI.psegsS)).
  Proof.
    intros Q m F fc e L c x1 sp gp tp x5 x6 x7 x8 x9 a0 a1 a2 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 HA HE HT RL RC MI K.
    pose proof (H_STRERR (wz CW.COMP_278) sp gp tp x5 x6 x7 x8 x9 a0 a1 a2 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                  x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m e L c HA HE HT RL RC MI) as HS.
    unfold CW.COMP_274 in *. zstep.
    eapply evt_cut; [exact HS|].
    intros ms' (b0 & b1 & b2 & E & B1 & B2 & BA). subst ms'. unfold CW.COMP_278 in *.
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    exact (K b0 b1 b2 B1 B2 BA).
  Qed.
End CompStrCall.

 
Lemma cd_lower : forall (lo x D : Z), 16480 <= D -> lo <= x - D -> lo <= x - 16480.
Proof. intros lo x D H1 H2. lia. Qed.
 
Lemma comp_zexit_zexit : forall (gx gy : ZH.zgS) (d : DS), ZK.zexit gx (ZK.zexit gy d) = ZK.zexit gx d.
Proof. intros gx gy d. destruct d. destruct d_t. reflexivity. Qed.



Section Seq0.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Lemma gs0_zexit : forall (d : DState.dstate ptr DslZlibS.zt DslZlibS.zobj) (g : ZH.zgS),
    ZH.gs_sched32 g = DState.d_sched32 d -> ZH.gs_cfg g = DState.d_cfg d -> ZH.gs_log g = [] ->
    ZH.gs0 (ZK.zexit g d) = g.
  Proof.
    intros d g S C L. destruct g as [t sch cf sy er lg]. cbn in S, C, L. subst sch cf lg.
    change (ZH.gs0 (ZK.zexit (ZH.mkGS t (DState.d_sched32 d) (DState.d_cfg d) sy er []) d))
      with (ZH.mkGS t (DState.d_sched32 d) (DState.d_cfg d) sy er []).
    reflexivity.
  Qed.
  Lemma zliftS_seq0 : forall (segs : list Segment) A B garb (m1 : ZH.gzhooks ZH.zgS -> ZIface.SM ZH.zgS A)
      (m2 : A -> ZH.gzhooks ZH.zgS -> ZIface.SM ZH.zgS B) (d : DState.dstate ptr DslZlibS.zt DslZlibS.zobj)
      (a1 : A) (g1 : ZH.zgS) (s : St)
      (Q1 : A * DState.dstate ptr DslZlibS.zt DslZlibS.zobj -> St -> machine_state -> Prop)
      (Q : B * DState.dstate ptr DslZlibS.zt DslZlibS.zobj -> St -> machine_state -> Prop) (ms : machine_state),
    m1 (ZH.hooksS garb) (ZH.gs0 d) = Prog.MRet (a1, g1) ->
    ZH.gs_sched32 g1 = DState.d_sched32 d -> ZH.gs_cfg g1 = DState.d_cfg d -> ZH.gs_log g1 = [] ->
    implM segs (ZH.zliftS dmalloc dfree garb m1 d) s Q1 ms ->
    (forall ms1, Q1 (a1, ZK.zexit g1 d) s ms1 ->
       implM segs (ZH.zliftS dmalloc dfree garb (m2 a1) (ZK.zexit g1 d)) s Q ms1) ->
    implM segs (ZH.zliftS dmalloc dfree garb (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) s Q ms.
  Proof.
    intros segs A B garb m1 m2 d a1 g1 s Q1 Q ms E1 S1 C1 L1 H1 HC.
    apply (proj1 (ZK.zliftS_unfold dmalloc dfree segs A garb m1 d a1 g1 s Q1 ms E1)) in H1.
    rewrite L1 in H1. cbn [rev ZHooksD.replayD] in H1.
    change (implM segs (bindD (modifyD (ZK.zexit g1)) (fun _ => retD a1) d) s Q1 ms) in H1.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc.ZcLift.implMD_modify_r in H1.
    assert (HE : evt segs (Q1 (a1, ZK.zexit g1 d) s) ms) by exact H1.
    eapply implM_evt; [exact HE|]. intros ms1 HQ.
    specialize (HC ms1 HQ).
    rewrite (ZK.zliftS_gs0 dmalloc dfree) in HC |- *.
    rewrite (gs0_zexit d g1 S1 C1 L1) in HC.
    cbv beta. unfold ZIface.sbind. rewrite E1. cbn [Prog.mbind fst snd].
    destruct (m2 a1 (ZH.hooksS garb) g1) as [[a2 g2]| | |] eqn:E2; [| exact HC ..].
    apply (ZK.replayD_zexit dmalloc dfree segs _ a2 g1 g2 d). exact HC.
  Qed.
End Seq0.

Section GzCompPaths.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

   
  Lemma comp_fields : forall (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g ->
    rw_cells DI.psegsS m (p + 40) [C4 (wz (GS.gz_size g))]
    /\ rw_cells DI.psegsS m (p + 64) [C4 (wz (GS.gz_direct g))]
    /\ rw_cells DI.psegsS m (p + 144) [C4 (wz (GS.gz_avail_in g))]
    /\ GS.gz_ranges g.
  Proof.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                    & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 7 CL ltac:(cbn; lia)) as C40.
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 11 CL ltac:(cbn; lia)) as C64.
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 27 CL ltac:(cbn; lia)) as C144.
    cbn [GSP.gz_cells firstn nth cells_size csize GSP.c4 GSP.c8] in C40, C64, C144.
    cbn [Nat.add] in C40, C64, C144.
    split; [exact C40|]. split; [exact C64|]. split; [exact C144| exact RG].
  Qed.

  Hypothesis GZ_RHEAP_BELOW : @GC.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis FDH : GSP.GZ_DEFREP_HEAP_FRAME DI.psegsS gz_defrep.
  Hypothesis FIH : GSP.GZ_INFREP_HEAP_FRAME DI.psegsS gz_infrep.

   
  Lemma comp_gzfp_below : forall (st : PState) (m : mem) (d : DS) (LB LBL : list block) (p : Z) (g : GS.gzst) (a : Z),
    RHEAP st (LB ++ LBL) m -> GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
    GSP.gzfp (Lof d LBL) p g a -> 0 <= a < ATOP.
  Proof using GZ_RHEAP_BELOW.
    intros st m d LB LBL p g a HR (MD & REP & HV & WI & (NDB & HINB & HINJ)) FP.
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & _ & _ & _ & _ & RG & RS & BF & MDx & APT).
    destruct FP as [Hs | (b & k & Hb & Hne & Lk & Hr)].
    - destruct BS as (k & Lk & Ak & Sk).
      destruct (HINB (GS.gz_self g) (or_introl eq_refl)) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR (in_or_app _ _ _ (or_intror Ik'))) as (A0 & S0 & AB). lia.
    - destruct (HINB b Hb) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR (in_or_app _ _ _ (or_intror Ik'))) as (A0 & S0 & AB). lia.
  Qed.

   
  Lemma comp_gzfp_listed : forall (m : mem) (d : DS) (LB LBL : list block) (p : Z) (g : GS.gzst) (a : Z),
    GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
    GSP.gzfp (Lof d LBL) p g a -> GC.gz_in_blks (LB ++ LBL) a.
  Proof.
    intros m d LB LBL p g a (MD & REP & HV & WI & (NDB & HINB & HINJ)) FP.
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & _ & _ & _ & _ & RG & RS & BF & MDx & APT).
    destruct FP as [Hs | (b & k & Hb & Hne & Lk & Hr)].
    - destruct BS as (k & Lk & Ak & Sk).
      destruct (HINB (GS.gz_self g) (or_introl eq_refl)) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      exists k. split; [apply in_or_app; right; exact Ik'| lia].
    - destruct (HINB b Hb) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      exists k. split; [apply in_or_app; right; exact Ik'| lia].
  Qed.

   
  Lemma comp_whandle_keep : forall (st : PState) (m m' : mem) (d : DS) (LB LBL : list block) (p : Z) (g : GS.gzst),
    RHEAP st (LB ++ LBL) m -> GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
    FR.wmono DI.psegsS m m' -> (forall a, 0 <= a < ATOP -> m' (wa a) = m (wa a)) ->
    GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m' d LBL p g.
  Proof using FDH FIH GZ_RHEAP_BELOW.
    intros st m m' d LB LBL p g HR WH WMo AG.
    assert (AGF : forall a, GSP.gzfp (Lof d LBL) p g a -> m' (wa a) = m (wa a))
      by (intros a Ha; apply AG; exact (comp_gzfp_below st m d LB LBL p g a HR WH Ha)).
    pose proof WH as (MD & REP & HV & WI & HIN).
    split; [exact MD|]. split; [exact (GSP.gzrep_agree _ _ _ m m' _ _ p g FDH FIH REP WMo (fun b _ => eq_refl) AGF)|].
    split; [exact HV|]. split; [| exact HIN].
    destruct WI as (WK & NI). split; [exact WK|].
    intros SZ. destruct (NI SZ) as (b & s & k & Ein & Lk & C).
    exists b, s, k. split; [exact Ein|]. split; [exact Lk|].
    apply (GSP.rw_cells_agree DI.psegsS m m' (p + 136) _ C WMo). intros a Ha. apply AGF. left.
    cbn [cells_size csize GSP.c8] in Ha. lia.
  Qed.

  

  Lemma comp_gzrep_dirdone : forall (m m' : mem) (L : N -> option block) (p X136 : Z) (n : GS.gzptr) (g : GS.gzst),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g -> FR.wmono DI.psegsS m m' ->
    GS.gz_strm g = GS.GzNoStrm -> GS.gz_out g = None ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 76 <= a < p + 80) -> ~ (p + 136 <= a < p + 148) -> m' (wa a) = m (wa a)) ->
    rw_cells DI.psegsS m' (p + 76) [C4 (wz 0)] -> rw_cells DI.psegsS m' (p + 136) [C8 (wz X136)] ->
    rw_cells DI.psegsS m' (p + 144) [C4 (wz 0)] ->
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m' L p
      (GS.gz_set_avail_in 0 (GS.gz_set_next_in n (GS.gz_set_again 0 g))).
  Proof.
    intros m m' L p X136 n g REP WM SN ON AG C76 C136 C144.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 76 <= a < p + 80) -> ~ (p + 136 <= a < p + 148) ->
                    m' (wa a) = m (wa a)) by (intros a Ha; apply AG; left; exact Ha).
    assert (AGO : forall b k a, In b (GSP.gz_owned g) -> L b = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
                    m' (wa a) = m (wa a)).
    { intros b k a Hb Hk Ha. pose proof (APT b k Hb Hk) as Hap.
      apply AG; [| clear - Ha Hap; lia| clear - Ha Hap; lia].
      right. exists b, k. split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Ha]]].
      unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [contradiction| right; exact Hb]. }
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, X136, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 14 cs0 ++ nth 14 cs0 (CB 0 []) :: firstn 11 (skipn 15 cs0) ++ nth 26 cs0 (CB 0 [])
                         :: nth 27 cs0 (CB 0 []) :: skipn 28 cs0) by reflexivity.
      rewrite E1 in CL.
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 14 cs0 ++ C4 (wz 0) :: firstn 11 (skipn 15 cs0) ++ C8 (wz X136) :: C4 (wz 0)
                         :: skipn 28 cs0) by reflexivity end.
      apply (cells_upd3 DI.psegsS m m' p 76 136 148 _ _ _ _ _ _ (C4 (wz 0)) (C8 (wz X136)) (C4 (wz 0)) CL WM
               eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 14 cs0 (CB 0 [])))) with 4 in Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (cells_size (skipn 28 cs0))) with 100 in Ha. apply AGS; clear - Ha; lia.
      - exact C76.
      - exact C136.
      - change (Z.of_nat (csize (nth 26 cs0 (CB 0 [])))) with 8. replace (p + 136 + 8) with (p + 144) by lia. exact C144. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_dirdone g n RG)|].
    split.
    { destruct RS as (Hpb & Hpc & Hmsg & Hbuf & Hs).
      split; [exact Hpb|]. split.
      { destruct Hpb as (k & Hk & HA & Hn). apply (GSP.rw_cells_agree DI.psegsS m m' pa _ Hpc WM).
        intros a Ha. cbn [cells_size csize] in Ha. apply (AGO _ k a (GSP.in_owned_path g) Hk). lia. }
      split.
      { unfold GSP.msg_ok in *. cbn [GS.gz_msg GS.gz_err GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again].
        destruct (GS.gz_msg g) as [|mb ms] eqn:EM; [exact Hmsg|].
        destruct Hmsg as (HE & HB & HC). split; [exact HE|]. split; [exact HB|].
        destruct HB as (k & Hk & HA & Hn). apply (GSP.rw_cells_agree DI.psegsS m m' ma _ HC WM).
        intros a Ha. cbn [cells_size csize] in Ha. apply (AGO mb k a (GSP.in_owned_msg g mb ms EM) Hk). lia. }
      split.
      { intros HB. destruct (Hbuf HB) as (BI & BO).
        assert (IL : GS.gz_in_live (GS.gz_set_avail_in 0 (GS.gz_set_next_in n (GS.gz_set_again 0 g))) = (0, 0))
          by (destruct n; reflexivity).
        rewrite IL. cbn [fst snd]. split.
        - apply (GSP.buf_ok_agree DI.psegsS m m' L _ ia 0 0 (GSP.buf_ok_empty DI.psegsS m L _ ia _ _ BI) WM).
          intros b s k a Eo Hk Ha. exact (AGO b k a (GSP.in_owned_in g b s Eo) Hk Ha).
        - cbn [GS.gz_out GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again]. rewrite ON. exact I. }
      unfold GSP.gz_strm_ok. cbn [GS.gz_strm GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again]. rewrite SN.
      exact I. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.

  

  Lemma comp_gzrep_dir : forall (m m' : mem) (L : N -> option block) (p q k v X136 : Z) (n : GS.gzptr) (g : GS.gzst)
      (bi : N) (bsi : list Z) (kb : block),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g -> FR.wmono DI.psegsS m m' ->
    GS.gz_strm g = GS.GzNoStrm -> GS.gz_out g = None ->
    GS.gz_next_in g = GS.GpBuf q -> GS.gz_in g = Some (bi, bsi) -> L bi = Some kb ->
    n = GS.GpBuf (q + k) -> 0 <= k <= GS.gz_avail_in g -> GS.gz_s32 v ->
    (GS.gz_avail_in g - k <> 0 -> X136 = blk_addr kb + (q + k)) ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 76 <= a < p + 80) -> ~ (p + 136 <= a < p + 148) -> m' (wa a) = m (wa a)) ->
    rw_cells DI.psegsS m' (p + 76) [C4 (wz v)] -> rw_cells DI.psegsS m' (p + 136) [C8 (wz X136)] ->
    rw_cells DI.psegsS m' (p + 144) [C4 (wz (GS.gz_avail_in g - k))] ->
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m' L p
      (GS.gz_set_avail_in (GS.gz_avail_in g - k) (GS.gz_set_next_in n (GS.gz_set_again v g))).
  Proof.
    intros m m' L p q k v X136 n g bi bsi kb REP WM SN ON NIQ GIN LB NE KR HV HX AG C76 C136 C144. subst n.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 76 <= a < p + 80) -> ~ (p + 136 <= a < p + 148) ->
                    m' (wa a) = m (wa a)) by (intros a Ha; apply AG; left; exact Ha).
    assert (AGO : forall b k0 a, In b (GSP.gz_owned g) -> L b = Some k0 -> blk_addr k0 <= a < blk_addr k0 + blk_size k0 ->
                    m' (wa a) = m (wa a)).
    { intros b k0 a Hb Hk Ha. pose proof (APT b k0 Hb Hk) as Hap.
      apply AG; [| clear - Ha Hap; lia| clear - Ha Hap; lia].
      right. exists b, k0. split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Ha]]].
      unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb]. }
    destruct RS as (Hpb & Hpc & Hmsg & Hbuf & Hs).
     
    assert (BU : GSP.gz_bufs g = true).
    { destruct (GSP.gz_bufs g) eqn:EB; [reflexivity|].
      destruct (BF eq_refl) as (I0 & _). rewrite GIN in I0. discriminate I0. }
    destruct (Hbuf BU) as (BI & _). rewrite GIN in BI.
    pose proof BI as ((k' & Lk' & HA' & Hn') & _). rewrite LB in Lk'. injection Lk' as <-.
    set (g' := GS.gz_set_avail_in (GS.gz_avail_in g - k) (GS.gz_set_next_in (GS.GpBuf (q + k)) (GS.gz_set_again v g))).
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, X136, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 14 cs0 ++ nth 14 cs0 (CB 0 []) :: firstn 11 (skipn 15 cs0) ++ nth 26 cs0 (CB 0 [])
                         :: nth 27 cs0 (CB 0 []) :: skipn 28 cs0) by reflexivity.
      rewrite E1 in CL.
      assert (CX : GSP.c8 (if GS.gz_avail_in g' =? 0 then X136 else GSP.gz_ptr_val ia (GS.gz_next_in g')) = C8 (wz X136)).
      { unfold g'. cbn [GS.gz_avail_in GS.gz_next_in GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again GSP.c8].
        destruct (Z.eqb_spec (GS.gz_avail_in g - k) 0) as [Z0|Z0]; [reflexivity|].
        cbn [GSP.gz_ptr_val]. rewrite (HX Z0), HA'. reflexivity. }
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 14 cs0 ++ C4 (wz v) :: firstn 11 (skipn 15 cs0)
                         ++ GSP.c8 (if GS.gz_avail_in g' =? 0 then X136 else GSP.gz_ptr_val ia (GS.gz_next_in g'))
                         :: C4 (wz (GS.gz_avail_in g - k)) :: skipn 28 cs0) by reflexivity end.
      rewrite CX.
      apply (cells_upd3 DI.psegsS m m' p 76 136 148 _ _ _ _ _ _ (C4 (wz v)) (C8 (wz X136)) (C4 (wz (GS.gz_avail_in g - k)))
               CL WM eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 14 cs0 (CB 0 [])))) with 4 in Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (cells_size (skipn 28 cs0))) with 100 in Ha. apply AGS; clear - Ha; lia.
      - exact C76.
      - exact C136.
      - change (Z.of_nat (csize (nth 26 cs0 (CB 0 [])))) with 8. replace (p + 136 + 8) with (p + 144) by lia. exact C144. }
    subst g'.
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_dir g (GS.GpBuf (q + k)) v (GS.gz_avail_in g - k) HV ltac:(clear - KR; lia) RG)|].
    split.
    { split; [exact Hpb|]. split.
      { destruct Hpb as (k0 & Hk & HA & Hn). apply (GSP.rw_cells_agree DI.psegsS m m' pa _ Hpc WM).
        intros a Ha. cbn [cells_size csize] in Ha. apply (AGO _ k0 a (GSP.in_owned_path g) Hk). lia. }
      split.
      { unfold GSP.msg_ok in *. cbn [GS.gz_msg GS.gz_err GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again].
        destruct (GS.gz_msg g) as [|mb ms] eqn:EM; [exact Hmsg|].
        destruct Hmsg as (HE & HB & HC). split; [exact HE|]. split; [exact HB|].
        destruct HB as (k0 & Hk & HA & Hn). apply (GSP.rw_cells_agree DI.psegsS m m' ma _ HC WM).
        intros a Ha. cbn [cells_size csize] in Ha. apply (AGO mb k0 a (GSP.in_owned_msg g mb ms EM) Hk). lia. }
      split.
      { intros HB. split.
        - assert (ILV : GS.gz_in_live g = (q, q + GS.gz_avail_in g)
                        \/ (GS.gz_avail_in g = 0 /\ GS.gz_in_live g = (0, 0))).
          { unfold GS.gz_in_live. rewrite NIQ. destruct (Z.eqb_spec (GS.gz_avail_in g) 0) as [A0|A0];
              [right; split; [exact A0| reflexivity]| left; reflexivity]. }
          cbn [GS.gz_in GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again]. rewrite GIN.
          unfold GS.gz_in_live. cbn [GS.gz_next_in GS.gz_avail_in GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again].
          refine (GSP.buf_ok_agree DI.psegsS m m' L _ ia _ _ _ WM _).
          + destruct (Z.eqb_spec (GS.gz_avail_in g - k) 0) as [Z0|Z0]; cbn [fst snd].
            * exact (GSP.buf_ok_empty DI.psegsS m L _ ia _ _ BI).
            * destruct ILV as [IL|(A0 & _)]; [| exfalso; clear - A0 KR Z0; lia].
              rewrite IL in BI. cbn [fst snd] in BI.
              apply (GSP.buf_ok_sub DI.psegsS m L _ ia _ _ _ _ BI); clear - KR; lia.
          + intros b s k0 a Eo Hk Ha. injection Eo as <- <-.
            exact (AGO bi k0 a (GSP.in_owned_in g bi bsi GIN) Hk Ha).
        - cbn [GS.gz_out GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again]. rewrite ON. exact I. }
      unfold GSP.gz_strm_ok. cbn [GS.gz_strm GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again]. rewrite SN.
      exact I. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.

  

  Lemma comp_gzrep_wout : forall (m m' : mem) (L : N -> option block) (p v : Z) (g : GS.gzst) (b : N) (os : list Z)
      (q : Z) (kout : block) (z : ZIface.zstrm) (ds : DeflateState.deflate_state),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g -> FR.wmono DI.psegsS m m' ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 -> GS.gz_strm g = GS.GzDef z ds ->
    GS.gz_out g = Some (b, os) -> L b = Some kout -> GS.gz_next_out g = GS.GpBuf q -> GS.gz_next g <= v <= q ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 8 <= a < p + 16) -> ~ (p + 76 <= a < p + 80) -> m' (wa a) = m (wa a)) ->
    rw_cells DI.psegsS m' (p + 8) [C8 (wz (blk_addr kout + v))] -> rw_cells DI.psegsS m' (p + 76) [C4 (wz 0)] ->
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m' L p (GS.gz_set_next v (GS.gz_set_again 0 g)).
  Proof.
    intros m m' L p v g b os q kout z ds REP WM GW SZ ES EO LK EQ VR AG HX8 HX76.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 8 <= a < p + 16) -> ~ (p + 76 <= a < p + 80) ->
                    m' (wa a) = m (wa a)) by (intros a Ha; apply AG; left; exact Ha).
     
    assert (BU : GSP.gz_bufs g = true) by (unfold GSP.gz_bufs; rewrite (proj2 (Z.eqb_neq _ _) SZ); reflexivity).
    pose proof RS as (Hpb & Hpc & Hmsg & Hbuf & Hs).
    destruct (Hbuf BU) as [BIN BOUT]. rewrite EO in BOUT.
    pose proof BOUT as ((ko & Lko & Ako & Nko) & _).
    rewrite LK in Lko. injection Lko as <-. subst oa.
    set (g' := GS.gz_set_next v (GS.gz_set_again 0 g)).
    exists pa, ma, ia, (blk_addr kout), (blk_addr kout + v), st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 2 cs0 ++ nth 2 cs0 (CB 0 []) :: firstn 11 (skipn 3 cs0) ++ nth 14 cs0 (CB 0 [])
                         :: skipn 15 cs0) by reflexivity.
      rewrite E1 in CL.
      assert (CX : GSP.c8 (if GSP.gz_next_live g' then blk_addr kout + GS.gz_next g' else blk_addr kout + v)
                   = C8 (wz (blk_addr kout + v)))
        by (destruct (GSP.gz_next_live g'); reflexivity).
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 2 cs0 ++ GSP.c8 (if GSP.gz_next_live g' then blk_addr kout + GS.gz_next g'
                                                 else blk_addr kout + v)
                         :: firstn 11 (skipn 3 cs0) ++ C4 (wz 0) :: skipn 15 cs0) by reflexivity end.
      rewrite CX.
      apply (cells_upd2 DI.psegsS m m' p 8 76 _ _ _ _ _ (C8 (wz (blk_addr kout + v))) (C4 (wz 0)) CL WM
               eq_refl eq_refl eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 2 cs0 (CB 0 [])))) with 8 in Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 14 cs0 (CB 0 [])))) with 4 in Ha.
        change (Z.of_nat (cells_size (skipn 15 cs0))) with 168 in Ha. apply AGS; clear - Ha; lia.
      - exact HX8.
      - exact HX76. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_wout g v RG)|].
    split.
    { apply (GSP.gzrest_rewin_out DI.psegsS gz_defrep gz_infrep m' L p g g' pa ma ia (blk_addr kout));
        [| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
           reflexivity| ].
      - apply (GSP.gzrest_munch DI.psegsS gz_defrep gz_infrep m m' L p g pa ma ia (blk_addr kout) FDH FIH RS APT WM).
        intros a Ha Hw. apply AG.
        + destruct Ha as [Ha|(b0 & k0 & Hb & Hk & Hr)]; [left; exact Ha|].
          right. exists b0, k0.
          split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Hr]]].
          unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb].
        + intros H8. apply Hw. unfold GSP.gz_state_w. lia.
        + intros H76. apply Hw. unfold GSP.gz_state_w. lia.
      - unfold GSP.gz_win_in, GS.gz_out_live, g'.
        cbn [GS.gz_mode GS.gz_set_next GS.gz_set_again GS.gz_strm GS.gz_next_out GS.gz_next].
        rewrite GW, ES, EQ. simpl. right. lia. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.

  

  Lemma comp_gzrep_bufr : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (b : N) (os : list Z)
      (q : Z) (kout : block) (z : ZIface.zstrm) (ds : DeflateState.deflate_state),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g -> FR.wmono DI.psegsS m m' ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 -> GS.gz_strm g = GS.GzDef z ds ->
    GS.gz_out g = Some (b, os) -> L b = Some kout -> GS.gz_next_out g = GS.GpBuf q ->
    GS.gz_ranges (GS.gz_set_next 0 (GS.gz_set_next_out (GS.GpBuf 0) (GS.gz_set_avail_out (GS.gz_size g) g))) ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 8 <= a < p + 16) -> ~ (p + 160 <= a < p + 172) -> m' (wa a) = m (wa a)) ->
    rw_cells DI.psegsS m' (p + 8) [C8 (wz (blk_addr kout))] ->
    rw_cells DI.psegsS m' (p + 160) [C8 (wz (blk_addr kout))] ->
    rw_cells DI.psegsS m' (p + 168) [C4 (wz (GS.gz_size g))] ->
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m' L p
      (GS.gz_set_next 0 (GS.gz_set_next_out (GS.GpBuf 0) (GS.gz_set_avail_out (GS.gz_size g) g))).
  Proof.
    intros m m' L p g b os q kout z ds REP WM GW SZ ES EO LK EQ RG' AG HX8 HX160 HX168.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 8 <= a < p + 16) -> ~ (p + 160 <= a < p + 172) ->
                    m' (wa a) = m (wa a)) by (intros a Ha; apply AG; left; exact Ha).
    assert (BU : GSP.gz_bufs g = true) by (unfold GSP.gz_bufs; rewrite (proj2 (Z.eqb_neq _ _) SZ); reflexivity).
    pose proof RS as (Hpb & Hpc & Hmsg & Hbuf & Hs).
    destruct (Hbuf BU) as [BIN BOUT]. rewrite EO in BOUT.
    pose proof BOUT as ((ko & Lko & Ako & Nko) & _).
    rewrite LK in Lko. injection Lko as <-. subst oa.
    set (g' := GS.gz_set_next 0 (GS.gz_set_next_out (GS.GpBuf 0) (GS.gz_set_avail_out (GS.gz_size g) g))).
    assert (HD : GSP.gz_has_def g' = true).
    { change (GSP.gz_has_def g') with (GSP.gz_has_def g). unfold GSP.gz_has_def. rewrite ES. reflexivity. }
    exists pa, ma, ia, (blk_addr kout), (blk_addr kout), st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 2 cs0 ++ nth 2 cs0 (CB 0 []) :: firstn 26 (skipn 3 cs0) ++ nth 29 cs0 (CB 0 [])
                         :: nth 30 cs0 (CB 0 []) :: skipn 31 cs0) by reflexivity.
      rewrite E1 in CL.
      assert (CX : GSP.c8 (if GSP.gz_next_live g' then blk_addr kout + GS.gz_next g' else blk_addr kout)
                   = C8 (wz (blk_addr kout))).
      { destruct (GSP.gz_next_live g'); [| reflexivity].
        change (GS.gz_next g') with 0. rewrite Z.add_0_r. reflexivity. }
      assert (CN : GSP.c8 (if GSP.gz_has_def g' then GSP.gz_ptr_val (blk_addr kout) (GS.gz_next_out g') else no)
                   = C8 (wz (blk_addr kout))).
      { rewrite HD. change (GS.gz_next_out g') with (GS.GpBuf 0). cbn [GSP.gz_ptr_val]. rewrite Z.add_0_r.
        reflexivity. }
      assert (CA : GSP.c4 (GSP.pick (GSP.gz_has_def g') (GS.gz_avail_out g') ao) = C4 (wz (GS.gz_size g))).
      { rewrite HD. reflexivity. }
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 2 cs0 ++ GSP.c8 (if GSP.gz_next_live g' then blk_addr kout + GS.gz_next g'
                                                 else blk_addr kout)
                         :: firstn 26 (skipn 3 cs0)
                         ++ GSP.c8 (if GSP.gz_has_def g' then GSP.gz_ptr_val (blk_addr kout) (GS.gz_next_out g') else no)
                         :: GSP.c4 (GSP.pick (GSP.gz_has_def g') (GS.gz_avail_out g') ao) :: skipn 31 cs0)
          by reflexivity end.
      rewrite CX, CN, CA.
      apply (cells_upd3 DI.psegsS m m' p 8 160 172 _ _ _ _ _ _ (C8 (wz (blk_addr kout))) (C8 (wz (blk_addr kout)))
               (C4 (wz (GS.gz_size g))) CL WM eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 2 cs0 (CB 0 [])))) with 8 in Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (cells_size (skipn 31 cs0))) with 76 in Ha. apply AGS; clear - Ha; lia.
      - exact HX8.
      - exact HX160.
      - change (Z.of_nat (csize (nth 29 cs0 (CB 0 [])))) with 8. replace (p + 160 + 8) with (p + 168) by lia.
        exact HX168. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact RG'|].
    split.
    { apply (GSP.gzrest_rewin_out DI.psegsS gz_defrep gz_infrep m' L p g g' pa ma ia (blk_addr kout));
        [| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
           reflexivity| ].
      - apply (GSP.gzrest_munch DI.psegsS gz_defrep gz_infrep m m' L p g pa ma ia (blk_addr kout) FDH FIH RS APT WM).
        intros a Ha Hw. apply AG.
        + destruct Ha as [Ha|(b0 & k0 & Hb & Hk & Hr)]; [left; exact Ha|].
          right. exists b0, k0.
          split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Hr]]].
          unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb].
        + intros H8. apply Hw. unfold GSP.gz_state_w. lia.
        + intros H160. apply Hw. unfold GSP.gz_state_w. lia.
      - unfold GSP.gz_win_in, GS.gz_out_live, g'.
        cbn [GS.gz_mode GS.gz_set_next GS.gz_set_next_out GS.gz_set_avail_out GS.gz_strm GS.gz_next_out GS.gz_next].
        rewrite GW, ES. simpl. left. reflexivity. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.

  

  Lemma comp_gzrep_reset1 : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (q : Z),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g -> FR.wmono DI.psegsS m m' ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_strm g = GS.GzDef z ds -> GS.gz_next_out g = GS.GpBuf q ->
    GS.gz_next g <= q ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 104 <= a < p + 108) -> m' (wa a) = m (wa a)) ->
    rw_cells DI.psegsS m' (p + 104) [C4 (wz 1)] ->
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m' L p (GS.gz_set_reset 1 g).
  Proof.
    intros m m' L p g z ds q REP WM GW ES EQ NQ AG HX.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 104 <= a < p + 108) -> m' (wa a) = m (wa a))
      by (intros a Ha; apply AG; left; exact Ha).
    assert (RD : GSP.gz_rd g = false) by (unfold GSP.gz_rd; rewrite GW; reflexivity).
    set (g' := GS.gz_set_reset 1 g).
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 20 cs0 ++ nth 20 cs0 (CB 0 []) :: skipn 21 cs0) by reflexivity.
      rewrite E1 in CL.
      assert (CX : GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_reset g') rs) = C4 (wz 1)).
      { change (GSP.gz_rd g') with (GSP.gz_rd g). rewrite RD. reflexivity. }
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 20 cs0 ++ GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_reset g') rs) :: skipn 21 cs0)
          by reflexivity end.
      rewrite CX.
      apply (cells_upd1 DI.psegsS m m' p 104 _ _ _ (C4 (wz 1)) CL WM eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 20 cs0 (CB 0 [])))) with 4 in Ha.
        change (Z.of_nat (cells_size (skipn 21 cs0))) with 140 in Ha. apply AGS; clear - Ha; lia.
      - exact HX. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_reset g RG)|].
    split.
    { apply (GSP.gzrest_rewin_out DI.psegsS gz_defrep gz_infrep m' L p g g' pa ma ia oa);
        [| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
           reflexivity| ].
      - apply (GSP.gzrest_munch DI.psegsS gz_defrep gz_infrep m m' L p g pa ma ia oa FDH FIH RS APT WM).
        intros a Ha Hw. apply AG.
        + destruct Ha as [Ha|(b0 & k0 & Hb & Hk & Hr)]; [left; exact Ha|].
          right. exists b0, k0.
          split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Hr]]].
          unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb].
        + intros H104. apply Hw. unfold GSP.gz_state_w. lia.
      - unfold GSP.gz_win_in, GS.gz_out_live, g'.
        cbn [GS.gz_mode GS.gz_set_reset GS.gz_strm GS.gz_next_out GS.gz_next].
        rewrite GW, ES, EQ. simpl. right. lia. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.

  

  Lemma comp_gzrep_reset0 : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (q : Z),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g -> FR.wmono DI.psegsS m m' ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_strm g = GS.GzDef z ds -> GS.gz_next_out g = GS.GpBuf q ->
    GS.gz_next g <= q ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 104 <= a < p + 108) -> m' (wa a) = m (wa a)) ->
    rw_cells DI.psegsS m' (p + 104) [C4 (wz 0)] ->
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m' L p (GS.gz_set_reset 0 g).
  Proof.
    intros m m' L p g z ds q REP WM GW ES EQ NQ AG HX.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 104 <= a < p + 108) -> m' (wa a) = m (wa a))
      by (intros a Ha; apply AG; left; exact Ha).
    assert (RD : GSP.gz_rd g = false) by (unfold GSP.gz_rd; rewrite GW; reflexivity).
    set (g' := GS.gz_set_reset 0 g).
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 20 cs0 ++ nth 20 cs0 (CB 0 []) :: skipn 21 cs0) by reflexivity.
      rewrite E1 in CL.
      assert (CX : GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_reset g') rs) = C4 (wz 0)).
      { change (GSP.gz_rd g') with (GSP.gz_rd g). rewrite RD. reflexivity. }
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 20 cs0 ++ GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_reset g') rs) :: skipn 21 cs0)
          by reflexivity end.
      rewrite CX.
      apply (cells_upd1 DI.psegsS m m' p 104 _ _ _ (C4 (wz 0)) CL WM eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 20 cs0 (CB 0 [])))) with 4 in Ha.
        change (Z.of_nat (cells_size (skipn 21 cs0))) with 140 in Ha. apply AGS; clear - Ha; lia.
      - exact HX. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_reset0 g RG)|].
    split.
    { apply (GSP.gzrest_rewin_out DI.psegsS gz_defrep gz_infrep m' L p g g' pa ma ia oa);
        [| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
           reflexivity| ].
      - apply (GSP.gzrest_munch DI.psegsS gz_defrep gz_infrep m m' L p g pa ma ia oa FDH FIH RS APT WM).
        intros a Ha Hw. apply AG.
        + destruct Ha as [Ha|(b0 & k0 & Hb & Hk & Hr)]; [left; exact Ha|].
          right. exists b0, k0.
          split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Hr]]].
          unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb].
        + intros H104. apply Hw. unfold GSP.gz_state_w. lia.
      - unfold GSP.gz_win_in, GS.gz_out_live, g'.
        cbn [GS.gz_mode GS.gz_set_reset GS.gz_strm GS.gz_next_out GS.gz_next].
        rewrite GW, ES, EQ. simpl. right. lia. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.

   
  Lemma comp_gzrep_again1 : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (q : Z),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g -> FR.wmono DI.psegsS m m' ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_strm g = GS.GzDef z ds -> GS.gz_next_out g = GS.GpBuf q ->
    GS.gz_next g <= q ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 76 <= a < p + 80) -> m' (wa a) = m (wa a)) ->
    rw_cells DI.psegsS m' (p + 76) [C4 (wz 1)] ->
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m' L p (GS.gz_set_again 1 g).
  Proof.
    intros m m' L p g z ds q REP WM GW ES EQ NQ AG HX.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 76 <= a < p + 80) -> m' (wa a) = m (wa a))
      by (intros a Ha; apply AG; left; exact Ha).
    set (g' := GS.gz_set_again 1 g).
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 14 cs0 ++ nth 14 cs0 (CB 0 []) :: skipn 15 cs0) by reflexivity.
      rewrite E1 in CL.
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 14 cs0 ++ GSP.c4 (GS.gz_again g') :: skipn 15 cs0) by reflexivity end.
      change (GSP.c4 (GS.gz_again g')) with (C4 (wz 1)).
      apply (cells_upd1 DI.psegsS m m' p 76 _ _ _ (C4 (wz 1)) CL WM eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 14 cs0 (CB 0 [])))) with 4 in Ha.
        change (Z.of_nat (cells_size (skipn 15 cs0))) with 168 in Ha. apply AGS; clear - Ha; lia.
      - exact HX. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_again1 g RG)|].
    split.
    { apply (GSP.gzrest_rewin_out DI.psegsS gz_defrep gz_infrep m' L p g g' pa ma ia oa);
        [| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
           reflexivity| ].
      - apply (GSP.gzrest_munch DI.psegsS gz_defrep gz_infrep m m' L p g pa ma ia oa FDH FIH RS APT WM).
        intros a Ha Hw. apply AG.
        + destruct Ha as [Ha|(b0 & k0 & Hb & Hk & Hr)]; [left; exact Ha|].
          right. exists b0, k0.
          split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Hr]]].
          unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb].
        + intros H76. apply Hw. unfold GSP.gz_state_w. lia.
      - unfold GSP.gz_win_in, GS.gz_out_live, g'.
        cbn [GS.gz_mode GS.gz_set_again GS.gz_strm GS.gz_next_out GS.gz_next].
        rewrite GW, ES, EQ. simpl. right. lia. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.

   
  Lemma comp_gzrep_finish1 : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (q : Z),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g -> FR.wmono DI.psegsS m m' ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_strm g = GS.GzDef z ds -> GS.gz_next_out g = GS.GpBuf q ->
    GS.gz_next g <= q ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 108 <= a < p + 112) -> m' (wa a) = m (wa a)) ->
    rw_cells DI.psegsS m' (p + 108) [C4 (wz 1)] ->
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m' L p (GS.gz_set_finish 1 g).
  Proof.
    intros m m' L p g z ds q REP WM GW ES EQ NQ AG HX.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 108 <= a < p + 112) -> m' (wa a) = m (wa a))
      by (intros a Ha; apply AG; left; exact Ha).
    assert (RD : GSP.gz_rd g = false) by (unfold GSP.gz_rd; rewrite GW; reflexivity).
    set (g' := GS.gz_set_finish 1 g).
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 21 cs0 ++ nth 21 cs0 (CB 0 []) :: skipn 22 cs0) by reflexivity.
      rewrite E1 in CL.
      assert (CX : GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_finish g') fn) = C4 (wz 1)).
      { change (GSP.gz_rd g') with (GSP.gz_rd g). rewrite RD. reflexivity. }
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 21 cs0 ++ GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_finish g') fn) :: skipn 22 cs0)
          by reflexivity end.
      rewrite CX.
      apply (cells_upd1 DI.psegsS m m' p 108 _ _ _ (C4 (wz 1)) CL WM eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 21 cs0 (CB 0 [])))) with 4 in Ha.
        change (Z.of_nat (cells_size (skipn 22 cs0))) with 136 in Ha. apply AGS; clear - Ha; lia.
      - exact HX. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_finish1 g RG)|].
    split.
    { apply (GSP.gzrest_rewin_out DI.psegsS gz_defrep gz_infrep m' L p g g' pa ma ia oa);
        [| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
           reflexivity| ].
      - apply (GSP.gzrest_munch DI.psegsS gz_defrep gz_infrep m m' L p g pa ma ia oa FDH FIH RS APT WM).
        intros a Ha Hw. apply AG.
        + destruct Ha as [Ha|(b0 & k0 & Hb & Hk & Hr)]; [left; exact Ha|].
          right. exists b0, k0.
          split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Hr]]].
          unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb].
        + intros H108. apply Hw. unfold GSP.gz_state_w. lia.
      - unfold GSP.gz_win_in, GS.gz_out_live, g'.
        cbn [GS.gz_mode GS.gz_set_finish GS.gz_strm GS.gz_next_out GS.gz_next].
        rewrite GW, ES, EQ. simpl. right. lia. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.

  

  Lemma comp_gzrep_finish0 : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (q : Z),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g -> FR.wmono DI.psegsS m m' ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_strm g = GS.GzDef z ds -> GS.gz_next_out g = GS.GpBuf q ->
    GS.gz_next g <= q ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 108 <= a < p + 112) -> m' (wa a) = m (wa a)) ->
    rw_cells DI.psegsS m' (p + 108) [C4 (wz 0)] ->
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m' L p (GS.gz_set_finish 0 g).
  Proof.
    intros m m' L p g z ds q REP WM GW ES EQ NQ AG HX.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 108 <= a < p + 112) -> m' (wa a) = m (wa a))
      by (intros a Ha; apply AG; left; exact Ha).
    assert (RD : GSP.gz_rd g = false) by (unfold GSP.gz_rd; rewrite GW; reflexivity).
    set (g' := GS.gz_set_finish 0 g).
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 21 cs0 ++ nth 21 cs0 (CB 0 []) :: skipn 22 cs0) by reflexivity.
      rewrite E1 in CL.
      assert (CX : GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_finish g') fn) = C4 (wz 0)).
      { change (GSP.gz_rd g') with (GSP.gz_rd g). rewrite RD. reflexivity. }
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 21 cs0 ++ GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_finish g') fn) :: skipn 22 cs0)
          by reflexivity end.
      rewrite CX.
      apply (cells_upd1 DI.psegsS m m' p 108 _ _ _ (C4 (wz 0)) CL WM eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 21 cs0 (CB 0 [])))) with 4 in Ha.
        change (Z.of_nat (cells_size (skipn 22 cs0))) with 136 in Ha. apply AGS; clear - Ha; lia.
      - exact HX. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_finish0 g RG)|].
    split.
    { apply (GSP.gzrest_rewin_out DI.psegsS gz_defrep gz_infrep m' L p g g' pa ma ia oa);
        [| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
           reflexivity| ].
      - apply (GSP.gzrest_munch DI.psegsS gz_defrep gz_infrep m m' L p g pa ma ia oa FDH FIH RS APT WM).
        intros a Ha Hw. apply AG.
        + destruct Ha as [Ha|(b0 & k0 & Hb & Hk & Hr)]; [left; exact Ha|].
          right. exists b0, k0.
          split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Hr]]].
          unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb].
        + intros H108. apply Hw. unfold GSP.gz_state_w. lia.
      - unfold GSP.gz_win_in, GS.gz_out_live, g'.
        cbn [GS.gz_mode GS.gz_set_finish GS.gz_strm GS.gz_next_out GS.gz_next].
        rewrite GW, ES, EQ. simpl. right. lia. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.

  Hypothesis GZ_RHEAP_FRAME : @GC.GZ_RHEAP_FRAME rc DI.psegsS RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GC.GZ_RAUXV_FRAME rc DI.psegsS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GC.GZ_SCHED_FRAME DI.psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GC.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_RPRES_STK : @GC.GZ_RPRES_STK rc DI.psegsS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis BMAP_IN : GC.BMAP_IN bmapS.
  Hypothesis GZ_PRELRO_FRAME : @GC.GZ_PRELRO_FRAME rc DI.psegsS prelro0S.
  Hypothesis TLSB0 : @GC.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_CLIENT : GC.GZ_RPRES_CLIENT DI.psegsS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GC.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_PRELRO_RPRES : GC.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GC.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
  Hypothesis GZ_RPRES_BLK : GC.GZ_RPRES_BLK DI.psegsS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GC.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis GZ_RHEAP_DISJ : @GC.GZ_RHEAP_DISJ RHEAP.
  Hypothesis GZ_RHEAP_TLS0 : GC.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RHEAP_TSYS : GC.GZ_RHEAP_TSYS DI.psegsS SYS_B RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS : GC.GZ_RAUXV_TSYS DI.psegsS SYS_B RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RPRES_X : @GC.GZ_RPRES_X rc DI.psegsS rpresS.
  Hypothesis GZ_SCHED_APART_TSYS : GC.GZ_SCHED_APART_TSYS SYS_B sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GC.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GC.GZ_TSYS_BELOW rc SYS_B RATPS.
  Hypothesis GZ_RHEAP_POS : GC.GZ_RHEAP_POS RHEAP.
  Hypothesis H_WRITE : TS.tramp_sys_write_stmt DI.psegsS SYS_B AP.f_tramp_sys_write.
  Hypothesis H_STRERR : SE.strerror_stmt.

  #[local] Abbreviation cpre := (@GC.gz_call_pre rc DI.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GC.gz_call_post DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).
   
  Variables CD CT : Z.
  

  Hypothesis CD_GE : 16480 <= CD.
  Hypothesis CT_GE : 1 <= CT.

   
  Definition comp_ibk (L : N -> option block) (g : GS.gzst) (m m' : mem) : Prop :=
    forall b s k a, GS.gz_in g = Some (b, s) -> L b = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
      m' (wa a) = m (wa a).
   
  Definition comp_notin (L : N -> option block) (g : GS.gzst) (a : Z) : Prop :=
    forall b s k, GS.gz_in g = Some (b, s) -> L b = Some k -> ~ (blk_addr k <= a < blk_addr k + blk_size k).
   
  Definition comp_c_post5 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (LB LBL : list block) (lo B p : Z)
      (m : mem) (g : GS.gzst) (d : DS) : (Z * GS.gzst * list Z) * DS -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '((r, g', _), d') := res in
      GW.gz_w_post DI.psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS
        (fun m1 d1 LBL1 p1 g1 => GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m1 d1 LBL1 p1 g1
                                 /\ GW.gz_bufkeep (Lof d LBL) (Lof d1 LBL1) g g1
                                 /\ (GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
                                     GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m1 d1 LBL1 p1 g1)
                                 /\ GS.gz_avail_in g1 <= GS.gz_avail_in g
                                 /\ (forall q, GS.gz_next_in g = GS.GpBuf q -> GS.gz_size g <> 0 ->
                                       exists q1, GS.gz_next_in g1 = GS.GpBuf q1)
                                 /\ comp_ibk (Lof d LBL) g m m1)
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d ((r, g'), d') st' ms'.

  Lemma comp_ibk_refl : forall L g m, comp_ibk L g m m.
  Proof. intros L g m b s k a _ _ _. reflexivity. Qed.
  Lemma comp_ibk_trans : forall L g m1 m2 m3, comp_ibk L g m1 m2 -> comp_ibk L g m2 m3 -> comp_ibk L g m1 m3.
  Proof. intros L g m1 m2 m3 H1 H2 b s k a E Lk Ha. rewrite (H2 b s k a E Lk Ha). exact (H1 b s k a E Lk Ha). Qed.

  Lemma comp_owned_blks : forall g b, In b (GSP.gz_owned g) -> In b (GS.gz_blks g).
  Proof. intros g b H. unfold GSP.gz_owned in H. destruct (GS.gz_blks g); [destruct H| right; exact H]. Qed.

   
  Lemma comp_blks_disj : forall (st : PState) (m : mem) (L : N -> option block) (LB LBL : list block) (g : GS.gzst)
      (b1 b2 : N) (k1 k2 : block),
    RHEAP st (LB ++ LBL) m -> GSP.gz_in_heap L g LBL -> In b1 (GS.gz_blks g) -> In b2 (GS.gz_blks g) -> b1 <> b2 ->
    L b1 = Some k1 -> L b2 = Some k2 ->
    blk_addr k1 + blk_size k1 <= blk_addr k2 \/ blk_addr k2 + blk_size k2 <= blk_addr k1.
  Proof.
    intros st m L LB LBL g b1 b2 k1 k2 HR (ND & HB & HJ) I1 I2 NE L1 L2.
    destruct (HB b1 I1) as (k1' & L1' & IK1). rewrite L1 in L1'. injection L1' as <-.
    destruct (HB b2 I2) as (k2' & L2' & IK2). rewrite L2 in L2'. injection L2' as <-.
    apply (GZ_RHEAP_DISJ st (LB ++ LBL) m k1 k2 HR (in_or_app _ _ _ (or_intror IK1)) (in_or_app _ _ _ (or_intror IK2))).
    intros E. exact (NE (HJ b1 b2 k1 k2 I1 I2 L1 L2 E)).
  Qed.

   
  Lemma comp_notin_state : forall (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (a : Z),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g -> p <= a < p + 248 -> comp_notin L g a.
  Proof.
    intros m L p g a REP Ha b s k Ein Lk Hk.
    pose proof REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & BS & CL & _ & _ & _ & _ & _ & _ & _ & _ & APT).
    destruct (APT b k (GSP.in_owned_in g b s Ein) Lk) as [H|H]; lia.
  Qed.
   
  Lemma comp_xown_fp : forall (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g ->
    forall b0 k a, In b0 (GSP.gz_owned g) -> L b0 = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
    GSP.gzfp L p g a.
  Proof.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                    & BS & _ & _ & _ & _ & _ & _ & _ & _ & _ & APT) b0 k a Hb Lk Hr.
    right. exists b0, k. split.
    - unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb].
    - split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Lk| exact Hr]].
  Qed.

   
  Lemma comp_ibk_state : forall (st : PState) (m0 m1 m2 : mem) (L : N -> option block) (LB LBL : list block) (p : Z)
      (g : GS.gzst),
    RHEAP st (LB ++ LBL) m0 -> GSP.gz_in_heap L g LBL -> GSP.gzrep DI.psegsS gz_defrep gz_infrep m0 L p g ->
    (forall a, 0 <= a < ATOP -> ~ (p <= a < p + 248) -> m2 (wa a) = m1 (wa a)) ->
    comp_ibk L g m1 m2.
  Proof.
    intros st m0 m1 m2 L LB LBL p g HR (ND & HB & HJ) REP AG b s k a Ein Lk Ha.
    destruct (HB b (comp_owned_blks g b (GSP.in_owned_in g b s Ein))) as (k' & Lk' & Ik').
    rewrite Lk in Lk'. injection Lk' as <-.
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m0 k HR (in_or_app _ _ _ (or_intror Ik'))) as (A0 & S0 & AB).
    apply AG; [clear - Ha A0 AB; lia|].
    intros Hp. exact (comp_notin_state m0 L p g a REP Hp b s k Ein Lk Ha).
  Qed.

   
  Lemma comp_ibk_of_cpost : forall (st st' : PState) (m m' : mem) (L : N -> option block) (d' : DS)
      (LB LBL LBL' : list block) (g : GS.gzst) (sp tp : word) (lo B : Z) (fc : bv 32) (X : Z -> Prop),
    RHEAP st (LB ++ LBL) m -> GSP.gz_in_heap L g LBL -> tp = Z_to_bv 64 RATPS ->
    (forall a, X a -> comp_notin L g a) ->
    cpost sp tp LB LBL X lo m st' d' m' LBL' fc B ->
    comp_ibk L g m m'.
  Proof.
    intros st st' m m' L d' LB LBL LBL' g sp tp lo B fc X HR (ND & HB & HJ) HTP XN RP b s k a Ein Lk Ha.
    pose proof RP as ((_ & _ & _ & _ & _ & RPk & _) & _).
    assert (IB : In b (GS.gz_blks g)).
    { pose proof (GSP.in_owned_in g b s Ein) as H. unfold GSP.gz_owned in H.
      destruct (GS.gz_blks g); [destruct H| right; exact H]. }
    destruct (HB b IB) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
    assert (IKL : In k (LB ++ LBL)) by (apply in_or_app; right; exact Ik').
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR IKL) as (A0 & S0 & AB).
    pose proof (@ATOP_hi rc) as HAH.
    assert (LIST : GC.gz_in_blks (LB ++ LBL) a) by (exists k; split; [exact IKL| exact Ha]).
    refine (proj1 (GZ_RPRES_BLK (LB ++ LBL) (bv_unsigned sp) _ m m' a RPk ltac:(clear - Ha A0 AB HAH; lia) LIST _)).
    intros [HX|HX].
    - exact (XN a HX b s k Ein Lk Ha).
    - subst tp. exact (GZ_HEAP_APART_XSYS st (LB ++ LBL) m a HR LIST HX).
  Qed.

  

  Lemma comp_listed_apart : forall (st : PState) (L : list block) (m : mem) (a n : Z),
    RHEAP st L m -> (forall x, a <= x < a + n -> GC.gz_in_blks L x) -> 0 < n ->
    forall c l, (c = errno_addr (Z_to_bv 64 RATPS) /\ l = 4) \/ (c = TS.PLAN_TAB SYS_B /\ l = TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) ->
    a + n <= c \/ c + l <= a.
  Proof using GZ_HEAP_APART_XSYS.
    intros st L m a n HR HB Hn c l Hc.
    destruct (Z_le_gt_dec (a + n) c) as [H|H]; [left; exact H|].
    destruct (Z_le_gt_dec (c + l) a) as [H'|H']; [right; exact H'|]. exfalso.
    assert (Hl : 0 < l) by (destruct Hc as [(_ & ->)|(_ & ->)]; [lia| unfold TS.SYS_END, TS.PLAN_TAB; lia]).
    set (x := Z.max a c).
    apply (GZ_HEAP_APART_XSYS st L m x HR (HB x ltac:(unfold x; lia))).
    unfold GC.gz_xsys. destruct Hc as [(-> & ->)|(-> & ->)]; [right; left| left]; unfold x; lia.
  Qed.

   
  Lemma comp_notx_apart : forall (tp : word) (a n : Z),
    (forall x, a <= x < a + n -> ~ GC.gz_xsys SYS_B sched_fp tp x) -> 0 < n ->
    forall c l, (c = errno_addr tp /\ l = 4) \/ (c = TS.PLAN_TAB SYS_B /\ l = TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) ->
    a + n <= c \/ c + l <= a.
  Proof.
    intros tp a n HX Hn c l Hc.
    destruct (Z_le_gt_dec (a + n) c) as [H|H]; [left; exact H|].
    destruct (Z_le_gt_dec (c + l) a) as [H'|H']; [right; exact H'|]. exfalso.
    assert (Hl : 0 < l) by (destruct Hc as [(_ & ->)|(_ & ->)]; [lia| unfold TS.SYS_END, TS.PLAN_TAB; lia]).
    set (x := Z.max a c).
    apply (HX x ltac:(unfold x; lia)).
    unfold GC.gz_xsys. destruct Hc as [(-> & ->)|(-> & ->)]; [right; left| left]; unfold x; lia.
  Qed.

  

  Lemma comp_frame_keep : forall (m m1 : mem) (SP lo : Z), ATOP <= lo -> lo <= SP - 96 ->
    FR.munch [(SP + -96, SP)] m m1 -> forall a, 0 <= a < ATOP -> m1 (wa a) = m (wa a).
  Proof.
    intros m m1 SP lo HA HL MU a Ha.
    apply (GzDpostSeqP.munch1_word (SP + -96) SP m m1 MU). rewrite LM.wa_unsigned by (pose proof (@ATOP_hi rc); lia). lia.
  Qed.

   
  Lemma comp_path_dirA0 :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (flush : Z) (ext : list Z) (lo B : Z),
      GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      GC.gz_call_pre DI.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S CD CT
        m st d LB LBL ra sp tp fc lo B ->
      GS.gz_size g <> 0 -> GS.gz_direct g <> 0 -> GS.gz_avail_in g = 0 ->
      FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> FR.wmono DI.psegsS m m1 -> mem_inv DI.psegsS m1 ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      implM DI.psegsS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR rx (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6
                 r7 r8 r9 s10 s11 t3 t4 t5 t6)
            F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9
           t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush ext lo B WH PRE SZ DR AV MU1 WM1 MI1 ST1 FR1.
     
    unfold GW.gz_comp_z.
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free DI.psegsS _ ZHooksD.G0 _ d (0, g, ext) (ZH.gs0 d)).
    { unfold WM.gz_comp_x.
      destruct (Z.eqb_spec (GS.gz_size g) 0) as [E|_]; [contradiction|].
      cbn -[WM.wr_direct WM.gz_comp_tail].
      destruct (Z.eqb_spec (GS.gz_direct g) 0) as [E|_]; [contradiction|].
      cbn -[WM.gz_comp_tail]. rewrite AV. reflexivity. }
    { reflexivity. }
    rewrite (ZK.zexit_gs0 d).
     
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    destruct (comp_fields m _ p g REP) as (C40 & C64 & C144 & RG).
    destruct WK as ((MDW & W2 & W8 & DIR & SK & AG & RS & FN & S0 & SN) & WX).
    destruct (SN SZ) as (SZW & _).
    assert (DR1 : GS.gz_direct g = 1) by lia.
    rewrite AV in C144. rewrite DR1 in C64.
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & _).
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below st m d LB LBL p g p HR WH ltac:(left; lia)).
      assert (H1 := comp_gzfp_below st m d LB LBL p g (p + 247) HR WH ltac:(left; lia)). lia. }
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    apply (cd_lower _ _ _ CD_GE) in LOD.
     
    assert (KP := comp_frame_keep m m1 (bv_unsigned sp) lo HATOP ltac:(lia) MU1).
    assert (C64' : rw_cells DI.psegsS m1 (p + 64) [C4 (wz 1)]).
    { apply (GSP.rw_cells_agree DI.psegsS m m1 _ _ C64 WM1). intros a Ha. apply KP. cbn [cells_size csize] in Ha. lia. }
    assert (C144' : rw_cells DI.psegsS m1 (p + 144) [C4 (wz 0)]).
    { apply (GSP.rw_cells_agree DI.psegsS m m1 _ _ C144 WM1). intros a Ha. apply KP. cbn [cells_size csize] in Ha. lia. }
    apply (CW.comp_dirA0 _ p 1); [lia| lia| lia| lia| exact C64'| exact C144'|].
    eapply (CW.comp_epi _ (bv_unsigned sp) lo j); [exact MI1| exact ST1| lia| exact FR1|].
    intros STF. rewrite wz_unsigned.
    apply evt_done.
     
    unfold comp_c_post5, GW.gz_w_post.
    do 14 eexists. exists F, fc, m1, LBL.
    split; [reflexivity|].
    split.
    { apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun _ => False)); [| intros x []].
      replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) in MU1 by lia.
      exact (KIT.gzk_inv_init DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
               CD CT 96 m st d LB LBL ra sp tp fc lo B m1
               ltac:(pose proof CD_GE; lia) PRE MU1 WM1 MI1 STF). }
    split; [intros x e H; left; exact H|].
    split; [intros x e k H1 H2 H3; exact (BMAP_IN _ _ _ _ H3)|].
    split; [exact (GW.gz_whandle_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m1 d LBL p g
                     (comp_whandle_keep st m m1 d LB LBL p g HR WH WM1 KP))|].
    split.
    { split; intros b s E; exists s; (split; [exact E| reflexivity]). }
    split; [intros WHs; exact (comp_whandle_keep st m m1 d LB LBL p g HR WHs WM1 KP)|].
    split; [clear; lia|].
    split; [intros q2 E _; exists q2; exact E|].
    exact (comp_ibk_state st m m m1 _ LB LBL p g HR HIN REP (fun a Ha _ => KP a Ha)).
  Qed.

  

  Lemma comp_dstep_call :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p NI av fd : Z) (ag : word) (bs : list Z)
           (frame : list cell) (mk : mem) (dk : DS) (F : bvmap 5 word)
           (x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      cpre CD CT m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc0 B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 ->
      0 <= p -> p + 248 <= ATOP -> 0 < av < 2^32 -> -2^31 <= fd < 2^31 -> 0 < NI ->
      (forall a, NI <= a < NI + av -> ~ GC.gz_xsys SYS_B sched_fp tp a) ->
      (NI + av <= lo \/ bv_unsigned sp <= NI) -> (NI + av <= p \/ p + 248 <= NI) ->
      length bs = Z.to_nat av -> Forall (fun b => 0 <= b < 256) bs ->
      rw_cells DI.psegsS mk (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk DI.psegsS mk lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS mk (p + 136) [C8 (wz NI)] -> rw_cells DI.psegsS mk (p + 144) [C4 (wz av)] ->
      rw_cells DI.psegsS mk (p + 28) [C4 (wz fd)] -> rw_cells DI.psegsS mk (p + 76) [C4 ag] ->
      bytes_at DI.psegsS mk NI (map (Z_to_bv 8) bs) ->
      (forall (r e' : Z) (s' : SysState.sysS) (m2 : mem) (t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 : word),
         SysState.sys_write (DslZlibS.zt_sys (DState.d_t dk)) 0 fd (WM.zfirst (Z.min av WM.WMAX) bs)
           (Prelim.zlength (WM.zfirst (Z.min av WM.WMAX) bs)) false = (r, e', s') ->
         cpost sp tp LB LBL (fun a => X a \/ False) lo m0 st0
           (ZK.zexit (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []) dk) m2 LBL fc0 B ->
         rw_cells DI.psegsS m2 (bv_unsigned sp + -96) frame -> stk DI.psegsS m2 lo (bv_unsigned sp + -96) ->
         mem_inv DI.psegsS m2 -> FR.wmono DI.psegsS mk m2 ->
         rw_cells DI.psegsS m2 (p + 136) [C8 (wz NI)] -> rw_cells DI.psegsS m2 (p + 144) [C4 (wz av)] ->
         rw_cells DI.psegsS m2 (p + 28) [C4 (wz fd)] -> rw_cells DI.psegsS m2 (p + 76) [C4 (wz 0)] ->
         bytes_at DI.psegsS m2 NI (map (Z_to_bv 8) bs) ->
         (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) -> m2 (wa a) = mk (wa a)) ->
         evt DI.psegsS Q (MS (mkR (wz CW.COMP_94) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p)
                                  (wz (bv_unsigned tp + -164)) (wz r) b1 b2 b3 b4 b5 b6 b7 (wz 2147483647) x19 x20 x21 x22
                                  x23 x24 x25 x26 x27 t3 t4 t5 t6)
                           F (wz CW.COMP_94) fc0 None m2 (seg_rom DI.psegsS))) ->
      evt DI.psegsS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz (bv_unsigned tp + -164)) x10
                               (wz NI) x12 x13 x14 x15 x16 x17 (wz 2147483647) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                               x29 x30 x31)
                        F (wz CW.COMP_74) fc0 None mk (seg_rom DI.psegsS)).
  Proof.
    intros Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p NI av fd ag bs frame mk dk F
           x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB DS DC DA P0 PB AV FD NI0 SRCX POS NIAP LBS BYT FR FRS STk C136 C144 C28 C76 CIN K.
    destruct (LM.bytes_at_bound DI.psegsS _ _ _ CIN) as (_ & NIR).
    rewrite length_map, LBS, Z2Nat.id in NIR by (clear - AV; lia).
    change (keep (NI + av <= lo \/ bv_unsigned sp <= NI)) in POS.
    change (keep (NI + av <= p \/ p + 248 <= NI)) in NIAP.
    pose proof PRE0 as ((HR0 & HL0 & HND0 & HAUX0 & HSPB & (SC0 & ST0 & LOD & MI0 & SAP & TPR) & (EC0 & EAP1 & EAP2) &
                         HSCH & HATOP & HBRK) &
                        (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof RP as ((MIk & STkk & RAk & RHk & LRk & RPk & SCk & ECk & SRk & LSk) & XPk & NDk & IDSk).
    apply (cd_lower _ _ _ CD_GE) in LOD.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    set (SP := bv_unsigned sp) in *. set (E := bv_unsigned tp + -164) in *.
     
    assert (EBL : E + 4 <= ATOP).
    { assert (Ht : GC.gz_tsys SYS_B tp (E + 3)) by (unfold GC.gz_tsys; right; unfold E; lia).
      rewrite HTP in Ht. pose proof (GZ_TSYS_BELOW _ Ht). lia. }
    assert (EQE : E = errno_addr (Z_to_bv 64 RATPS)) by (subst E; subst tp; reflexivity).
    assert (SEPH : E + 4 <= p \/ p + 248 <= E).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(lia) E 4
                  (or_introl (conj EQE eq_refl))); lia. }
     
    set (put := Z.min av 1073741824).
    assert (PUT : 0 < put <= av /\ put <= 1073741824) by (unfold put; lia).
    assert (STEP1 : forall Q' : machine_state -> Prop,
              (forall m1 : mem,
                 FR.munch [(E, E + 4); (p + 76, p + 80)] mk m1 -> FR.wmono DI.psegsS mk m1 -> mem_inv DI.psegsS m1 ->
                 rw_cells DI.psegsS m1 E [C4 (wz 0)] -> rw_cells DI.psegsS m1 (p + 76) [C4 (wz 0)] ->
                 rw_cells DI.psegsS m1 (p + 144) [C4 (wz av)] -> rw_cells DI.psegsS m1 (p + 28) [C4 (wz fd)] ->
                 evt DI.psegsS Q' (MS (mkR x1 (wz (SP + -96)) gp tp x5 x6 x7 (wz p) (wz E) (wz fd) (wz NI) (wz put) x13 x14
                                          x15 x16 x17 (wz 2147483647) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                   F (wz CW.COMP_90) fc0 None m1 (seg_rom DI.psegsS))) ->
              evt DI.psegsS Q' (MS (mkR x1 (wz (SP + -96)) gp tp x5 x6 x7 (wz p) (wz E) x10 (wz NI) x12 x13 x14 x15 x16 x17
                                       (wz 2147483647) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                F (wz CW.COMP_74) fc0 None mk (seg_rom DI.psegsS))).
    { intros Q' K'. unfold put in K'.
      destruct (Z_lt_dec av 1073741824) as [S1|S1]; [| destruct (Z_lt_dec av 2147483648) as [S2|S2]].
      - rewrite (Z.min_l av 1073741824) in K' by lia.
        apply (CW.comp_dlS _ p av fd E mk F fc0 (wz (DslZlibS.zt_errno (DState.d_t dk))) ag);
          [lia| lia| lia| exact FD| lia| lia| exact SEPH| exact ECk| exact C76| exact C144| exact C28| exact MIk| exact K'].
      - rewrite (Z.min_r av 1073741824) in K' by lia.
        apply (CW.comp_dlB _ p av fd E mk F fc0 (wz (DslZlibS.zt_errno (DState.d_t dk))) ag);
          [lia| lia| lia| exact FD| lia| lia| exact SEPH| exact ECk| exact C76| exact C144| exact C28| exact MIk| exact K'].
      - rewrite (Z.min_r av 1073741824) in K' by lia.
        apply (CW.comp_dlH _ p av fd E mk F fc0 (wz (DslZlibS.zt_errno (DState.d_t dk))) ag);
          [lia| lia| lia| exact FD| lia| lia| exact SEPH| exact ECk| exact C76| exact C144| exact C28| exact MIk| exact K']. }
    apply STEP1. intros m1 MU1 WM1 MI1 CE1 C76' C144' C28'.
    assert (AG1 : forall a, 0 <= a < 2^64 -> ~ (E <= a < E + 4) -> ~ (p + 76 <= a < p + 80) -> m1 (wa a) = mk (wa a))
      by exact (munch2_agree E (E + 4) (p + 76) (p + 80) mk m1 MU1).
    assert (FR1 : rw_cells DI.psegsS m1 (SP + -96) frame).
    { apply (GSP.rw_cells_agree DI.psegsS mk m1 _ _ FR WM1). intros a Ha. rewrite FRS in Ha. apply AG1; lia. }
    assert (ST1 : stk DI.psegsS m1 lo (SP + -96)).
    { apply (FR.stk_transport_disjoint DI.psegsS _ mk m1 lo (SP + -96) STk MU1 WM1). cbn. lia. }
    assert (C136' : rw_cells DI.psegsS m1 (p + 136) [C8 (wz NI)]).
    { apply (GSP.rw_cells_agree DI.psegsS mk m1 _ _ C136 WM1). intros a Ha. cbn [cells_size csize] in Ha. apply AG1; lia. }
    assert (CIN1 : bytes_at DI.psegsS m1 NI (map (Z_to_bv 8) bs)).
    { apply (bytes_at_agree DI.psegsS mk m1 NI _ CIN). intros a Ha.
      rewrite length_map, LBS, Z2Nat.id in Ha by (clear - AV; lia).
      apply AG1; [clear - Ha NI0 NIR; lia| |].
      - intros Hx. apply (SRCX a ltac:(clear - Ha; lia)). unfold GC.gz_xsys. right. left. clear - Hx. unfold E in Hx. lia.
      - intros Hx. clear - Hx Ha NIAP. unfold keep in NIAP. lia. }
     
    assert (APT : keep (NI + av <= TS.PLAN_TAB SYS_B \/ TS.SYS_END SYS_B <= NI)).
    { unfold keep. destruct (comp_notx_apart tp NI av SRCX ltac:(clear - AV; lia) (TS.PLAN_TAB SYS_B)
                  (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl))) as [H|H];
        [left| right]; clear - H; lia. }
    assert (APS : keep (NI + av <= SP + -96 - TS.WRITE_DEPTH \/ SP + -96 <= NI)).
    { unfold keep in POS |- *. unfold TS.WRITE_DEPTH. destruct POS as [H|H]; [left| right]; clear - H HATOP LOD; lia. }
    assert (APE : keep (NI + av <= E \/ E + 4 <= NI)).
    { unfold keep. destruct (comp_notx_apart tp NI av SRCX ltac:(clear - AV; lia) E 4 (or_introl (conj eq_refl eq_refl)))
        as [H|H]; [left| right]; exact H. }
     
    set (d1 := ZK.zexit (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk)
                                 (DslZlibS.zt_sys (DState.d_t dk)) 0 []) dk).
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    assert (STF1 : stk DI.psegsS m1 lo SP).
    { pose proof (FR.stk_of_rw_cells DI.psegsS m1 _ _ FR1) as SK. rewrite FRS in SK.
      replace (SP + -96 + Z.of_nat 96) with SP in SK by lia. exact (FR.stk_merge DI.psegsS m1 lo (SP + -96) SP ST1 SK ltac:(lia)). }
    assert (SC1 : TS.sys_cells DI.psegsS SYS_B m1 (DslZlibS.zt_sys (DState.d_t d1))).
    { apply (SCP.sys_cells_magree DI.psegsS SYS_B _ mk m1 _ (munch2_magree DI.psegsS _ _ _ _ mk m1 MU1 WM1)); [| exact SCk].
      intros a Ha. split.
      - intros He. unfold TS.PLAN_TAB, TS.SYS_END in *. lia.
      - intros Hp. destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(lia)
                               (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)));
          unfold TS.PLAN_TAB, TS.SYS_END in *; lia. }
    pose proof (@KIT.gzk_store_cpost rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
    assert (RP1 : cpost sp tp LB LBL X lo m0 st0 d1 m1 LBL fc0 B).
    { apply (STORE sp tp LB LBL X lo m0 st0 dk mk LBL fc0 B d1 m1 RP HTP HATOP ltac:(lia) HSPB BLW WM1 MI1 STF1);
        [| exact SC1| exact CE1| reflexivity| reflexivity| reflexivity| reflexivity].
      intros x Hx1 Hx2 Hx3. apply MU1. cbn [FR.outside]. split; [| split; [| exact I]].
      - intros He. apply Hx3. unfold GC.gz_tsys. right. exact He.
      - intros Hp. apply Hx2. split; [apply XSB; lia| apply XIN, XSB; lia]. }
     
    pose proof (@KIT.gzk_pre_k rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                  GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT
                  GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 CD CT TS.WRITE_DEPTH 0 96
                  m0 st0 d0 LB LBL ra (wz CW.COMP_94) sp tp fc0 lo B X st0 d1 m1 LBL fc0) as CP1.
    specialize (CP1 ltac:(lia) eq_refl ltac:(unfold TS.WRITE_DEPTH; lia)
                  ltac:(unfold TS.WRITE_DEPTH; pose proof CD_GE; lia) ltac:(pose proof CT_GE; lia)
                  PRE0 RP1 XIN DS DC DA ltac:(replace (SP - 96) with (SP + -96) by lia; exact ST1)
                  ltac:(unfold CW.COMP_94; rewrite unsigned_lit by lia; reflexivity)).
    replace (SP - 96) with (SP + -96) in CP1 by lia.
    assert (USP : bv_unsigned (wz (SP + -96)) = SP + -96) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof (KIT.gzk_write_pre DI.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S TS.WRITE_DEPTH 0
                  m1 st0 d1 LB LBL (wz CW.COMP_94) (wz (SP + -96)) tp fc0 lo B CP1 (Z.le_refl _))
      as (WSC & WEC & WST & WLO & WMI & WS1 & WS2 & WS3 & WTP).
     
    assert (Hw : TS.write_src_len put = put).
    { unfold TS.write_src_len, SysState.zmin, SysState.SSIZE_MAX, SysState.MAX_RW_COUNT.
      replace (put >? 2 ^ 63 - 1) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
      replace (put <? 2147479552) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
    assert (LBP : length (firstn (Z.to_nat put) bs) = Z.to_nat put) by (rewrite length_firstn, LBS; zlia).
    assert (CINP : bytes_at DI.psegsS m1 NI (map (Z_to_bv 8) (firstn (Z.to_nat put) bs))).
    { pose proof CIN1 as CINc. rewrite <- (firstn_skipn (Z.to_nat put) bs), map_app in CINc.
      exact (proj1 (proj1 (LM.bytes_at_app DI.psegsS m1 NI _ _) CINc)). }
    apply (comp_wcall90 SYS_B H_WRITE _ m1 F fc0 (DslZlibS.zt_sys (DState.d_t d1))
             (wz (DslZlibS.zt_errno (DState.d_t d1))) fd put (map (Z_to_bv 8) (firstn (Z.to_nat put) bs)) lo);
      [exact WSC| exact WEC| exact WST| exact WLO| exact FD| lia| | exact WMI| exact WS1| exact WS2| exact WS3| | exact WTP|].
    { intros _. rewrite unsigned_lit by (clear - NI0 NIR AV; lia). split.
      - exact CINP.
      - rewrite length_map, LBP, Hw. reflexivity. }
    { intros _. rewrite unsigned_lit by (clear - NI0 NIR AV; lia). rewrite USP, Hw.
      unfold keep in APT, APS, APE.
      split; [destruct APT as [H|H]; [left| right]; first [clear - H PUT; lia| zlia]|].
      split; [destruct APS as [H|H]; [left| right]; first [clear - H PUT; lia| zlia]|
              destruct APE as [H|H]; [left| right]; first [clear - H PUT; lia| zlia]]. }
    rewrite (bytes_unsigned (firstn (Z.to_nat put) bs) (forall_firstn_keep _ _ _ BYT)).
    replace (bv_unsigned (wz (DslZlibS.zt_errno (DState.d_t d1)))) with 0 by (cbn; rewrite unsigned_lit by lia; reflexivity).
    replace (bv_unsigned (wz NI) =? 0) with false
      by (symmetry; apply Z.eqb_neq; rewrite unsigned_lit by (clear - NI0 NIR AV; lia); clear - NI0; lia).
    change (DslZlibS.zt_sys (DState.d_t d1)) with (DslZlibS.zt_sys (DState.d_t dk)).
    assert (ZL : Prelim.zlength (WM.zfirst (Z.min av WM.WMAX) bs) = put).
    { unfold Prelim.zlength, WM.zfirst, WM.WMAX. fold put. rewrite LBP. first [clear - PUT; lia| lia]. }
    assert (ZF : firstn (Z.to_nat put) bs = WM.zfirst (Z.min av WM.WMAX) bs)
      by (unfold WM.zfirst; f_equal; f_equal; unfold put, WM.WMAX; reflexivity).
    rewrite ZF.
    rewrite <- ZL.
    destruct (SysState.sys_write (DslZlibS.zt_sys (DState.d_t dk)) 0 fd (WM.zfirst (Z.min av WM.WMAX) bs)
                (Prelim.zlength (WM.zfirst (Z.min av WM.WMAX) bs)) false) as [[r e'] s'] eqn:SW.
    intros t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 m2 MU2 WM2 MI2 ST2 SC2 EC2.
     
    set (d2 := ZK.zexit (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []) dk).
    pose proof (@KIT.gzk_tsys_cpost rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS
                  GZ_SCHED_DSTATE GZ_TSYS_BELOW TS.WRITE_DEPTH 0 m1 m2 st0 d1 d2 LB LBL (wz CW.COMP_94) (wz (SP + -96)) tp
                  fc0 lo B ltac:(unfold TS.WRITE_DEPTH; lia) CP1 MU2 WM2 MI2 ST2 SC2 EC2 eq_refl eq_refl eq_refl eq_refl)
      as CPC.
    pose proof RP1 as ((_ & _ & _ & RH1 & _) & _).
    assert (HXF : forall a, SP + -96 <= a < SP + -96 + Z.of_nat (cells_size frame) ->
                    ~ False /\ ~ GC.gz_xsys SYS_B sched_fp tp a).
    { intros a Ha. rewrite FRS in Ha. split; [exact (fun f => f)|].
      exact (KIT.gzk_frame_not_xsys DI.psegsS SYS_B RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               GZ_SCHED_BELOW CD CT 96 m0 st0 d0 LB LBL ra sp tp fc0 lo B
               ltac:(pose proof CD_GE; lia) PRE0 a ltac:(clear - Ha; lia)). }
    assert (FR2 : rw_cells DI.psegsS m2 (SP + -96) frame)
      by exact (KIT.gzk_keep_frame DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS
                  GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE LB LBL (wz (SP + -96)) tp (fun _ => False) lo m1 st0 d2 m2 LBL fc0 B
                  (SP + -96) frame CPC USP HXF FR1).
    assert (KB : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) -> GC.gz_in_blks (LB ++ LBL) a) ->
                   rw_cells DI.psegsS m1 A cs -> rw_cells DI.psegsS m2 A cs).
    { intros A cs HA C. apply (KIT.gzk_keep_blk DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                                GZ_RPRES_BLK GZ_HEAP_APART_XSYS st0 LB LBL (wz (SP + -96)) tp (fun _ => False) lo m1 st0
                                d2 m2 LBL fc0 B A cs CPC RH1 HTP); [| exact C].
      intros a Ha. split; [exact (HA a Ha)| exact (fun f => f)]. }
    assert (HSB : forall o n, 0 <= o -> o + n <= 248 ->
                    forall a, p + o <= a < p + o + n -> GC.gz_in_blks (LB ++ LBL) a)
      by (intros o n H0 H1 a Ha; apply XIN, XSB; clear - H0 H1 Ha; lia).
    pose proof (KB (p + 136) [C8 (wz NI)]
                  (fun a Ha => HSB 136 8 ltac:(lia) ltac:(lia) a ltac:(cbn [cells_size csize] in Ha; lia)) C136') as C136''.
    pose proof (KB (p + 144) [C4 (wz av)]
                  (fun a Ha => HSB 144 4 ltac:(lia) ltac:(lia) a ltac:(cbn [cells_size csize] in Ha; lia)) C144') as C144''.
    pose proof (KB (p + 28) [C4 (wz fd)]
                  (fun a Ha => HSB 28 4 ltac:(lia) ltac:(lia) a ltac:(cbn [cells_size csize] in Ha; lia)) C28') as C28''.
    pose proof (KB (p + 76) [C4 (wz 0)]
                  (fun a Ha => HSB 76 4 ltac:(lia) ltac:(lia) a ltac:(cbn [cells_size csize] in Ha; lia)) C76') as C76''.
    assert (CIN2 : bytes_at DI.psegsS m2 NI (map (Z_to_bv 8) bs)).
    { apply (bytes_at_agree DI.psegsS m1 m2 NI _ CIN1). intros a Ha.
      rewrite length_map, LBS, Z2Nat.id in Ha by (clear - AV; lia).
      apply MU2. rewrite (LM.wa_unsigned a) by (clear - Ha NI0 NIR; lia). cbn [FR.outside]. rewrite USP.
      split; [clear - Ha APS; unfold keep in APS; lia| split; [clear - Ha APT; unfold keep in APT; lia|
        split; [clear - Ha APE; unfold keep, E in APE; lia| exact I]]]. }
    rewrite USP in ST2.
    assert (STK2 : stk DI.psegsS m2 (SP - 96) SP).
    { pose proof (FR.stk_of_rw_cells DI.psegsS m2 _ _ FR2) as SK. rewrite FRS in SK.
      replace (SP + -96 + Z.of_nat 96) with SP in SK by lia. replace (SP - 96) with (SP + -96) by lia. exact SK. }
    replace (wz (SP + -96)) with (wz (SP - 96)) in CPC by (f_equal; lia).
    pose proof (@KIT.gzk_inv_extend rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  rclientS GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                  GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT
                  CD CT 96 m0 st0 d0 LB LBL ra sp tp fc0 lo B X (fun _ => False)
                  st0 d1 m1 LBL fc0 st0 d2 m2 LBL fc0 ltac:(pose proof CD_GE; lia) PRE0 RP1 XIN
                  (KIT.gzk_tls_ok RHEAP RATPS GZ_RHEAP_TLS0 st0 (LB ++ LBL) m0 tp X HR0 HTP XIN) DS DC DA CPC STK2) as RP2.
    assert (LAG2 : forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
                     m2 (wa a) = mk (wa a)).
    { intros a Ha Hl Hn.
      assert (HlA : a < ATOP).
      { destruct Hl as (k & Ik & Rk). pose proof (GZ_RHEAP_BELOW st0 _ m0 k HR0 Ik). clear - Rk H; lia. }
      destruct (comp_listed_apart st0 (LB ++ LBL) m0 a 1 HR0 ltac:(intros y Hy; replace y with a by lia; exact Hl)
                  ltac:(clear; lia) E 4 (or_introl (conj EQE eq_refl))) as [HE|HE];
      destruct (comp_listed_apart st0 (LB ++ LBL) m0 a 1 HR0 ltac:(intros y Hy; replace y with a by lia; exact Hl)
                  ltac:(clear; lia) (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B)
                  (or_intror (conj eq_refl eq_refl))) as [HP|HP];
      (transitivity (m1 (wa a));
       [ apply MU2; rewrite (LM.wa_unsigned a) by (clear - Ha; lia); cbn [FR.outside]; rewrite USP;
         unfold TS.WRITE_DEPTH, TS.PLAN_TAB, TS.SYS_END in *;
         split; [clear - HlA HATOP LOD; lia| split; [clear - HP; lia| split; [clear - HE; unfold E in HE; lia| exact I]]]
       | apply AG1; [exact Ha| clear - HE; lia| exact Hn] ]). }
    exact (K r e' s' m2 t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 eq_refl RP2 FR2 ST2 MI2
             (FR.wmono_trans DI.psegsS _ _ _ WM1 WM2) C136'' C144'' C28'' C76'' CIN2 LAG2).
  Qed.

  

  Lemma comp_dafter_more :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p NI av r : Z) (frame : list cell) (m2 : mem) (d2 : DS)
           (F : bvmap 5 word) (x1 x3 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
                               x30 x31 : word),
      cpre CD CT m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (fun a => X a \/ False) lo m0 st0 d2 m2 LBL fc0 B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      0 <= p -> p + 248 <= ATOP -> 1 <= r < av -> r <= 2^30 -> av < 2^32 -> 0 < NI -> NI + av <= 2^64 ->
      rw_cells DI.psegsS m2 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk DI.psegsS m2 lo (bv_unsigned sp + -96) -> mem_inv DI.psegsS m2 ->
      rw_cells DI.psegsS m2 (p + 136) [C8 (wz NI)] -> rw_cells DI.psegsS m2 (p + 144) [C4 (wz av)] ->
      (forall (m3 : mem) (a0 a3 : word),
         FR.munch [(p + 136, p + 144); (p + 144, p + 148)] m2 m3 -> FR.wmono DI.psegsS m2 m3 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc0 B ->
         rw_cells DI.psegsS m3 (bv_unsigned sp + -96) frame -> stk DI.psegsS m3 lo (bv_unsigned sp + -96) ->
         mem_inv DI.psegsS m3 ->
         rw_cells DI.psegsS m3 (p + 136) [C8 (wz (NI + r))] -> rw_cells DI.psegsS m3 (p + 144) [C4 (wz (av - r))] ->
         evt DI.psegsS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) x3 tp x5 x6 x7 (wz p) x9 a0 (wz (NI + r))
                                  (wz r) a3 (wz r) x15 x16 x17 (wz 2147483647) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                                  x29 x30 x31)
                           F (wz CW.COMP_74) fc0 None m3 (seg_rom DI.psegsS))) ->
      evt DI.psegsS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) x3 tp x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17
                               (wz 2147483647) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (wz CW.COMP_94) fc0 None m2 (seg_rom DI.psegsS)).
  Proof.
    intros Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p NI av r frame m2 d2 F
           x1 x3 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB P0 PB RR R30 AV NI0 NIBA FR FRS STk MI C136 C144 K.
    pose proof PRE0 as ((HR0 & _ & _ & _ & HSPB & (_ & _ & LOD & _ & SAP & TPR) & (_ & EAP1 & EAP2) & _ & HATOP & _) &
                        (HTP & _)).
    apply (cd_lower _ _ _ CD_GE) in LOD.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
     
    assert (STEP : forall Q' : machine_state -> Prop,
              (forall (m3 : mem) (a0 a3 : word),
                 FR.munch [(p + 136, p + 144); (p + 144, p + 148)] m2 m3 -> FR.wmono DI.psegsS m2 m3 -> mem_inv DI.psegsS m3 ->
                 rw_cells DI.psegsS m3 (p + 136) [C8 (wz (NI + r))] -> rw_cells DI.psegsS m3 (p + 144) [C4 (wz (av - r))] ->
                 evt DI.psegsS Q' (MS (mkR x1 (wz (SP + -96)) x3 tp x5 x6 x7 (wz p) x9 a0 (wz (NI + r))
                                          (wz r) a3 (wz r) x15 x16 x17 (wz 2147483647) x19 x20 x21 x22 x23 x24 x25 x26 x27
                                          x28 x29 x30 x31)
                                   F (wz CW.COMP_74) fc0 None m3 (seg_rom DI.psegsS))) ->
              evt DI.psegsS Q' (MS (mkR x1 (wz (SP + -96)) x3 tp x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17
                                       (wz 2147483647) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                F (wz CW.COMP_94) fc0 None m2 (seg_rom DI.psegsS))).
    { intros Q' K'. destruct (Z_lt_dec av 2147483648) as [Hs|Hb].
      - apply (CW.comp_wrM _ p av r NI m2 F fc0); [lia| lia| lia| lia| lia| lia| exact C136| exact C144| exact MI|].
        intros m3 MU3 WM3 MI3 C136' C144'. exact (K' m3 _ _ MU3 WM3 MI3 C136' C144').
      - apply (CW.comp_wrMH _ p av r NI m2 F fc0); [lia| lia| lia| lia| lia| lia| exact C136| exact C144| exact MI|].
        intros m3 a0 a3 MU3 WM3 MI3 C136' C144'. exact (K' m3 a0 a3 MU3 WM3 MI3 C136' C144'). }
    apply STEP. intros m3 a0 a3 MU3 WM3 MI3 C136' C144'.
    assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 136 <= a < p + 144) -> ~ (p + 144 <= a < p + 148) ->
                    m3 (wa a) = m2 (wa a))
      by exact (munch2_agree _ _ _ _ m2 m3 MU3).
    assert (FR3 : rw_cells DI.psegsS m3 (SP + -96) frame).
    { apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ FR WM3). intros a Ha. rewrite FRS in Ha.
      apply AG3; clear - Ha PB HATOP LOD SPR HA0; lia. }
    assert (ST3 : stk DI.psegsS m3 lo (SP + -96)).
    { apply (FR.stk_transport_disjoint DI.psegsS _ m2 m3 lo (SP + -96) STk MU3 WM3). cbn. clear - PB HATOP LOD; lia. }
    assert (RPw : cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B).
    { apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun a => X a \/ False) X lo m0 st0 d2 m2 LBL fc0 B RP). intros a [H|[]]. exact H. }
    pose proof RPw as ((_ & _ & _ & RH2 & _ & _ & SC2 & EC2 & _) & _).
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    assert (APT : TS.SYS_END SYS_B <= p \/ p + 248 <= TS.PLAN_TAB SYS_B).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)))
        as [H|H]; [right| left]; clear - H; lia. }
    assert (APE : errno_addr tp + 4 <= p \/ p + 248 <= errno_addr tp).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (errno_addr (Z_to_bv 64 RATPS)) 4 (or_introl (conj eq_refl eq_refl))) as [H|H]; rewrite <- HTP in H;
        [right| left]; clear - H; lia. }
    assert (STF3 : stk DI.psegsS m3 lo SP).
    { pose proof (FR.stk_of_rw_cells DI.psegsS m3 _ _ FR3) as SK. rewrite FRS in SK.
      replace (SP + -96 + Z.of_nat 96) with SP in SK by lia. exact (FR.stk_merge DI.psegsS m3 lo (SP + -96) SP ST3 SK ltac:(lia)). }
    pose proof (@KIT.gzk_store_cpost rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
    assert (RP3 : cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc0 B).
    { apply (STORE sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B d2 m3 RPw HTP HATOP ltac:(lia) HSPB BLW WM3 MI3 STF3);
        [| | | reflexivity| reflexivity| reflexivity| reflexivity].
      - intros x Hx1 Hx2 Hx3. apply MU3. cbn [FR.outside].
        split; [| split; [| exact I]]; intros Hp; apply Hx2;
          (split; [apply XSB; clear - Hp; lia| apply XIN, XSB; clear - Hp; lia]).
      - apply (SCP.sys_cells_magree DI.psegsS SYS_B _ m2 m3 _ (munch2_magree DI.psegsS _ _ _ _ m2 m3 MU3 WM3)); [| exact SC2].
        intros a Ha. unfold TS.PLAN_TAB, TS.SYS_END in *. split; clear - Ha APT; lia.
      - apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ EC2 WM3). intros a Ha. cbn [cells_size csize] in Ha.
        pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
        apply AG3; clear - Ha APE TPR TPRg; lia. }
    exact (K m3 a0 a3 MU3 WM3 RP3 FR3 ST3 MI3 C136' C144').
  Qed.

  

  Lemma comp_dafter_done :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p NI av : Z) (frame : list cell) (m2 : mem) (d2 : DS)
           (F : bvmap 5 word) (x1 x3 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
                               x30 x31 : word),
      cpre CD CT m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (fun a => X a \/ False) lo m0 st0 d2 m2 LBL fc0 B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      0 <= p -> p + 248 <= ATOP -> 0 < av < 2^31 -> 0 < NI -> NI + av <= 2^64 ->
      rw_cells DI.psegsS m2 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk DI.psegsS m2 lo (bv_unsigned sp + -96) -> mem_inv DI.psegsS m2 ->
      rw_cells DI.psegsS m2 (p + 136) [C8 (wz NI)] -> rw_cells DI.psegsS m2 (p + 144) [C4 (wz av)] ->
      (forall m3 : mem,
         FR.munch [(p + 136, p + 144); (p + 144, p + 148)] m2 m3 -> FR.wmono DI.psegsS m2 m3 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc0 B ->
         rw_cells DI.psegsS m3 (bv_unsigned sp + -96) frame -> stk DI.psegsS m3 lo (bv_unsigned sp + -96) ->
         mem_inv DI.psegsS m3 ->
         rw_cells DI.psegsS m3 (p + 136) [C8 (wz (NI + av))] -> rw_cells DI.psegsS m3 (p + 144) [C4 (wz 0)] ->
         evt DI.psegsS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) x3 tp x5 x6 x7 (wz p) x9 (wz 0) (wz (NI + av)) (wz av)
                                  (wz av) (wz av) x15 x16 x17 (wz 0) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (wz CW.COMP_28c) fc0 None m3 (seg_rom DI.psegsS))) ->
      evt DI.psegsS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) x3 tp x5 x6 x7 (wz p) x9 (wz av) x11 x12 x13 x14 x15 x16 x17
                               (wz 2147483647) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (wz CW.COMP_94) fc0 None m2 (seg_rom DI.psegsS)).
  Proof.
    intros Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p NI av frame m2 d2 F
           x1 x3 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB P0 PB AV NI0 NIBA FR FRS STk MI C136 C144 K.
    pose proof PRE0 as ((HR0 & _ & _ & _ & HSPB & (_ & _ & LOD & _ & SAP & TPR) & (_ & EAP1 & EAP2) & _ & HATOP & _) &
                        (HTP & _)).
    apply (cd_lower _ _ _ CD_GE) in LOD.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    apply (CW.comp_wrD _ p av NI m2 F fc0); [lia| lia| lia| lia| lia| exact C136| exact C144| exact MI|].
    intros m3 MU3 WM3 MI3 C136' C144'.
    assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 136 <= a < p + 144) -> ~ (p + 144 <= a < p + 148) ->
                    m3 (wa a) = m2 (wa a))
      by exact (munch2_agree _ _ _ _ m2 m3 MU3).
    assert (FR3 : rw_cells DI.psegsS m3 (SP + -96) frame).
    { apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ FR WM3). intros a Ha. rewrite FRS in Ha.
      apply AG3; clear - Ha PB HATOP LOD SPR HA0; lia. }
    assert (ST3 : stk DI.psegsS m3 lo (SP + -96)).
    { apply (FR.stk_transport_disjoint DI.psegsS _ m2 m3 lo (SP + -96) STk MU3 WM3). cbn. clear - PB HATOP LOD; lia. }
    assert (RPw : cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B).
    { apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun a => X a \/ False) X lo m0 st0 d2 m2 LBL fc0 B RP). intros a [H|[]]. exact H. }
    pose proof RPw as ((_ & _ & _ & RH2 & _ & _ & SC2 & EC2 & _) & _).
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    assert (APT : TS.SYS_END SYS_B <= p \/ p + 248 <= TS.PLAN_TAB SYS_B).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)))
        as [H|H]; [right| left]; clear - H; lia. }
    assert (APE : errno_addr tp + 4 <= p \/ p + 248 <= errno_addr tp).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (errno_addr (Z_to_bv 64 RATPS)) 4 (or_introl (conj eq_refl eq_refl))) as [H|H]; rewrite <- HTP in H;
        [right| left]; clear - H; lia. }
    assert (STF3 : stk DI.psegsS m3 lo SP).
    { pose proof (FR.stk_of_rw_cells DI.psegsS m3 _ _ FR3) as SK. rewrite FRS in SK.
      replace (SP + -96 + Z.of_nat 96) with SP in SK by lia. exact (FR.stk_merge DI.psegsS m3 lo (SP + -96) SP ST3 SK ltac:(lia)). }
    pose proof (@KIT.gzk_store_cpost rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
    assert (RP3 : cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc0 B).
    { apply (STORE sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B d2 m3 RPw HTP HATOP ltac:(lia) HSPB BLW WM3 MI3 STF3);
        [| | | reflexivity| reflexivity| reflexivity| reflexivity].
      - intros x Hx1 Hx2 Hx3. apply MU3. cbn [FR.outside].
        split; [| split; [| exact I]]; intros Hp; apply Hx2;
          (split; [apply XSB; clear - Hp; lia| apply XIN, XSB; clear - Hp; lia]).
      - apply (SCP.sys_cells_magree DI.psegsS SYS_B _ m2 m3 _ (munch2_magree DI.psegsS _ _ _ _ m2 m3 MU3 WM3)); [| exact SC2].
        intros a Ha. unfold TS.PLAN_TAB, TS.SYS_END in *. split; clear - Ha APT; lia.
      - apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ EC2 WM3). intros a Ha. cbn [cells_size csize] in Ha.
        pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
        apply AG3; clear - Ha APE TPR TPRg; lia. }
    exact (K m3 MU3 WM3 RP3 FR3 ST3 MI3 C136' C144').
  Qed.

  

  Lemma comp_dloop :
    forall (f : nat) (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p ia fd : Z) (frame : list cell) (F : bvmap 5 word)
           (ext : list Z) (g : GS.gzst) (mk : mem) (dk : DS) (ag : word)
           (x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      cpre CD CT m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      0 <= p -> p + 248 <= ATOP -> -2^31 <= fd < 2^31 -> GS.gz_fd g = fd -> cells_size frame = 96%nat ->
      0 <= WM.ptr_off (GS.gz_next_in g) -> 0 < in_addr ia g ->
      (forall a, in_addr ia g <= a < in_addr ia g + GS.gz_avail_in g -> ~ GC.gz_xsys SYS_B sched_fp tp a) ->
      (in_addr ia g + GS.gz_avail_in g <= lo \/ bv_unsigned sp <= in_addr ia g) ->
      (in_addr ia g + GS.gz_avail_in g <= p \/ p + 248 <= in_addr ia g) ->
      0 < GS.gz_avail_in g < 2^32 -> (Z.to_nat (GS.gz_avail_in g) < f)%nat ->
      length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g) -> Forall (fun b => 0 <= b < 256) (WM.in_src g ext) ->
      cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc0 B ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 -> dk = ZK.zexit (ghost_of dk) d0 ->
      rw_cells DI.psegsS mk (bv_unsigned sp + -96) frame -> stk DI.psegsS mk lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS mk (p + 136) [C8 (wz (in_addr ia g))] ->
      rw_cells DI.psegsS mk (p + 144) [C4 (wz (GS.gz_avail_in g))] ->
      rw_cells DI.psegsS mk (p + 28) [C4 (wz fd)] -> rw_cells DI.psegsS mk (p + 76) [C4 ag] ->
      bytes_at DI.psegsS mk (in_addr ia g) (map (Z_to_bv 8) (WM.in_src g ext)) ->
      (forall (gh' : ZH.zgS) (m3 : mem) (d3 : DS)
              (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         WM.wr_direct (ZH.hooksS ZHooksD.G0) f g ext (ghost_of dk) =
           Prog.MRet ((true, fst (WM.in_adv (GS.gz_set_again 0 g) ext (GS.gz_avail_in g)),
                       snd (WM.in_adv (GS.gz_set_again 0 g) ext (GS.gz_avail_in g))), gh') ->
         gh' = ghost_of d3 -> d3 = ZK.zexit (ghost_of d3) d0 -> cpost sp tp LB LBL X lo m0 st0 d3 m3 LBL fc0 B ->
         DState.d_sched32 d3 = DState.d_sched32 d0 -> DState.d_cfg d3 = DState.d_cfg d0 ->
         DState.d_alloc_n d3 = DState.d_alloc_n d0 ->
         rw_cells DI.psegsS m3 (bv_unsigned sp + -96) frame -> stk DI.psegsS m3 lo (bv_unsigned sp + -96) ->
         mem_inv DI.psegsS m3 -> FR.wmono DI.psegsS mk m3 ->
         rw_cells DI.psegsS m3 (p + 136) [C8 (wz (in_addr ia g + GS.gz_avail_in g))] ->
         rw_cells DI.psegsS m3 (p + 144) [C4 (wz 0)] -> rw_cells DI.psegsS m3 (p + 76) [C4 (wz 0)] ->
         (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
            ~ (p + 136 <= a < p + 148) -> m3 (wa a) = mk (wa a)) ->
         evt DI.psegsS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (bv_unsigned tp + -164)) (wz 0)
                                  y11 y12 y13 y14 y15 y16 y17 (wz 0) x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                           F (wz CW.COMP_28c) fc0 None m3 (seg_rom DI.psegsS))) ->
      (forall (k r : Z) (gh' : ZH.zgS) (m2 : mem) (d2 : DS)
              (y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         0 <= k < GS.gz_avail_in g ->
         WM.wr_direct (ZH.hooksS ZHooksD.G0) f g ext (ghost_of dk) =
           Prog.MRet ((false, fst (WM.in_adv (GS.gz_set_again 0 g) ext k), snd (WM.in_adv (GS.gz_set_again 0 g) ext k)),
                      gh') ->
         gh' = ghost_of d2 -> d2 = ZK.zexit (ghost_of d2) d0 -> -2^31 <= r < 0 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B ->
         DState.d_sched32 d2 = DState.d_sched32 d0 -> DState.d_cfg d2 = DState.d_cfg d0 ->
         DState.d_alloc_n d2 = DState.d_alloc_n d0 ->
         rw_cells DI.psegsS m2 (bv_unsigned sp + -96) frame -> stk DI.psegsS m2 lo (bv_unsigned sp + -96) ->
         mem_inv DI.psegsS m2 -> FR.wmono DI.psegsS mk m2 ->
         rw_cells DI.psegsS m2 (p + 136) [C8 (wz (in_addr ia g + k))] ->
         rw_cells DI.psegsS m2 (p + 144) [C4 (wz (GS.gz_avail_in g - k))] ->
         rw_cells DI.psegsS m2 (p + 76) [C4 (wz 0)] ->
         (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
            ~ (p + 136 <= a < p + 148) -> m2 (wa a) = mk (wa a)) ->
         evt DI.psegsS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (bv_unsigned tp + -164)) (wz r)
                                  y11 (wz r) y13 y14 y15 y16 y17 (wz 2147483647) x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29
                                  y30 y31)
                           F (wz CW.COMP_21c) fc0 None m2 (seg_rom DI.psegsS))) ->
      evt DI.psegsS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz (bv_unsigned tp + -164)) x10
                               (wz (in_addr ia g)) x12 x13 x14 x15 x16 x17 (wz 2147483647) x19 x20 x21 x22 x23 x24 x25 x26
                               x27 x28 x29 x30 x31)
                        F (wz CW.COMP_74) fc0 None mk (seg_rom DI.psegsS)).
  Proof.
    induction f as [|f IH];
      intros Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p ia fd frame F ext g mk dk ag
             x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
             PRE0 XIN XSB P0 PB FD GFD FRS PO NI0 SRCX POS NIAP AV FUEL LBS BYT RP DS DC DA DKE FR STk C136 C144 C28 C76
             CIN KOK KERR;
      [exfalso; lia|].
    set (av := GS.gz_avail_in g) in *.
    eapply (comp_dstep_call Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p (in_addr ia g) av fd ag (WM.in_src g ext) frame
              mk dk F x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
              PRE0 RP XIN XSB DS DC DA P0 PB AV FD NI0 SRCX POS NIAP LBS BYT FR FRS STk C136 C144 C28 C76 CIN).
    intros r e' s' m2 t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 SW RP2 FR2 ST2 MI2 WMK2 C136' C144' C28' C76' CIN2 LAG2.
    set (d2 := ZK.zexit (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []) dk) in *.
    assert (GH2 : ZH.gs_with (ghost_of dk) (ZH.gs_tick (ghost_of dk)) s' e' (ZH.gs_log (ghost_of dk)) = ghost_of d2)
      by reflexivity.
    assert (DKE2 : d2 = ZK.zexit (ghost_of d2) d0).
    { change (ghost_of d2) with (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []).
      unfold d2. rewrite <- (zexit_zexit (ghost_of dk) _ d0). f_equal. exact DKE. }
     
    assert (MSTEP : WM.wr_direct (ZH.hooksS ZHooksD.G0) (S f) g ext (ghost_of dk) =
                    if r <? 0 then Prog.MRet ((false, GS.gz_set_again 0 g, ext), ghost_of d2)
                    else let '(g2, ext2) := WM.in_adv (GS.gz_set_again 0 g) ext r in
                         WM.wr_direct (ZH.hooksS ZHooksD.G0) f g2 ext2 (ghost_of d2)).
    { rewrite (wr_direct_step f g ext (ghost_of dk)) by lia. cbv zeta. fold av.
      change (ZH.gs_sys (ghost_of dk)) with (DslZlibS.zt_sys (DState.d_t dk)). rewrite GFD, SW.
      first [rewrite GH2; reflexivity| reflexivity]. }
     
    assert (ZLW : Prelim.zlength (WM.zfirst (Z.min av WM.WMAX) (WM.in_src g ext)) = Z.min av 1073741824).
    { unfold Prelim.zlength, WM.zfirst, WM.WMAX. rewrite length_firstn, LBS. lia. }
    pose proof (GzRunFacts.sys_write_res (DslZlibS.zt_sys (DState.d_t dk)) 0 fd
                  (WM.zfirst (Z.min av WM.WMAX) (WM.in_src g ext)) (Prelim.zlength (WM.zfirst (Z.min av WM.WMAX) (WM.in_src g ext)))
                  false ltac:(rewrite ZLW; clear - AV; lia)) as RES.
    rewrite SW in RES. cbn [fst] in RES. rewrite ZLW in RES.
    pose proof (sys_write_pos (DslZlibS.zt_sys (DState.d_t dk)) 0 fd (WM.zfirst (Z.min av WM.WMAX) (WM.in_src g ext))
                  (Prelim.zlength (WM.zfirst (Z.min av WM.WMAX) (WM.in_src g ext))) ltac:(rewrite ZLW; clear - AV; lia))
      as WPOS.
    rewrite SW in WPOS. cbn [fst] in WPOS.
    destruct (Z_lt_dec r 0) as [RN|RNN].
    -  
      apply (CW.comp_wrN _ r m2 F fc0); [clear - RES RN; lia|].
      rewrite <- (Z.add_0_r (in_addr ia g)) in C136'. rewrite <- (Z.sub_0_r av) in C144'.
      apply (KERR 0 r (ghost_of d2) m2 d2);
        [clear - AV; lia| | reflexivity| exact DKE2| clear - RES RN; lia| | exact DS| exact DC| exact DA| exact FR2|
         exact ST2| exact MI2| exact WMK2| exact C136'| exact C144'| exact C76'| ].
      + rewrite MSTEP. replace (r <? 0) with true by (symmetry; apply Z.ltb_lt; exact RN).
        rewrite in_adv_zero. reflexivity.
      + apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
                 sp tp LB LBL (fun a => X a \/ False) X lo m0 st0 d2 m2 LBL fc0 B RP2). intros a [H|[]]. exact H.
      + intros a Ha Hl H76 H136. exact (LAG2 a Ha Hl H76).
    - assert (R1 : 1 <= r <= av) by (clear - RES RNN WPOS AV; lia).
      assert (R30 : r <= 2^30) by (clear - RES RNN; lia).
      destruct (in_adv_facts ia g ext r PO ltac:(clear - R1; lia) LBS) as (SRC2 & NI2 & AV2 & PO2 & FD2).
      destruct (WM.in_adv (GS.gz_set_again 0 g) ext r) as [ga eb] eqn:EA. cbn [fst snd] in SRC2, NI2, AV2, PO2, FD2.
      assert (MSTEP2 : WM.wr_direct (ZH.hooksS ZHooksD.G0) (S f) g ext (ghost_of dk)
                       = WM.wr_direct (ZH.hooksS ZHooksD.G0) f ga eb (ghost_of d2)).
      { rewrite MSTEP. replace (r <? 0) with false by (symmetry; apply Z.ltb_ge; clear - R1; lia). reflexivity. }
      assert (AG3 : forall (m3 : mem), FR.munch [(p + 136, p + 144); (p + 144, p + 148)] m2 m3 ->
                      forall a, 0 <= a < 2^64 -> ~ (p + 136 <= a < p + 144) -> ~ (p + 144 <= a < p + 148) ->
                      m3 (wa a) = m2 (wa a))
        by (intros m3 MU3; exact (munch2_agree _ _ _ _ m2 m3 MU3)).
      pose proof (@ATOP_hi rc) as HAH.
      destruct (LM.bytes_at_bound DI.psegsS _ _ _ CIN) as (_ & NIR).
      rewrite length_map, LBS, Z2Nat.id in NIR by (clear - AV; lia).
      destruct (Z.eq_dec r av) as [RA|RA].
      +  
        subst r.
        eapply (comp_dafter_done Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p (in_addr ia g) av frame m2 d2 F);
          [exact PRE0| exact RP2| exact XIN| exact XSB| exact P0| exact PB| clear - R1 R30; lia| exact NI0| exact NIR| exact FR2|
           exact FRS| exact ST2| exact MI2| exact C136'| exact C144'|].
        intros m3 MU3 WM3 RP3 FR3 ST3 MI3 C136'' C144''.
        apply (KOK (ghost_of d2) m3 d2);
          [ | reflexivity| exact DKE2| exact RP3| exact DS| exact DC| exact DA| exact FR3| exact ST3| exact MI3|
            exact (FR.wmono_trans DI.psegsS _ _ _ WMK2 WM3)| exact C136''| exact C144''| | ].
        * rewrite MSTEP2, EA. cbn [fst snd].
          destruct f as [|f']; cbn [WM.wr_direct]; [reflexivity|].
          rewrite AV2. replace (av - av) with 0 by lia. reflexivity.
        * apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ C76' WM3). intros a Ha. cbn [cells_size csize] in Ha.
          apply (AG3 m3 MU3); clear - Ha P0 PB HAH; lia.
        * intros a Ha Hl H76 H136. rewrite (AG3 m3 MU3 a Ha ltac:(clear - H136; lia) ltac:(clear - H136; lia)).
          exact (LAG2 a Ha Hl H76).
      +  
        assert (R2 : 1 <= r < av) by (clear - R1 RA; lia).
        eapply (comp_dafter_more Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p (in_addr ia g) av r frame m2 d2 F);
          [exact PRE0| exact RP2| exact XIN| exact XSB| exact P0| exact PB| exact R2| exact R30| clear - AV; lia| exact NI0|
           exact NIR| exact FR2| exact FRS| exact ST2| exact MI2| exact C136'| exact C144'|].
        intros m3 a0 a3 MU3 WM3 RP3 FR3 ST3 MI3 C136'' C144''.
        rewrite <- NI2 in C136'' |- *.
        rewrite <- AV2 in C144''.
        assert (C28m : rw_cells DI.psegsS m3 (p + 28) [C4 (wz fd)]).
        { apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ C28' WM3). intros a Ha. cbn [cells_size csize] in Ha.
          apply (AG3 m3 MU3); clear - Ha P0 PB HAH; lia. }
        assert (C76m : rw_cells DI.psegsS m3 (p + 76) [C4 (wz 0)]).
        { apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ C76' WM3). intros a Ha. cbn [cells_size csize] in Ha.
          apply (AG3 m3 MU3); clear - Ha P0 PB HAH; lia. }
        assert (CINm : bytes_at DI.psegsS m3 (in_addr ia g) (map (Z_to_bv 8) (WM.in_src g ext))).
        { apply (bytes_at_agree DI.psegsS m2 m3 _ _ CIN2). intros a Ha.
          rewrite length_map, LBS, Z2Nat.id in Ha by (clear - AV; lia).
          apply (AG3 m3 MU3); clear - Ha NIAP AV P0 PB NIR NI0 HAH; lia. }
        pose proof (bytes_at_skip DI.psegsS m3 _ _ (Z.to_nat r) ltac:(rewrite length_map, LBS; clear - R2; lia) CINm)
          as CIN3.
        rewrite skipn_map, <- SRC2, Z2Nat.id, <- NI2 in CIN3 by (clear - R2; lia).
        assert (LEN2 : length (WM.in_src ga eb) = Z.to_nat (GS.gz_avail_in ga)).
        { rewrite SRC2, length_skipn, LBS, AV2. clear - R2 AV; lia. }
        apply (IH Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p ia fd frame F eb ga m3 d2 (wz 0));
          [exact PRE0| exact XIN| exact XSB| exact P0| exact PB| exact FD| rewrite FD2; exact GFD| exact FRS| exact PO2|
           rewrite NI2; clear - NI0 R2; lia| | rewrite NI2, AV2; clear - POS R2 AV; lia|
           rewrite NI2, AV2; clear - NIAP R2 AV; lia| rewrite AV2; clear - R2 AV; lia| rewrite AV2; clear - R2 FUEL; lia|
           exact LEN2| rewrite SRC2; apply forall_skipn_keep; exact BYT| exact RP3| exact DS| exact DC| exact DA|
           exact DKE2| exact FR3|
           exact ST3| exact C136''| exact C144''| exact C28m| exact C76m| exact CIN3| | ].
        * intros a Ha. rewrite NI2, AV2 in Ha. apply SRCX. clear - Ha R2 AV; lia.
        * intros gh' m4 d3 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 EQ GH DKE3 RP4 DS3 DC3 DA3 FR4 ST4 MI4
                 WMK4 C136f C144f C76f AG4.
          rewrite NI2, AV2 in C136f.
          replace (in_addr ia g + r + (GS.gz_avail_in g - r)) with (in_addr ia g + GS.gz_avail_in g) in C136f by lia.
          apply (KOK gh' m4 d3 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31);
            [ | exact GH| exact DKE3| exact RP4| exact DS3| exact DC3| exact DA3| exact FR4| exact ST4| exact MI4|
              exact (FR.wmono_trans DI.psegsS _ _ _ (FR.wmono_trans DI.psegsS _ _ _ WMK2 WM3) WMK4)|
              exact C136f| exact C144f| exact C76f| ].
          -- rewrite MSTEP2, EQ.
             rewrite (in_adv_compose g ext r (GS.gz_avail_in ga) ga eb ltac:(clear - R2; lia)
                        ltac:(rewrite AV2; clear - R2 AV; lia) EA).
             rewrite AV2. replace (r + (GS.gz_avail_in g - r)) with (GS.gz_avail_in g) by lia. reflexivity.
          -- intros a Ha Hl H76 H136. rewrite (AG4 a Ha Hl H76 H136).
             rewrite (AG3 m3 MU3 a Ha ltac:(clear - H136; lia) ltac:(clear - H136; lia)). exact (LAG2 a Ha Hl H76).
        * intros k' r' gh' m4 d4 y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 K' EQ GH DKE4 RR RP4 DS4 DC4 DA4 FR4
                 ST4 MI4 WMK4 C136f C144f C76f AG4.
          rewrite AV2 in K', C144f. rewrite NI2 in C136f.
          replace (in_addr ia g + r + k') with (in_addr ia g + (r + k')) in C136f by lia.
          replace (GS.gz_avail_in g - r - k') with (GS.gz_avail_in g - (r + k')) in C144f by lia.
          apply (KERR (r + k') r' gh' m4 d4 y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31);
            [clear - K' R2 AV; lia| | exact GH| exact DKE4| exact RR| exact RP4| exact DS4| exact DC4| exact DA4| exact FR4|
             exact ST4| exact MI4| exact (FR.wmono_trans DI.psegsS _ _ _ (FR.wmono_trans DI.psegsS _ _ _ WMK2 WM3) WMK4)|
             exact C136f| exact C144f| exact C76f| ].
          -- rewrite MSTEP2, EQ, (in_adv_compose g ext r k' ga eb ltac:(clear - R2; lia) ltac:(clear - K'; lia) EA).
             reflexivity.
          -- intros a Ha Hl H76 H136. rewrite (AG4 a Ha Hl H76 H136).
             rewrite (AG3 m3 MU3 a Ha ltac:(clear - H136; lia) ltac:(clear - H136; lia)). exact (LAG2 a Ha Hl H76).
  Qed.

  

  Lemma comp_wstep_call :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p XN NO fd : Z) (ag : word) (bs : list Z)
           (frame : list cell) (mk : mem) (dk : DS) (F : bvmap 5 word)
           (x1 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
      cpre CD CT m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc0 B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 ->
      0 <= p -> p + 248 <= ATOP -> 0 < XN -> XN < NO -> NO <= ATOP -> -2^31 <= fd < 2^31 ->
      (forall a, XN <= a < NO -> ~ GC.gz_xsys SYS_B sched_fp tp a) ->
      (NO <= lo \/ bv_unsigned sp <= XN) -> (NO <= p \/ p + 248 <= XN) ->
      length bs = Z.to_nat (NO - XN) -> Forall (fun b => 0 <= b < 256) bs ->
      rw_cells DI.psegsS mk (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk DI.psegsS mk lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS mk (p + 8) [C8 (wz XN)] -> rw_cells DI.psegsS mk (p + 160) [C8 (wz NO)] ->
      rw_cells DI.psegsS mk (p + 28) [C4 (wz fd)] -> rw_cells DI.psegsS mk (p + 76) [C4 ag] ->
      bytes_at DI.psegsS mk XN (map (Z_to_bv 8) bs) ->
      (forall (r e' : Z) (s' : SysState.sysS) (m2 : mem) (t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 : word),
         SysState.sys_write (DslZlibS.zt_sys (DState.d_t dk)) 0 fd (WM.zfirst (Z.min (NO - XN) WM.WMAX) bs)
           (Prelim.zlength (WM.zfirst (Z.min (NO - XN) WM.WMAX) bs)) false = (r, e', s') ->
         cpost sp tp LB LBL (fun a => X a \/ False) lo m0 st0
           (ZK.zexit (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []) dk) m2 LBL fc0 B ->
         rw_cells DI.psegsS m2 (bv_unsigned sp + -96) frame -> stk DI.psegsS m2 lo (bv_unsigned sp + -96) ->
         mem_inv DI.psegsS m2 -> FR.wmono DI.psegsS mk m2 ->
         rw_cells DI.psegsS m2 (p + 8) [C8 (wz XN)] -> rw_cells DI.psegsS m2 (p + 160) [C8 (wz NO)] ->
         rw_cells DI.psegsS m2 (p + 28) [C4 (wz fd)] -> rw_cells DI.psegsS m2 (p + 76) [C4 (wz 0)] ->
         bytes_at DI.psegsS m2 XN (map (Z_to_bv 8) bs) ->
         (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) -> m2 (wa a) = mk (wa a)) ->
         evt DI.psegsS Q (MS (mkR (wz CW.COMP_19c) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) x9 (wz r)
                                  b1 b2 b3 b4 b5 b6 b7 x18 (wz (bv_unsigned tp + -164)) x20 x21 x22 x23 x24 (wz NO)
                                  x26 x27 t3 t4 t5 t6)
                           F (wz CW.COMP_19c) fc0 None m2 (seg_rom DI.psegsS))) ->
      evt DI.psegsS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) x9 x10 (wz XN) x12 x13 x14 x15 x16
                               x17 x18 (wz (bv_unsigned tp + -164)) x20 x21 x22 x23 x24 (wz NO) x26 x27 x28 x29 x30 x31)
                        F (wz CW.COMP_174) fc0 None mk (seg_rom DI.psegsS)).
  Proof.
    intros Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p XN NO fd ag bs frame mk dk F
           x1 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB DS DC DA P0 PB XN0 XNO NOA FD SRCX0 POS NIAP LBS BYT FR FRS STk HX8 HX160 C28 C76 CIN K.
    set (av := NO - XN) in *. assert (AVD : av = NO - XN) by reflexivity.
    assert (AV : 0 < av) by (rewrite AVD; lia).
    destruct (LM.bytes_at_bound DI.psegsS _ _ _ CIN) as (_ & NIR).
    rewrite length_map, LBS, Z2Nat.id in NIR by (clear - AV; lia).
    assert (SRCX : forall a, XN <= a < XN + av -> ~ GC.gz_xsys SYS_B sched_fp tp a)
      by (intros a Ha; apply SRCX0; clear - Ha AVD; lia).
    change (keep (NO <= lo \/ bv_unsigned sp <= XN)) in POS.
    change (keep (NO <= p \/ p + 248 <= XN)) in NIAP.
    pose proof PRE0 as ((HR0 & HL0 & HND0 & HAUX0 & HSPB & (SC0 & ST0 & LOD & MI0 & SAP & TPR) & (EC0 & EAP1 & EAP2) &
                         HSCH & HATOP & HBRK) &
                        (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof RP as ((MIk & STkk & RAk & RHk & LRk & RPk & SCk & ECk & SRk & LSk) & XPk & NDk & IDSk).
    apply (cd_lower _ _ _ CD_GE) in LOD.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    set (SP := bv_unsigned sp) in *. set (E := bv_unsigned tp + -164) in *.
     
    assert (EBL : E + 4 <= ATOP).
    { assert (Ht : GC.gz_tsys SYS_B tp (E + 3)) by (unfold GC.gz_tsys; right; unfold E; lia).
      rewrite HTP in Ht. pose proof (GZ_TSYS_BELOW _ Ht). lia. }
    assert (EQE : E = errno_addr (Z_to_bv 64 RATPS)) by (subst E; subst tp; reflexivity).
    assert (SEPH : E + 4 <= p \/ p + 248 <= E).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(lia) E 4
                  (or_introl (conj EQE eq_refl))); lia. }
     
    set (put := Z.min av 1073741824).
    assert (PUT : 0 < put <= av /\ put <= 1073741824) by (unfold put; lia).
    assert (STEP1 : forall Q' : machine_state -> Prop,
              (forall m1 : mem,
                 FR.munch [(E, E + 4); (p + 76, p + 80)] mk m1 -> FR.wmono DI.psegsS mk m1 -> mem_inv DI.psegsS m1 ->
                 rw_cells DI.psegsS m1 E [C4 (wz 0)] -> rw_cells DI.psegsS m1 (p + 76) [C4 (wz 0)] ->
                 rw_cells DI.psegsS m1 (p + 28) [C4 (wz fd)] ->
                 evt DI.psegsS Q' (MS (mkR x1 (wz (SP + -96)) gp tp x5 x6 x7 (wz p) x9 (wz fd) (wz XN) (wz put) x13 x14
                                          x15 x16 x17 x18 (wz E) x20 x21 x22 x23 x24 (wz NO) x26 x27 x28 x29 x30 x31)
                                   F (wz CW.COMP_198) fc0 None m1 (seg_rom DI.psegsS))) ->
              evt DI.psegsS Q' (MS (mkR x1 (wz (SP + -96)) gp tp x5 x6 x7 (wz p) x9 x10 (wz XN) x12 x13 x14 x15 x16 x17
                                       x18 (wz E) x20 x21 x22 x23 x24 (wz NO) x26 x27 x28 x29 x30 x31)
                                F (wz CW.COMP_174) fc0 None mk (seg_rom DI.psegsS))).
    { intros Q' K'. unfold put in K'.
      destruct (Z_lt_dec av 1073741824) as [S1|S1].
      - rewrite (Z.min_l av 1073741824) in K' by lia.
        apply (CW.comp_wbS _ p NO XN fd E mk F fc0 (wz (DslZlibS.zt_errno (DState.d_t dk))) ag);
          [lia| lia| lia| lia| lia| exact FD| lia| lia| exact SEPH| exact ECk| exact C76| exact C28| exact MIk| exact K'].
      - rewrite (Z.min_r av 1073741824) in K' by lia.
        apply (CW.comp_wbB _ p NO XN fd E mk F fc0 (wz (DslZlibS.zt_errno (DState.d_t dk))) ag);
          [lia| lia| lia| lia| lia| exact FD| lia| lia| exact SEPH| exact ECk| exact C76| exact C28| exact MIk| exact K']. }
    apply STEP1. intros m1 MU1 WM1 MI1 CE1 C76' C28'.
    assert (AG1 : forall a, 0 <= a < 2^64 -> ~ (E <= a < E + 4) -> ~ (p + 76 <= a < p + 80) -> m1 (wa a) = mk (wa a))
      by exact (munch2_agree E (E + 4) (p + 76) (p + 80) mk m1 MU1).
    assert (FR1 : rw_cells DI.psegsS m1 (SP + -96) frame).
    { apply (GSP.rw_cells_agree DI.psegsS mk m1 _ _ FR WM1). intros a Ha. rewrite FRS in Ha. apply AG1; lia. }
    assert (ST1 : stk DI.psegsS m1 lo (SP + -96)).
    { apply (FR.stk_transport_disjoint DI.psegsS _ mk m1 lo (SP + -96) STk MU1 WM1). cbn. lia. }
    assert (C8' : rw_cells DI.psegsS m1 (p + 8) [C8 (wz XN)]).
    { apply (GSP.rw_cells_agree DI.psegsS mk m1 _ _ HX8 WM1). intros a Ha. cbn [cells_size csize] in Ha. apply AG1; lia. }
    assert (C160' : rw_cells DI.psegsS m1 (p + 160) [C8 (wz NO)]).
    { apply (GSP.rw_cells_agree DI.psegsS mk m1 _ _ HX160 WM1). intros a Ha. cbn [cells_size csize] in Ha.
      apply AG1; lia. }
    assert (CIN1 : bytes_at DI.psegsS m1 XN (map (Z_to_bv 8) bs)).
    { apply (bytes_at_agree DI.psegsS mk m1 XN _ CIN). intros a Ha.
      rewrite length_map, LBS, Z2Nat.id in Ha by (clear - AV; lia).
      apply AG1; [clear - Ha XN0 NIR; lia| |].
      - intros Hx. apply (SRCX a ltac:(clear - Ha; lia)). unfold GC.gz_xsys. right. left. clear - Hx. unfold E in Hx. lia.
      - intros Hx. clear - Hx Ha NIAP AVD. unfold keep in NIAP. lia. }
     
    assert (APT : keep (XN + av <= TS.PLAN_TAB SYS_B \/ TS.SYS_END SYS_B <= XN)).
    { unfold keep. destruct (comp_notx_apart tp XN av SRCX ltac:(clear - AV; lia) (TS.PLAN_TAB SYS_B)
                  (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl))) as [H|H];
        [left| right]; clear - H; lia. }
    assert (APS : keep (XN + av <= SP + -96 - TS.WRITE_DEPTH \/ SP + -96 <= XN)).
    { unfold keep in POS |- *. unfold TS.WRITE_DEPTH. destruct POS as [H|H]; [left| right]; clear - H HATOP LOD AVD; lia. }
    assert (APE : keep (XN + av <= E \/ E + 4 <= XN)).
    { unfold keep. destruct (comp_notx_apart tp XN av SRCX ltac:(clear - AV; lia) E 4 (or_introl (conj eq_refl eq_refl)))
        as [H|H]; [left| right]; exact H. }
     
    set (d1 := ZK.zexit (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk)
                                 (DslZlibS.zt_sys (DState.d_t dk)) 0 []) dk).
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    assert (STF1 : stk DI.psegsS m1 lo SP).
    { pose proof (FR.stk_of_rw_cells DI.psegsS m1 _ _ FR1) as SK. rewrite FRS in SK.
      replace (SP + -96 + Z.of_nat 96) with SP in SK by lia. exact (FR.stk_merge DI.psegsS m1 lo (SP + -96) SP ST1 SK ltac:(lia)). }
    assert (SC1 : TS.sys_cells DI.psegsS SYS_B m1 (DslZlibS.zt_sys (DState.d_t d1))).
    { apply (SCP.sys_cells_magree DI.psegsS SYS_B _ mk m1 _ (munch2_magree DI.psegsS _ _ _ _ mk m1 MU1 WM1)); [| exact SCk].
      intros a Ha. split.
      - intros He. unfold TS.PLAN_TAB, TS.SYS_END in *. lia.
      - intros Hp. destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(lia)
                               (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)));
          unfold TS.PLAN_TAB, TS.SYS_END in *; lia. }
    pose proof (@KIT.gzk_store_cpost rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
    assert (RP1 : cpost sp tp LB LBL X lo m0 st0 d1 m1 LBL fc0 B).
    { apply (STORE sp tp LB LBL X lo m0 st0 dk mk LBL fc0 B d1 m1 RP HTP HATOP ltac:(lia) HSPB BLW WM1 MI1 STF1);
        [| exact SC1| exact CE1| reflexivity| reflexivity| reflexivity| reflexivity].
      intros x Hx1 Hx2 Hx3. apply MU1. cbn [FR.outside]. split; [| split; [| exact I]].
      - intros He. apply Hx3. unfold GC.gz_tsys. right. exact He.
      - intros Hp. apply Hx2. split; [apply XSB; lia| apply XIN, XSB; lia]. }
     
    pose proof (@KIT.gzk_pre_k rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                  GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT
                  GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 CD CT TS.WRITE_DEPTH 0 96
                  m0 st0 d0 LB LBL ra (wz CW.COMP_19c) sp tp fc0 lo B X st0 d1 m1 LBL fc0) as CP1.
    specialize (CP1 ltac:(lia) eq_refl ltac:(unfold TS.WRITE_DEPTH; lia)
                  ltac:(unfold TS.WRITE_DEPTH; pose proof CD_GE; lia) ltac:(pose proof CT_GE; lia)
                  PRE0 RP1 XIN DS DC DA ltac:(replace (SP - 96) with (SP + -96) by lia; exact ST1)
                  ltac:(unfold CW.COMP_19c; rewrite unsigned_lit by lia; reflexivity)).
    replace (SP - 96) with (SP + -96) in CP1 by lia.
    assert (USP : bv_unsigned (wz (SP + -96)) = SP + -96) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof (KIT.gzk_write_pre DI.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S TS.WRITE_DEPTH 0
                  m1 st0 d1 LB LBL (wz CW.COMP_19c) (wz (SP + -96)) tp fc0 lo B CP1 (Z.le_refl _))
      as (WSC & WEC & WST & WLO & WMI & WS1 & WS2 & WS3 & WTP).
     
    assert (Hw : TS.write_src_len put = put).
    { unfold TS.write_src_len, SysState.zmin, SysState.SSIZE_MAX, SysState.MAX_RW_COUNT.
      replace (put >? 2 ^ 63 - 1) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
      replace (put <? 2147479552) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
    assert (LBP : length (firstn (Z.to_nat put) bs) = Z.to_nat put) by (rewrite length_firstn, LBS; zlia).
    assert (CINP : bytes_at DI.psegsS m1 XN (map (Z_to_bv 8) (firstn (Z.to_nat put) bs))).
    { pose proof CIN1 as CINc. rewrite <- (firstn_skipn (Z.to_nat put) bs), map_app in CINc.
      exact (proj1 (proj1 (LM.bytes_at_app DI.psegsS m1 XN _ _) CINc)). }
    apply (comp_wcall198 SYS_B H_WRITE _ m1 F fc0 (DslZlibS.zt_sys (DState.d_t d1))
             (wz (DslZlibS.zt_errno (DState.d_t d1))) fd put (map (Z_to_bv 8) (firstn (Z.to_nat put) bs)) lo);
      [exact WSC| exact WEC| exact WST| exact WLO| exact FD| lia| | exact WMI| exact WS1| exact WS2| exact WS3| | exact WTP|].
    { intros _. rewrite unsigned_lit by (clear - XN0 NIR AV; lia). split.
      - exact CINP.
      - rewrite length_map, LBP, Hw. reflexivity. }
    { intros _. rewrite unsigned_lit by (clear - XN0 NIR AV; lia). rewrite USP, Hw.
      unfold keep in APT, APS, APE.
      split; [destruct APT as [H|H]; [left| right]; first [clear - H PUT; lia| zlia]|].
      split; [destruct APS as [H|H]; [left| right]; first [clear - H PUT; lia| zlia]|
              destruct APE as [H|H]; [left| right]; first [clear - H PUT; lia| zlia]]. }
    rewrite (bytes_unsigned (firstn (Z.to_nat put) bs) (forall_firstn_keep _ _ _ BYT)).
    replace (bv_unsigned (wz (DslZlibS.zt_errno (DState.d_t d1)))) with 0 by (cbn; rewrite unsigned_lit by lia; reflexivity).
    replace (bv_unsigned (wz XN) =? 0) with false
      by (symmetry; apply Z.eqb_neq; rewrite unsigned_lit by (clear - XN0 NIR AV; lia); clear - XN0; lia).
    change (DslZlibS.zt_sys (DState.d_t d1)) with (DslZlibS.zt_sys (DState.d_t dk)).
    assert (ZL : Prelim.zlength (WM.zfirst (Z.min av WM.WMAX) bs) = put).
    { unfold Prelim.zlength, WM.zfirst, WM.WMAX. fold put. rewrite LBP. first [clear - PUT; lia| lia]. }
    assert (ZF : firstn (Z.to_nat put) bs = WM.zfirst (Z.min av WM.WMAX) bs)
      by (unfold WM.zfirst; f_equal; f_equal; unfold put, WM.WMAX; reflexivity).
    rewrite ZF.
    rewrite <- ZL.
    destruct (SysState.sys_write (DslZlibS.zt_sys (DState.d_t dk)) 0 fd (WM.zfirst (Z.min av WM.WMAX) bs)
                (Prelim.zlength (WM.zfirst (Z.min av WM.WMAX) bs)) false) as [[r e'] s'] eqn:SW.
    intros t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 m2 MU2 WM2 MI2 ST2 SC2 EC2.
     
    set (d2 := ZK.zexit (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []) dk).
    pose proof (@KIT.gzk_tsys_cpost rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS
                  GZ_SCHED_DSTATE GZ_TSYS_BELOW TS.WRITE_DEPTH 0 m1 m2 st0 d1 d2 LB LBL (wz CW.COMP_19c) (wz (SP + -96)) tp
                  fc0 lo B ltac:(unfold TS.WRITE_DEPTH; lia) CP1 MU2 WM2 MI2 ST2 SC2 EC2 eq_refl eq_refl eq_refl eq_refl)
      as CPC.
    pose proof RP1 as ((_ & _ & _ & RH1 & _) & _).
    assert (HXF : forall a, SP + -96 <= a < SP + -96 + Z.of_nat (cells_size frame) ->
                    ~ False /\ ~ GC.gz_xsys SYS_B sched_fp tp a).
    { intros a Ha. rewrite FRS in Ha. split; [exact (fun f => f)|].
      exact (KIT.gzk_frame_not_xsys DI.psegsS SYS_B RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               GZ_SCHED_BELOW CD CT 96 m0 st0 d0 LB LBL ra sp tp fc0 lo B
               ltac:(pose proof CD_GE; lia) PRE0 a ltac:(clear - Ha; lia)). }
    assert (FR2 : rw_cells DI.psegsS m2 (SP + -96) frame)
      by exact (KIT.gzk_keep_frame DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS
                  GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE LB LBL (wz (SP + -96)) tp (fun _ => False) lo m1 st0 d2 m2 LBL fc0 B
                  (SP + -96) frame CPC USP HXF FR1).
    assert (KB : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) -> GC.gz_in_blks (LB ++ LBL) a) ->
                   rw_cells DI.psegsS m1 A cs -> rw_cells DI.psegsS m2 A cs).
    { intros A cs HA C. apply (KIT.gzk_keep_blk DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                                GZ_RPRES_BLK GZ_HEAP_APART_XSYS st0 LB LBL (wz (SP + -96)) tp (fun _ => False) lo m1 st0
                                d2 m2 LBL fc0 B A cs CPC RH1 HTP); [| exact C].
      intros a Ha. split; [exact (HA a Ha)| exact (fun f => f)]. }
    assert (HSB : forall o n, 0 <= o -> o + n <= 248 ->
                    forall a, p + o <= a < p + o + n -> GC.gz_in_blks (LB ++ LBL) a)
      by (intros o n H0 H1 a Ha; apply XIN, XSB; clear - H0 H1 Ha; lia).
    pose proof (KB (p + 8) [C8 (wz XN)]
                  (fun a Ha => HSB 8 8 ltac:(lia) ltac:(lia) a ltac:(cbn [cells_size csize] in Ha; lia)) C8') as C8''.
    pose proof (KB (p + 160) [C8 (wz NO)]
                  (fun a Ha => HSB 160 8 ltac:(lia) ltac:(lia) a ltac:(cbn [cells_size csize] in Ha; lia)) C160') as C160''.
    pose proof (KB (p + 28) [C4 (wz fd)]
                  (fun a Ha => HSB 28 4 ltac:(lia) ltac:(lia) a ltac:(cbn [cells_size csize] in Ha; lia)) C28') as C28''.
    pose proof (KB (p + 76) [C4 (wz 0)]
                  (fun a Ha => HSB 76 4 ltac:(lia) ltac:(lia) a ltac:(cbn [cells_size csize] in Ha; lia)) C76') as C76''.
    assert (CIN2 : bytes_at DI.psegsS m2 XN (map (Z_to_bv 8) bs)).
    { apply (bytes_at_agree DI.psegsS m1 m2 XN _ CIN1). intros a Ha.
      rewrite length_map, LBS, Z2Nat.id in Ha by (clear - AV; lia).
      apply MU2. rewrite (LM.wa_unsigned a) by (clear - Ha XN0 NIR; lia). cbn [FR.outside]. rewrite USP.
      split; [clear - Ha APS; unfold keep in APS; lia| split; [clear - Ha APT; unfold keep in APT; lia|
        split; [clear - Ha APE; unfold keep, E in APE; lia| exact I]]]. }
    rewrite USP in ST2.
    assert (STK2 : stk DI.psegsS m2 (SP - 96) SP).
    { pose proof (FR.stk_of_rw_cells DI.psegsS m2 _ _ FR2) as SK. rewrite FRS in SK.
      replace (SP + -96 + Z.of_nat 96) with SP in SK by lia. replace (SP - 96) with (SP + -96) by lia. exact SK. }
    replace (wz (SP + -96)) with (wz (SP - 96)) in CPC by (f_equal; lia).
    pose proof (@KIT.gzk_inv_extend rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  rclientS GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                  GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT
                  CD CT 96 m0 st0 d0 LB LBL ra sp tp fc0 lo B X (fun _ => False)
                  st0 d1 m1 LBL fc0 st0 d2 m2 LBL fc0 ltac:(pose proof CD_GE; lia) PRE0 RP1 XIN
                  (KIT.gzk_tls_ok RHEAP RATPS GZ_RHEAP_TLS0 st0 (LB ++ LBL) m0 tp X HR0 HTP XIN) DS DC DA CPC STK2) as RP2.
    assert (LAG2 : forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
                     m2 (wa a) = mk (wa a)).
    { intros a Ha Hl Hn.
      assert (HlA : a < ATOP).
      { destruct Hl as (k & Ik & Rk). pose proof (GZ_RHEAP_BELOW st0 _ m0 k HR0 Ik). clear - Rk H; lia. }
      destruct (comp_listed_apart st0 (LB ++ LBL) m0 a 1 HR0 ltac:(intros y Hy; replace y with a by lia; exact Hl)
                  ltac:(clear; lia) E 4 (or_introl (conj EQE eq_refl))) as [HE|HE];
      destruct (comp_listed_apart st0 (LB ++ LBL) m0 a 1 HR0 ltac:(intros y Hy; replace y with a by lia; exact Hl)
                  ltac:(clear; lia) (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B)
                  (or_intror (conj eq_refl eq_refl))) as [HP|HP];
      (transitivity (m1 (wa a));
       [ apply MU2; rewrite (LM.wa_unsigned a) by (clear - Ha; lia); cbn [FR.outside]; rewrite USP;
         unfold TS.WRITE_DEPTH, TS.PLAN_TAB, TS.SYS_END in *;
         split; [clear - HlA HATOP LOD; lia| split; [clear - HP; lia| split; [clear - HE; unfold E in HE; lia| exact I]]]
       | apply AG1; [exact Ha| clear - HE; lia| exact Hn] ]). }
    exact (K r e' s' m2 t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 eq_refl RP2 FR2 ST2 MI2
             (FR.wmono_trans DI.psegsS _ _ _ WM1 WM2) C8'' C160'' C28'' C76'' CIN2 LAG2).
  Qed.

   
  Lemma comp_wnext_store :
    forall (ra sp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p : Z) (frame : list cell) (m2 m3 : mem) (d2 : DS),
      cpre CD CT m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (fun a => X a \/ False) lo m0 st0 d2 m2 LBL fc0 B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      0 <= p -> p + 248 <= ATOP ->
      rw_cells DI.psegsS m2 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk DI.psegsS m2 lo (bv_unsigned sp + -96) ->
      FR.munch [(p + 8, p + 16)] m2 m3 -> FR.wmono DI.psegsS m2 m3 -> mem_inv DI.psegsS m3 ->
      cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc0 B /\
      rw_cells DI.psegsS m3 (bv_unsigned sp + -96) frame /\ stk DI.psegsS m3 lo (bv_unsigned sp + -96).
  Proof.
    intros ra sp tp fc0 m0 st0 d0 LB LBL lo B X p frame m2 m3 d2 PRE0 RP XIN XSB P0 PB FR FRS STk MU3 WM3 MI3.
    pose proof PRE0 as ((HR0 & _ & _ & _ & HSPB & (_ & _ & LOD & _ & SAP & TPR) & (_ & EAP1 & EAP2) & _ & HATOP & _) &
                        (HTP & _)).
    apply (cd_lower _ _ _ CD_GE) in LOD.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 8 <= a < p + 16) -> m3 (wa a) = m2 (wa a))
      by exact (munch1_agree _ _ m2 m3 MU3).
    assert (FR3 : rw_cells DI.psegsS m3 (SP + -96) frame).
    { apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ FR WM3). intros a Ha. rewrite FRS in Ha.
      apply AG3; clear - Ha PB HATOP LOD SPR HA0; lia. }
    assert (ST3 : stk DI.psegsS m3 lo (SP + -96)).
    { apply (FR.stk_transport_disjoint DI.psegsS _ m2 m3 lo (SP + -96) STk MU3 WM3). cbn. clear - PB HATOP LOD; lia. }
    assert (RPw : cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B).
    { apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun a => X a \/ False) X lo m0 st0 d2 m2 LBL fc0 B RP). intros a [H|[]]. exact H. }
    pose proof RPw as ((_ & _ & _ & RH2 & _ & _ & SC2 & EC2 & _) & _).
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    assert (APT : TS.SYS_END SYS_B <= p \/ p + 248 <= TS.PLAN_TAB SYS_B).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)))
        as [H|H]; [right| left]; clear - H; lia. }
    assert (APE : errno_addr tp + 4 <= p \/ p + 248 <= errno_addr tp).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (errno_addr (Z_to_bv 64 RATPS)) 4 (or_introl (conj eq_refl eq_refl))) as [H|H]; rewrite <- HTP in H;
        [right| left]; clear - H; lia. }
    assert (STF3 : stk DI.psegsS m3 lo SP).
    { pose proof (FR.stk_of_rw_cells DI.psegsS m3 _ _ FR3) as SK. rewrite FRS in SK.
      replace (SP + -96 + Z.of_nat 96) with SP in SK by lia. exact (FR.stk_merge DI.psegsS m3 lo (SP + -96) SP ST3 SK ltac:(lia)). }
    pose proof (@KIT.gzk_store_cpost rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
    split; [| split; [exact FR3| exact ST3]].
    apply (STORE sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B d2 m3 RPw HTP HATOP ltac:(lia) HSPB BLW WM3 MI3 STF3);
      [| | | reflexivity| reflexivity| reflexivity| reflexivity].
    - intros x Hx1 Hx2 Hx3. apply MU3. cbn [FR.outside].
      split; [| exact I]. intros Hp. apply Hx2.
      split; [apply XSB; clear - Hp; lia| apply XIN, XSB; clear - Hp; lia].
    - apply (SCP.sys_cells_magree DI.psegsS SYS_B _ m2 m3 _ (munch1_magree DI.psegsS _ _ m2 m3 MU3 WM3)); [| exact SC2].
      intros a Ha. unfold TS.PLAN_TAB, TS.SYS_END in *. clear - Ha APT; lia.
    - apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ EC2 WM3). intros a Ha. cbn [cells_size csize] in Ha.
      pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
      apply AG3; clear - Ha APE TPR TPRg; lia.
  Qed.

   
  Lemma comp_hstore :
    forall (ra sp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p : Z) (frame : list cell) (m2 m3 : mem) (d2 : DS),
      cpre CD CT m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      0 <= p -> p + 248 <= ATOP ->
      rw_cells DI.psegsS m2 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk DI.psegsS m2 lo (bv_unsigned sp + -96) ->
      FR.munch [(p + 8, p + 172)] m2 m3 -> FR.wmono DI.psegsS m2 m3 -> mem_inv DI.psegsS m3 ->
      cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc B /\
      rw_cells DI.psegsS m3 (bv_unsigned sp + -96) frame /\ stk DI.psegsS m3 lo (bv_unsigned sp + -96).
  Proof.
    intros ra sp tp fc0 fc m0 st0 d0 LB LBL lo B X p frame m2 m3 d2 PRE0 RPw XIN XSB P0 PB FR FRS STk MU3 WM3 MI3.
    pose proof PRE0 as ((HR0 & _ & _ & _ & HSPB & (_ & _ & LOD & _ & SAP & TPR) & (_ & EAP1 & EAP2) & _ & HATOP & _) &
                        (HTP & _)).
    apply (cd_lower _ _ _ CD_GE) in LOD.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 8 <= a < p + 172) -> m3 (wa a) = m2 (wa a))
      by exact (munch1_agree _ _ m2 m3 MU3).
    assert (FR3 : rw_cells DI.psegsS m3 (SP + -96) frame).
    { apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ FR WM3). intros a Ha. rewrite FRS in Ha.
      apply AG3; clear - Ha PB HATOP LOD SPR HA0; lia. }
    assert (ST3 : stk DI.psegsS m3 lo (SP + -96)).
    { apply (FR.stk_transport_disjoint DI.psegsS _ m2 m3 lo (SP + -96) STk MU3 WM3). cbn. clear - PB HATOP LOD; lia. }
    pose proof RPw as ((_ & _ & _ & RH2 & _ & _ & SC2 & EC2 & _) & _).
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    assert (APT : TS.SYS_END SYS_B <= p \/ p + 248 <= TS.PLAN_TAB SYS_B).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)))
        as [H|H]; [right| left]; clear - H; lia. }
    assert (APE : errno_addr tp + 4 <= p \/ p + 248 <= errno_addr tp).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (errno_addr (Z_to_bv 64 RATPS)) 4 (or_introl (conj eq_refl eq_refl))) as [H|H]; rewrite <- HTP in H;
        [right| left]; clear - H; lia. }
    assert (STF3 : stk DI.psegsS m3 lo SP).
    { pose proof (FR.stk_of_rw_cells DI.psegsS m3 _ _ FR3) as SK. rewrite FRS in SK.
      replace (SP + -96 + Z.of_nat 96) with SP in SK by lia. exact (FR.stk_merge DI.psegsS m3 lo (SP + -96) SP ST3 SK ltac:(lia)). }
    pose proof (@KIT.gzk_store_cpost rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
    split; [| split; [exact FR3| exact ST3]].
    apply (STORE sp tp LB LBL X lo m0 st0 d2 m2 LBL fc B d2 m3 RPw HTP HATOP ltac:(lia) HSPB BLW WM3 MI3 STF3);
      [| | | reflexivity| reflexivity| reflexivity| reflexivity].
    - intros x Hx1 Hx2 Hx3. apply MU3. cbn [FR.outside].
      split; [| exact I]. intros Hp. apply Hx2.
      split; [apply XSB; clear - Hp; lia| apply XIN, XSB; clear - Hp; lia].
    - apply (SCP.sys_cells_magree DI.psegsS SYS_B _ m2 m3 _ (munch1_magree DI.psegsS _ _ m2 m3 MU3 WM3)); [| exact SC2].
      intros a Ha. unfold TS.PLAN_TAB, TS.SYS_END in *. clear - Ha APT; lia.
    - apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ EC2 WM3). intros a Ha. cbn [cells_size csize] in Ha.
      pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
      apply AG3; clear - Ha APE TPR TPRg; lia.
  Qed.

   
  Lemma comp_wafter_more :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p XN NO r : Z) (frame : list cell) (m2 : mem) (d2 : DS)
           (F : bvmap 5 word) (x1 x3 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29
                               x30 x31 : word),
      cpre CD CT m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (fun a => X a \/ False) lo m0 st0 d2 m2 LBL fc0 B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      0 <= p -> p + 248 <= ATOP -> 0 <= r < 2^31 -> 0 <= XN -> XN + r < NO -> NO < 2^64 ->
      rw_cells DI.psegsS m2 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk DI.psegsS m2 lo (bv_unsigned sp + -96) -> mem_inv DI.psegsS m2 ->
      rw_cells DI.psegsS m2 (p + 8) [C8 (wz XN)] -> rw_cells DI.psegsS m2 (p + 160) [C8 (wz NO)] ->
      (forall m3 : mem,
         FR.munch [(p + 8, p + 16)] m2 m3 -> FR.wmono DI.psegsS m2 m3 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc0 B ->
         rw_cells DI.psegsS m3 (bv_unsigned sp + -96) frame -> stk DI.psegsS m3 lo (bv_unsigned sp + -96) ->
         mem_inv DI.psegsS m3 ->
         rw_cells DI.psegsS m3 (p + 8) [C8 (wz (XN + r))] -> rw_cells DI.psegsS m3 (p + 160) [C8 (wz NO)] ->
         evt DI.psegsS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) x3 tp x5 x6 x7 (wz p) x9 (wz r) (wz (XN + r)) x12 x13
                                  x14 x15 x16 x17 x18 x19 x20 (wz 2147483647) (wz 2147483648) x23 x24 (wz NO) x26 x27
                                  x28 x29 x30 x31)
                           F (wz CW.COMP_174) fc0 None m3 (seg_rom DI.psegsS))) ->
      evt DI.psegsS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) x3 tp x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17
                               x18 x19 x20 (wz 2147483647) (wz 2147483648) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (wz CW.COMP_19c) fc0 None m2 (seg_rom DI.psegsS)).
  Proof.
    intros Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p XN NO r frame m2 d2 F
           x1 x3 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB P0 PB RR XR XNR NR FR FRS STk MI C8 C160 K.
    pose proof (@ATOP_hi rc) as HA1.
    apply (CW.comp_waM _ p r NO XN m2 F fc0); [lia| lia| lia| lia| lia| exact C8| exact C160| exact MI|].
    intros m3 MU3 WM3 MI3 C8' C160'.
    destruct (comp_wnext_store ra sp tp fc0 m0 st0 d0 LB LBL lo B X p frame m2 m3 d2 PRE0 RP XIN XSB P0 PB FR FRS STk
                MU3 WM3 MI3) as (RP3 & FR3 & ST3).
    exact (K m3 MU3 WM3 RP3 FR3 ST3 MI3 C8' C160').
  Qed.

  

  Lemma comp_wafter_done :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p XN NO r ao : Z) (frame : list cell) (m2 : mem) (d2 : DS)
           (F : bvmap 5 word) (x1 x3 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29
                               x30 x31 : word),
      cpre CD CT m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (fun a => X a \/ False) lo m0 st0 d2 m2 LBL fc0 B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      0 <= p -> p + 248 <= ATOP -> 0 <= r < 2^31 -> 0 <= XN -> XN + r = NO -> NO < 2^64 -> -2^31 <= ao < 2^31 ->
      rw_cells DI.psegsS m2 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk DI.psegsS m2 lo (bv_unsigned sp + -96) -> mem_inv DI.psegsS m2 ->
      rw_cells DI.psegsS m2 (p + 8) [C8 (wz XN)] -> rw_cells DI.psegsS m2 (p + 160) [C8 (wz NO)] ->
      rw_cells DI.psegsS m2 (p + 168) [C4 (wz ao)] ->
      (forall m3 : mem,
         FR.munch [(p + 8, p + 16)] m2 m3 -> FR.wmono DI.psegsS m2 m3 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc0 B ->
         rw_cells DI.psegsS m3 (bv_unsigned sp + -96) frame -> stk DI.psegsS m3 lo (bv_unsigned sp + -96) ->
         mem_inv DI.psegsS m3 ->
         rw_cells DI.psegsS m3 (p + 8) [C8 (wz NO)] -> rw_cells DI.psegsS m3 (p + 160) [C8 (wz NO)] ->
         rw_cells DI.psegsS m3 (p + 168) [C4 (wz ao)] ->
         evt DI.psegsS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) x3 tp x5 x6 x7 (wz p) x9 (wz r) (wz ao) x12 x13
                                  x14 x15 x16 x17 x18 x19 x20 (wz 2147483647) (wz 2147483648) x23 x24 (wz NO) x26 x27
                                  x28 x29 x30 x31)
                           F (wz CW.COMP_1c0) fc0 None m3 (seg_rom DI.psegsS))) ->
      evt DI.psegsS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) x3 tp x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17
                               x18 x19 x20 (wz 2147483647) (wz 2147483648) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (wz CW.COMP_19c) fc0 None m2 (seg_rom DI.psegsS)).
  Proof.
    intros Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p XN NO r ao frame m2 d2 F
           x1 x3 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB P0 PB RR XR XNE NR AR FR FRS STk MI C8 C160 C168 K.
    pose proof (@ATOP_hi rc) as HA1.
    apply (CW.comp_waD _ p r NO XN ao m2 F fc0); [lia| lia| lia| lia| exact XNE| lia| exact AR| exact C8| exact C160|
                                                  exact C168| exact MI|].
    intros m3 MU3 WM3 MI3 C8' C160' C168'.
    destruct (comp_wnext_store ra sp tp fc0 m0 st0 d0 LB LBL lo B X p frame m2 m3 d2 PRE0 RP XIN XSB P0 PB FR FRS STk
                MU3 WM3 MI3) as (RP3 & FR3 & ST3).
    exact (K m3 MU3 WM3 RP3 FR3 ST3 MI3 C8' C160' C168').
  Qed.

  

  Lemma comp_wloop :
    forall (f : nat) (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p OB fd ao : Z) (frame : list cell) (F : bvmap 5 word)
           (g : GS.gzst) (mk : mem) (dk : DS) (ag : word)
           (x1 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x20 x23 x24 x26 x27 x28 x29 x30 x31 : word),
      cpre CD CT m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      0 <= p -> p + 248 <= ATOP -> -2^31 <= fd < 2^31 -> GS.gz_fd g = fd -> cells_size frame = 96%nat ->
      -2^31 <= ao < 2^31 -> 0 < OB -> 0 <= wnx g < wno g -> OB + wno g <= ATOP ->
      (forall a, OB + wnx g <= a < OB + wno g -> ~ GC.gz_xsys SYS_B sched_fp tp a) ->
      (OB + wno g <= lo \/ bv_unsigned sp <= OB + wnx g) -> (OB + wno g <= p \/ p + 248 <= OB + wnx g) ->
      (Z.to_nat (wno g - wnx g) < f)%nat ->
      length (wsrc g) = Z.to_nat (wno g - wnx g) -> Forall (fun b => 0 <= b < 256) (wsrc g) ->
      cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc0 B ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 -> dk = ZK.zexit (ghost_of dk) d0 ->
      rw_cells DI.psegsS mk (bv_unsigned sp + -96) frame -> stk DI.psegsS mk lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS mk (p + 8) [C8 (wz (OB + wnx g))] -> rw_cells DI.psegsS mk (p + 160) [C8 (wz (OB + wno g))] ->
      rw_cells DI.psegsS mk (p + 28) [C4 (wz fd)] -> rw_cells DI.psegsS mk (p + 76) [C4 ag] ->
      rw_cells DI.psegsS mk (p + 168) [C4 (wz ao)] ->
      bytes_at DI.psegsS mk (OB + wnx g) (map (Z_to_bv 8) (wsrc g)) ->
      (forall (gh' : ZH.zgS) (m3 : mem) (d3 : DS) (y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         WM.wr_out (ZH.hooksS ZHooksD.G0) f g (ghost_of dk) =
           Prog.MRet ((true, GS.gz_set_next (wno g) (GS.gz_set_again 0 g)), gh') ->
         gh' = ghost_of d3 -> d3 = ZK.zexit (ghost_of d3) d0 -> cpost sp tp LB LBL X lo m0 st0 d3 m3 LBL fc0 B ->
         DState.d_sched32 d3 = DState.d_sched32 d0 -> DState.d_cfg d3 = DState.d_cfg d0 ->
         DState.d_alloc_n d3 = DState.d_alloc_n d0 ->
         rw_cells DI.psegsS m3 (bv_unsigned sp + -96) frame -> stk DI.psegsS m3 lo (bv_unsigned sp + -96) ->
         mem_inv DI.psegsS m3 -> FR.wmono DI.psegsS mk m3 ->
         rw_cells DI.psegsS m3 (p + 8) [C8 (wz (OB + wno g))] -> rw_cells DI.psegsS m3 (p + 160) [C8 (wz (OB + wno g))] ->
         rw_cells DI.psegsS m3 (p + 168) [C4 (wz ao)] -> rw_cells DI.psegsS m3 (p + 76) [C4 (wz 0)] ->
         (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
            ~ (p + 8 <= a < p + 16) -> m3 (wa a) = mk (wa a)) ->
         evt DI.psegsS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) x9 y10 (wz ao) y12 y13 y14 y15 y16
                                  y17 x18 (wz (bv_unsigned tp + -164)) x20 (wz 2147483647) (wz 2147483648) x23 x24
                                  (wz (OB + wno g)) x26 x27 y28 y29 y30 y31)
                           F (wz CW.COMP_1c0) fc0 None m3 (seg_rom DI.psegsS))) ->
      (forall (k : Z) (gh' : ZH.zgS) (m2 : mem) (d2 : DS)
              (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         0 <= k < wno g - wnx g ->
         WM.wr_out (ZH.hooksS ZHooksD.G0) f g (ghost_of dk) =
           Prog.MRet ((false, GS.gz_set_next (wnx g + k) (GS.gz_set_again 0 g)), gh') ->
         gh' = ghost_of d2 -> d2 = ZK.zexit (ghost_of d2) d0 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B ->
         DState.d_sched32 d2 = DState.d_sched32 d0 -> DState.d_cfg d2 = DState.d_cfg d0 ->
         DState.d_alloc_n d2 = DState.d_alloc_n d0 ->
         rw_cells DI.psegsS m2 (bv_unsigned sp + -96) frame -> stk DI.psegsS m2 lo (bv_unsigned sp + -96) ->
         mem_inv DI.psegsS m2 -> FR.wmono DI.psegsS mk m2 ->
         rw_cells DI.psegsS m2 (p + 8) [C8 (wz (OB + wnx g + k))] ->
         rw_cells DI.psegsS m2 (p + 160) [C8 (wz (OB + wno g))] ->
         rw_cells DI.psegsS m2 (p + 168) [C4 (wz ao)] -> rw_cells DI.psegsS m2 (p + 76) [C4 (wz 0)] ->
         (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
            ~ (p + 8 <= a < p + 16) -> m2 (wa a) = mk (wa a)) ->
         evt DI.psegsS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) x9 (wz (-1)) y11 y12 y13 y14 y15
                                  y16 y17 x18 (wz (bv_unsigned tp + -164)) x20 (wz 2147483647) (wz 2147483648) x23 x24
                                  (wz (OB + wno g)) x26 x27 y28 y29 y30 y31)
                           F (wz CW.COMP_238) fc0 None m2 (seg_rom DI.psegsS))) ->
      evt DI.psegsS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) x9 x10 (wz (OB + wnx g)) x12 x13 x14
                               x15 x16 x17 x18 (wz (bv_unsigned tp + -164)) x20 (wz 2147483647) (wz 2147483648) x23 x24
                               (wz (OB + wno g)) x26 x27 x28 x29 x30 x31)
                        F (wz CW.COMP_174) fc0 None mk (seg_rom DI.psegsS)).
  Proof.
    induction f as [|f IH];
      intros Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p OB fd ao frame F g mk dk ag
             x1 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x20 x23 x24 x26 x27 x28 x29 x30 x31
             PRE0 XIN XSB P0 PB FD GFD FRS AOR OB0 NXR NOA SRCX POS NIAP FUEL LBS BYT RP DS DC DA DKE FR STk C8 C160 C28
             C76 C168 CIN KOK KERR;
      [exfalso; lia|].
    pose proof (@ATOP_hi rc) as HAH. pose proof (@ATOP_lo rc) as HAL.
    eapply (comp_wstep_call Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p (OB + wnx g) (OB + wno g) fd ag (wsrc g) frame
              mk dk F x1 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x20 (wz 2147483647) (wz 2147483648) x23 x24 x26 x27
              x28 x29 x30 x31
              PRE0 RP XIN XSB DS DC DA P0 PB ltac:(lia) ltac:(lia) NOA FD SRCX POS NIAP
              ltac:(rewrite LBS; f_equal; lia) BYT FR FRS STk C8 C160 C28 C76 CIN).
    intros r e' s' m2 t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 SW RP2 FR2 ST2 MI2 WMK2 C8' C160' C28' C76' CIN2 LAG2.
    replace (OB + wno g - (OB + wnx g)) with (wno g - wnx g) in SW by lia.
    set (d2 := ZK.zexit (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []) dk) in *.
    assert (DKE2 : d2 = ZK.zexit (ghost_of d2) d0).
    { change (ghost_of d2) with (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []).
      unfold d2. rewrite <- (zexit_zexit (ghost_of dk) _ d0). f_equal. exact DKE. }
     
    assert (MSTEP : WM.wr_out (ZH.hooksS ZHooksD.G0) (S f) g (ghost_of dk) =
                    if r <? 0 then Prog.MRet ((false, GS.gz_set_again 0 g), ghost_of d2)
                    else WM.wr_out (ZH.hooksS ZHooksD.G0) f (GS.gz_set_next (wnx g + r) (GS.gz_set_again 0 g))
                           (ghost_of d2)).
    { rewrite (wr_out_step f g (ghost_of dk)) by lia. cbv zeta.
      change (ZH.gs_sys (ghost_of dk)) with (DslZlibS.zt_sys (DState.d_t dk)). rewrite GFD, SW. reflexivity. }
     
    assert (ZLW : Prelim.zlength (WM.zfirst (Z.min (wno g - wnx g) WM.WMAX) (wsrc g))
                  = Z.min (wno g - wnx g) 1073741824).
    { unfold Prelim.zlength, WM.zfirst, WM.WMAX. rewrite length_firstn, LBS. lia. }
    pose proof (GzRunFacts.sys_write_res (DslZlibS.zt_sys (DState.d_t dk)) 0 fd
                  (WM.zfirst (Z.min (wno g - wnx g) WM.WMAX) (wsrc g))
                  (Prelim.zlength (WM.zfirst (Z.min (wno g - wnx g) WM.WMAX) (wsrc g)))
                  false ltac:(rewrite ZLW; lia)) as RES.
    rewrite SW in RES. cbn [fst] in RES. rewrite ZLW in RES.
    pose proof (sys_write_pos (DslZlibS.zt_sys (DState.d_t dk)) 0 fd (WM.zfirst (Z.min (wno g - wnx g) WM.WMAX) (wsrc g))
                  (Prelim.zlength (WM.zfirst (Z.min (wno g - wnx g) WM.WMAX) (wsrc g))) ltac:(rewrite ZLW; lia))
      as WPOS.
    rewrite SW in WPOS. cbn [fst] in WPOS.
    assert (C168m : rw_cells DI.psegsS m2 (p + 168) [C4 (wz ao)]).
    { apply (GSP.rw_cells_agree DI.psegsS mk m2 _ _ C168 WMK2). intros a Ha. cbn [cells_size csize] in Ha.
      apply LAG2; [lia| apply XIN, XSB; lia| lia]. }
    destruct (Z_lt_dec r 0) as [RN|RNN].
    -  
      assert (RM1 : r = -1) by (clear - RES RN; lia). subst r.
      apply CW.comp_waE. intros y11.
      rewrite <- (Z.add_0_r (OB + wnx g)) in C8'.
      apply (KERR 0 (ghost_of d2) m2 d2);
        [lia| | reflexivity| exact DKE2| | exact DS| exact DC| exact DA| exact FR2| exact ST2| exact MI2| exact WMK2|
         exact C8'| exact C160'| exact C168m| exact C76'| ].
      + rewrite MSTEP, Z.add_0_r. reflexivity.
      + apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
                 sp tp LB LBL (fun a => X a \/ False) X lo m0 st0 d2 m2 LBL fc0 B RP2). intros a [H|[]]. exact H.
      + intros a Ha Hl H76 H8. exact (LAG2 a Ha Hl H76).
    - assert (R1 : 1 <= r <= Z.min (wno g - wnx g) 1073741824) by (clear - RES RNN WPOS; lia).
      set (g1 := GS.gz_set_next (wnx g + r) (GS.gz_set_again 0 g)).
      assert (MSTEP2 : WM.wr_out (ZH.hooksS ZHooksD.G0) (S f) g (ghost_of dk)
                       = WM.wr_out (ZH.hooksS ZHooksD.G0) f g1 (ghost_of d2)).
      { rewrite MSTEP. replace (r <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
      assert (WNX1 : wnx g1 = wnx g + r) by reflexivity.
      assert (WNO1 : wno g1 = wno g) by reflexivity.
      destruct (Z.eq_dec (wnx g + r) (wno g)) as [RA|RA].
      +  
        eapply (comp_wafter_done Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p (OB + wnx g) (OB + wno g) r ao frame m2 d2
                  F);
          [exact PRE0| exact RP2| exact XIN| exact XSB| exact P0| exact PB| lia| lia| lia| lia| exact AOR| exact FR2|
           exact FRS| exact ST2| exact MI2| exact C8'| exact C160'| exact C168m|].
        intros m3 MU3 WM3 RP3 FR3 ST3 MI3 C8'' C160'' C168''.
        apply (KOK (ghost_of d2) m3 d2);
          [ | reflexivity| exact DKE2| exact RP3| exact DS| exact DC| exact DA| exact FR3| exact ST3| exact MI3|
            exact (FR.wmono_trans DI.psegsS _ _ _ WMK2 WM3)| exact C8''| exact C160''| exact C168''| | ].
        * rewrite MSTEP2.
          destruct f as [|f']; [exfalso; lia|].
          rewrite (wr_out_done f' g1 (ghost_of d2)) by (rewrite WNX1, WNO1; lia).
          unfold g1. rewrite RA. reflexivity.
        * apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ C76' WM3). intros a Ha. cbn [cells_size csize] in Ha.
          apply (munch1_agree _ _ m2 m3 MU3); lia.
        * intros a Ha Hl H76 H8. rewrite (munch1_agree _ _ m2 m3 MU3 a Ha H8). exact (LAG2 a Ha Hl H76).
      +  
        assert (R2 : wnx g + r < wno g) by lia.
        eapply (comp_wafter_more Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p (OB + wnx g) (OB + wno g) r frame m2 d2 F);
          [exact PRE0| exact RP2| exact XIN| exact XSB| exact P0| exact PB| lia| lia| lia| lia| exact FR2| exact FRS|
           exact ST2| exact MI2| exact C8'| exact C160'|].
        intros m3 MU3 WM3 RP3 FR3 ST3 MI3 C8'' C160''.
        assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 8 <= a < p + 16) -> m3 (wa a) = m2 (wa a))
          by exact (munch1_agree _ _ m2 m3 MU3).
        assert (C28m : rw_cells DI.psegsS m3 (p + 28) [C4 (wz fd)]).
        { apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ C28' WM3). intros a Ha. cbn [cells_size csize] in Ha.
          apply AG3; lia. }
        assert (C76m : rw_cells DI.psegsS m3 (p + 76) [C4 (wz 0)]).
        { apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ C76' WM3). intros a Ha. cbn [cells_size csize] in Ha.
          apply AG3; lia. }
        assert (C168m3 : rw_cells DI.psegsS m3 (p + 168) [C4 (wz ao)]).
        { apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ C168m WM3). intros a Ha. cbn [cells_size csize] in Ha.
          apply AG3; lia. }
        assert (CINm : bytes_at DI.psegsS m3 (OB + wnx g) (map (Z_to_bv 8) (wsrc g))).
        { apply (bytes_at_agree DI.psegsS m2 m3 _ _ CIN2). intros a Ha.
          rewrite length_map, LBS, Z2Nat.id in Ha by lia.
          apply AG3; lia. }
        pose proof (bytes_at_skip DI.psegsS m3 _ _ (Z.to_nat r) ltac:(rewrite length_map, LBS; lia) CINm) as CIN3.
        rewrite skipn_map, <- (wsrc_adv g r ltac:(lia) ltac:(lia)), Z2Nat.id in CIN3 by lia.
        replace (OB + wnx g + r) with (OB + wnx g1) in CIN3, C8'' |- * by (rewrite WNX1; lia).
        change (wz (OB + wno g)) with (wz (OB + wno g1)).
        apply (IH Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p OB fd ao frame F g1 m3 d2 (wz 0));
          [exact PRE0| exact XIN| exact XSB| exact P0| exact PB| exact FD| exact GFD| exact FRS| exact AOR| exact OB0|
           rewrite WNX1, WNO1; lia| rewrite WNO1; exact NOA| | rewrite WNX1, WNO1; lia| rewrite WNX1, WNO1; lia|
           rewrite WNX1, WNO1; lia| | | exact RP3| exact DS| exact DC| exact DA| exact DKE2| exact FR3| exact ST3|
           exact C8''| exact C160''| exact C28m| exact C76m| exact C168m3| exact CIN3| | ].
        * intros a Ha. rewrite WNX1, WNO1 in Ha. apply SRCX. lia.
        * rewrite WNX1, WNO1. unfold g1. rewrite (wsrc_adv g r ltac:(lia) ltac:(lia)), length_skipn, LBS. lia.
        * unfold g1. rewrite (wsrc_adv g r ltac:(lia) ltac:(lia)). apply forall_skipn_keep. exact BYT.
        * intros gh' m4 d3 y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 EQ GH DKE3 RP4 DS3 DC3 DA3 FR4 ST4
                 MI4 WMK4 C8f C160f C168f C76f AG4.
          apply (KOK gh' m4 d3 y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31);
            [ | exact GH| exact DKE3| exact RP4| exact DS3| exact DC3| exact DA3| exact FR4| exact ST4| exact MI4|
              exact (FR.wmono_trans DI.psegsS _ _ _ (FR.wmono_trans DI.psegsS _ _ _ WMK2 WM3) WMK4)|
              exact C8f| exact C160f| exact C168f| exact C76f| ].
          -- rewrite MSTEP2, EQ. reflexivity.
          -- intros a Ha Hl H76 H8. rewrite (AG4 a Ha Hl H76 H8), (AG3 a Ha H8). exact (LAG2 a Ha Hl H76).
        * intros k' gh' m4 d4 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 K' EQ GH DKE4 RP4 DS4 DC4 DA4 FR4
                 ST4 MI4 WMK4 C8f C160f C168f C76f AG4.
          rewrite WNX1, WNO1 in K'. rewrite WNX1 in C8f, EQ.
          replace (OB + (wnx g + r) + k') with (OB + wnx g + (r + k')) in C8f by lia.
          apply (KERR (r + k') gh' m4 d4 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31);
            [lia| | exact GH| exact DKE4| exact RP4| exact DS4| exact DC4| exact DA4| exact FR4| exact ST4| exact MI4|
             exact (FR.wmono_trans DI.psegsS _ _ _ (FR.wmono_trans DI.psegsS _ _ _ WMK2 WM3) WMK4)|
             exact C8f| exact C160f| exact C168f| exact C76f| ].
          -- rewrite MSTEP2, EQ. replace (wnx g + r + k') with (wnx g + (r + k')) by lia. reflexivity.
          -- intros a Ha Hl H76 H8. rewrite (AG4 a Ha Hl H76 H8), (AG3 a Ha H8). exact (LAG2 a Ha Hl H76).
  Qed.

  

  Lemma comp_werr_pre :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p r : Z) (frame : list cell) (m2 : mem) (d2 : DS)
           (F : bvmap 5 word)
           (y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31 : word),
      cpre CD CT m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      DState.d_sched32 d2 = DState.d_sched32 d0 -> DState.d_cfg d2 = DState.d_cfg d0 ->
      DState.d_alloc_n d2 = DState.d_alloc_n d0 ->
      0 <= p -> p + 248 <= ATOP ->
      rw_cells DI.psegsS m2 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk DI.psegsS m2 lo (bv_unsigned sp + -96) -> mem_inv DI.psegsS m2 ->
      rw_cells DI.psegsS m2 (p + 76) [C4 (wz 0)] ->
      -2^31 <= DslZlibS.zt_errno (DState.d_t d2) < 2^31 ->
      (forall (m3 : mem) (b0 : word),
         FR.munch [(p + 76, p + 80)] m2 m3 -> FR.wmono DI.psegsS m2 m3 -> mem_inv DI.psegsS m3 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc0 B ->
         rw_cells DI.psegsS m3 (bv_unsigned sp + -96) frame -> stk DI.psegsS m3 lo (bv_unsigned sp + -96) ->
         rw_cells DI.psegsS m3 (p + 76) [C4 (if DslZlibS.zt_errno (DState.d_t d2) =? 11 then wz 1 else wz 0)] ->
         AP.d_errmsgstr <= bv_unsigned b0 ->
         bv_unsigned b0 + Z.of_nat (length (StrError.strerror_m (DslZlibS.zt_errno (DState.d_t d2)))) + 1
           <= AP.d_errmsgstr + AP.dz_errmsgstr ->
         bytes_at DI.psegsS m3 (bv_unsigned b0)
           (map (Z_to_bv 8) (StrError.strerror_m (DslZlibS.zt_errno (DState.d_t d2)) ++ [0])) ->
         evt DI.psegsS Q (MS (mkR (wz CW.COMP_278) (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p)
                                  (wz (bv_unsigned tp + -164)) (wz p) (wz (-1)) b0 y13 y14 y15 y16 y17 (wz (-1))
                                  x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                           F (wz CW.COMP_288) fc0 None m3 (seg_rom DI.psegsS))) ->
      evt DI.psegsS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (bv_unsigned tp + -164)) (wz r)
                               y11 (wz r) y13 y14 y15 y16 y17 (wz 2147483647) x19 x20 x21 x22 x23 x24 x25 x26 x27 y28
                               y29 y30 y31)
                        F (wz CW.COMP_21c) fc0 None m2 (seg_rom DI.psegsS)).
  Proof.
    intros Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p r frame m2 d2 F
           y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31
           PRE0 RP XIN XSB DS DC DA P0 PB FR FRS STk MI C76 ER K.
    pose proof PRE0 as ((HR0 & _ & _ & _ & HSPB & (_ & _ & LOD & _ & _ & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof RP as ((MIk & STkk & RAk & RHk & LRk & RPk & SCk & ECk & SRk & LSk) & XPk & NDk & IDSk).
    apply (cd_lower _ _ _ CD_GE) in LOD.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    assert (SEPH : bv_unsigned tp + -164 + 4 <= p \/ p + 248 <= bv_unsigned tp + -164).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (errno_addr (Z_to_bv 64 RATPS)) 4 (or_introl (conj eq_refl eq_refl))) as [H|H];
        rewrite <- HTP in H; [right| left]; exact H. }
     
    apply (comp_weD _ p (bv_unsigned tp + -164) (DslZlibS.zt_errno (DState.d_t d2)) (wz 0) m2 F fc0);
      [clear - P0; lia| clear - PB HA1; lia| clear - TPR; lia| clear - TPRg; lia| exact SEPH| exact ER| exact ECk|
       exact C76| exact MIk|].
    intros m3 MU3 WM3 MI3 CE3 C763.
    assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 76 <= a < p + 80) -> m3 (wa a) = m2 (wa a))
      by exact (munch1_agree _ _ m2 m3 MU3).
    assert (FR3 : rw_cells DI.psegsS m3 (bv_unsigned sp + -96) frame).
    { apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ FR WM3). intros a Ha. rewrite FRS in Ha.
      apply AG3; clear - Ha PB HATOP LOD SPR HA0; lia. }
    assert (ST3 : stk DI.psegsS m3 lo (bv_unsigned sp + -96)).
    { apply (FR.stk_transport_disjoint DI.psegsS _ m2 m3 lo (bv_unsigned sp + -96) STk MU3 WM3). cbn.
      clear - PB HATOP LOD; lia. }
    assert (STF3 : stk DI.psegsS m3 lo (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells DI.psegsS m3 _ _ FR3) as SK. rewrite FRS in SK.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK by lia.
      exact (FR.stk_merge DI.psegsS m3 lo (bv_unsigned sp + -96) (bv_unsigned sp) ST3 SK ltac:(clear - LOD; lia)). }
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    assert (APT : TS.SYS_END SYS_B <= p \/ p + 248 <= TS.PLAN_TAB SYS_B).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)))
        as [H|H]; [right| left]; clear - H; lia. }
    pose proof (@KIT.gzk_store_cpost rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
    assert (RP3 : cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc0 B).
    { apply (STORE sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B d2 m3 RP HTP HATOP ltac:(clear - LOD; lia) HSPB BLW WM3 MI3
               STF3); [| | | reflexivity| reflexivity| reflexivity| reflexivity].
      - intros x Hx1 Hx2 Hx3. apply MU3. cbn [FR.outside]. split; [| exact I].
        intros Hp; apply Hx2. split; [apply XSB; clear - Hp; lia| apply XIN, XSB; clear - Hp; lia].
      - apply (SCP.sys_cells_magree DI.psegsS SYS_B _ m2 m3 _ (munch1_magree DI.psegsS _ _ m2 m3 MU3 WM3)); [| exact SCk].
        intros a Ha. unfold TS.PLAN_TAB, TS.SYS_END in *. clear - Ha APT; lia.
      - exact CE3. }
     
    pose proof (@KIT.gzk_pre_k rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                  GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT
                  GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 CD CT 0 0 96
                  m0 st0 d0 LB LBL ra (wz CW.COMP_278) sp tp fc0 lo B X st0 d2 m3 LBL fc0) as CP1.
    specialize (CP1 ltac:(clear; lia) eq_refl ltac:(clear; lia) ltac:(clear - CD_GE; lia)
                  ltac:(clear - CT_GE; lia) PRE0 RP3 XIN DS DC DA
                  ltac:(replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia; exact ST3)
                  ltac:(unfold CW.COMP_278; rewrite unsigned_lit by lia; reflexivity)).
    pose proof CP1 as (_ & (_ & _ & _ & _ & _ & _ & (LT & L & c & RL & RC & _) & _)).
    eapply (comp_scall274 H_STRERR _ m3 F fc0 (DslZlibS.zt_errno (DState.d_t d2)) L c);
      [reflexivity| exact ER| exact LT| exact RL| exact RC| exact MI3|].
    intros b0 b1 b2 B1 B2 BA.
     
    apply (CW.comp_se _ p m3 F fc0).
    exact (K m3 b0 MU3 WM3 MI3 RP3 FR3 ST3 C763 B1 B2 BA).
  Qed.

  

  Lemma comp_werr_preL :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p fl rt : Z) (c104 c108 : word) (frame : list cell)
           (m2 : mem) (d2 : DS) (F : bvmap 5 word)
           (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 x20 x21 x22 x23 y25 x26 x27 y28 y29 y30 y31 : word),
      cpre CD CT m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      DState.d_sched32 d2 = DState.d_sched32 d0 -> DState.d_cfg d2 = DState.d_cfg d0 ->
      DState.d_alloc_n d2 = DState.d_alloc_n d0 ->
      0 <= p -> p + 248 <= ATOP ->
      rw_cells DI.psegsS m2 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk DI.psegsS m2 lo (bv_unsigned sp + -96) -> mem_inv DI.psegsS m2 ->
      rw_cells DI.psegsS m2 (p + 76) [C4 (wz 0)] ->
      rw_cells DI.psegsS m2 (p + 104) [C4 c104] -> rw_cells DI.psegsS m2 (p + 108) [C4 c108] ->
      0 <= fl <= 5 -> -2^31 <= rt < 2^31 ->
      -2^31 <= DslZlibS.zt_errno (DState.d_t d2) < 2^31 ->
      (forall (m3 m4 : mem) (b0 : word),
         FR.munch [(p + 76, p + 80)] m2 m3 -> FR.wmono DI.psegsS m2 m3 ->
         rw_cells DI.psegsS m3 (p + 76) [C4 (if DslZlibS.zt_errno (DState.d_t d2) =? 11 then wz 1 else wz 0)] ->
         (DslZlibS.zt_errno (DState.d_t d2) <> 11 -> m3 = m2) ->
         (fl <> 4 -> m4 = m3) ->
         (fl = 4 -> rt = 1 -> FR.munch [(p + 104, p + 108)] m3 m4 /\ rw_cells DI.psegsS m4 (p + 104) [C4 (wz 1)]) ->
         (fl = 4 -> rt <> 1 -> FR.munch [(p + 108, p + 112)] m3 m4 /\ rw_cells DI.psegsS m4 (p + 108) [C4 (wz 1)]) ->
         FR.wmono DI.psegsS m3 m4 -> mem_inv DI.psegsS m4 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m4 LBL fc B ->
         rw_cells DI.psegsS m4 (bv_unsigned sp + -96) frame -> stk DI.psegsS m4 lo (bv_unsigned sp + -96) ->
         AP.d_errmsgstr <= bv_unsigned b0 ->
         bv_unsigned b0 + Z.of_nat (length (StrError.strerror_m (DslZlibS.zt_errno (DState.d_t d2)))) + 1
           <= AP.d_errmsgstr + AP.dz_errmsgstr ->
         bytes_at DI.psegsS m4 (bv_unsigned b0)
           (map (Z_to_bv 8) (StrError.strerror_m (DslZlibS.zt_errno (DState.d_t d2)) ++ [0])) ->
         evt DI.psegsS Q (MS (mkR (wz CW.COMP_278) (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz fl) (wz p)
                                  (wz (-1)) b0 y13 y14 y15 y16 y17 (wz (-1)) (wz (bv_unsigned tp + -164)) x20 x21 x22 x23
                                  (wz rt) y25 x26 x27 y28 y29 y30 y31)
                           F (wz CW.COMP_288) fc None m4 (seg_rom DI.psegsS))) ->
      evt DI.psegsS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz fl) (wz (-1)) y11 y12 y13 y14
                               y15 y16 y17 y18 (wz (bv_unsigned tp + -164)) x20 x21 x22 x23 (wz rt) y25 x26 x27 y28 y29
                               y30 y31)
                        F (wz CW.COMP_238) fc None m2 (seg_rom DI.psegsS)).
  Proof.
    intros Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl rt c104 c108 frame m2 d2 F
           y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 x20 x21 x22 x23 y25 x26 x27 y28 y29 y30 y31
           PRE0 RP XIN XSB DS DC DA P0 PB FR FRS STk MI C76 C104 C108 FLR RTR ER K.
    pose proof PRE0 as ((HR0 & _ & _ & _ & HSPB & (_ & _ & LOD & _ & _ & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof RP as ((MIk & STkk & RAk & RHk & LRk & RPk & SCk & ECk & SRk & LSk) & XPk & NDk & IDSk).
    apply (cd_lower _ _ _ CD_GE) in LOD.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    assert (SEPH : bv_unsigned tp + -164 + 4 <= p \/ p + 248 <= bv_unsigned tp + -164).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (errno_addr (Z_to_bv 64 RATPS)) 4 (or_introl (conj eq_refl eq_refl))) as [H|H];
        rewrite <- HTP in H; [right| left]; exact H. }
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    assert (APT : TS.SYS_END SYS_B <= p \/ p + 248 <= TS.PLAN_TAB SYS_B).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)))
        as [H|H]; [right| left]; clear - H; lia. }
    pose proof (@KIT.gzk_store_cpost rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
     
    assert (KEEPST : forall (ma mb : mem) (lo1 hi1 : Z), 0 <= lo1 -> hi1 <= 248 ->
              cpost sp tp LB LBL X lo m0 st0 d2 ma LBL fc B -> rw_cells DI.psegsS ma (bv_unsigned sp + -96) frame ->
              stk DI.psegsS ma lo (bv_unsigned sp + -96) ->
              FR.munch [(p + lo1, p + hi1)] ma mb -> FR.wmono DI.psegsS ma mb -> mem_inv DI.psegsS mb ->
              rw_cells DI.psegsS mb (bv_unsigned tp + -164) [C4 (wz (DslZlibS.zt_errno (DState.d_t d2)))] ->
              cpost sp tp LB LBL X lo m0 st0 d2 mb LBL fc B /\ rw_cells DI.psegsS mb (bv_unsigned sp + -96) frame
              /\ stk DI.psegsS mb lo (bv_unsigned sp + -96)).
    { intros ma mb lo1 hi1 L1 H1 RPa FRa STa MUb WMb MIb CEb.
      pose proof RPa as ((_ & _ & _ & _ & _ & _ & SCa & _ & _ & _) & _ & _ & _).
      assert (AGb : forall a, 0 <= a < 2^64 -> ~ (p + lo1 <= a < p + hi1) -> mb (wa a) = ma (wa a))
        by exact (munch1_agree _ _ ma mb MUb).
      assert (FRb : rw_cells DI.psegsS mb (bv_unsigned sp + -96) frame).
      { apply (GSP.rw_cells_agree DI.psegsS ma mb _ _ FRa WMb). intros a Ha. rewrite FRS in Ha.
        apply AGb; clear - Ha PB HATOP LOD SPR HA0 L1 H1; lia. }
      assert (STb : stk DI.psegsS mb lo (bv_unsigned sp + -96)).
      { apply (FR.stk_transport_disjoint DI.psegsS _ ma mb lo (bv_unsigned sp + -96) STa MUb WMb). cbn.
        clear - PB HATOP LOD L1 H1; lia. }
      assert (STFb : stk DI.psegsS mb lo (bv_unsigned sp)).
      { pose proof (FR.stk_of_rw_cells DI.psegsS mb _ _ FRb) as SK. rewrite FRS in SK.
        replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK by (clear; lia).
        exact (FR.stk_merge DI.psegsS mb lo (bv_unsigned sp + -96) (bv_unsigned sp) STb SK ltac:(clear - LOD; lia)). }
      split; [| split; [exact FRb| exact STb]].
      apply (STORE sp tp LB LBL X lo m0 st0 d2 ma LBL fc B d2 mb RPa HTP HATOP ltac:(clear - LOD; lia) HSPB BLW WMb MIb
               STFb); [| | | reflexivity| reflexivity| reflexivity| reflexivity].
      - intros x Hx1 Hx2 Hx3. apply MUb. cbn [FR.outside]. split; [| exact I].
        intros Hp; apply Hx2. split; [apply XSB; clear - Hp L1 H1; lia| apply XIN, XSB; clear - Hp L1 H1; lia].
      - apply (SCP.sys_cells_magree DI.psegsS SYS_B _ ma mb _ (munch1_magree DI.psegsS _ _ ma mb MUb WMb)); [| exact SCa].
        intros a Ha. unfold TS.PLAN_TAB, TS.SYS_END in *. clear - Ha APT L1 H1; lia.
      - exact CEb. }
    set (e := DslZlibS.zt_errno (DState.d_t d2)) in *.
     
    apply (comp_weL _ p (bv_unsigned tp + -164) e (wz 0) m2 F fc);
      [clear - P0; lia| clear - PB HA1; lia| clear - TPR; lia| clear - TPRg; lia| exact SEPH| exact ER| exact ECk|
       exact C76| exact MIk|].
    intros m3 MU3 WM3 MI3 CE3 C763 M32.
    destruct (KEEPST m2 m3 76 80 ltac:(clear; lia) ltac:(clear; lia) RP FR STk MU3 WM3 MI3 CE3) as (RP3 & FR3 & ST3).
    assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 76 <= a < p + 80) -> m3 (wa a) = m2 (wa a))
      by exact (munch1_agree _ _ m2 m3 MU3).
    assert (C1043 : rw_cells DI.psegsS m3 (p + 104) [C4 c104]).
    { apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ C104 WM3). intros a Ha. cbn [cells_size csize] in Ha.
      apply AG3; clear - Ha P0 PB HA1; lia. }
    assert (C1083 : rw_cells DI.psegsS m3 (p + 108) [C4 c108]).
    { apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ C108 WM3). intros a Ha. cbn [cells_size csize] in Ha.
      apply AG3; clear - Ha P0 PB HA1; lia. }
     
    assert (TAIL : forall (m4 : mem) (x11' : word),
              (fl <> 4 -> m4 = m3) ->
              (fl = 4 -> rt = 1 -> FR.munch [(p + 104, p + 108)] m3 m4 /\ rw_cells DI.psegsS m4 (p + 104) [C4 (wz 1)]) ->
              (fl = 4 -> rt <> 1 -> FR.munch [(p + 108, p + 112)] m3 m4 /\ rw_cells DI.psegsS m4 (p + 108) [C4 (wz 1)]) ->
              FR.wmono DI.psegsS m3 m4 -> mem_inv DI.psegsS m4 ->
              cpost sp tp LB LBL X lo m0 st0 d2 m4 LBL fc B ->
              rw_cells DI.psegsS m4 (bv_unsigned sp + -96) frame -> stk DI.psegsS m4 lo (bv_unsigned sp + -96) ->
              evt DI.psegsS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz fl) (wz e) x11' y12 y13 y14
                                       y15 y16 y17 y18 (wz (bv_unsigned tp + -164)) x20 x21 x22 x23 (wz rt) y25 x26 x27
                                       y28 y29 y30 y31)
                                F (wz CW.COMP_274) fc None m4 (seg_rom DI.psegsS))).
    { intros m4 x11' M43 MR MF WM4 MI4 RP4 FR4 ST4.
      pose proof (@KIT.gzk_pre_k rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                    rclientS GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0
                    GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 CD CT 0 0 96
                    m0 st0 d0 LB LBL ra (wz CW.COMP_278) sp tp fc0 lo B X st0 d2 m4 LBL fc) as CP1.
      specialize (CP1 ltac:(clear; lia) eq_refl ltac:(clear; lia) ltac:(clear - CD_GE; lia)
                    ltac:(clear - CT_GE; lia) PRE0 RP4 XIN DS DC DA
                    ltac:(replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia; exact ST4)
                    ltac:(unfold CW.COMP_278; rewrite unsigned_lit by lia; reflexivity)).
      pose proof CP1 as (_ & (_ & _ & _ & _ & _ & _ & (LT & L & c & RL & RC & _) & _)).
      eapply (comp_scall274 H_STRERR _ m4 F fc e L c);
        [reflexivity| exact ER| exact LT| exact RL| exact RC| exact MI4|].
      intros b0 b1 b2 B1 B2 BA.
      apply (CW.comp_se _ p m4 F fc).
      exact (K m3 m4 b0 MU3 WM3 C763 M32 M43 MR MF WM4 MI4 RP4 FR4 ST4 B1 B2 BA). }
    destruct (Z.eq_dec fl 4) as [F4|F4].
    - destruct (Z.eq_dec rt 1) as [R1|R1].
      +  
        rewrite F4, R1. rewrite F4, R1 in TAIL.
        apply (CW.comp_wfR _ p (bv_unsigned tp + -164) e c104 m3 F fc);
          [clear - P0; lia| clear - PB HA1; lia| clear - TPR; lia| clear - TPRg; lia| exact SEPH| exact ER| exact CE3|
           exact C1043| exact MI3|].
        intros m4 MU4 WM4 MI4 CE4 C1044.
        destruct (KEEPST m3 m4 104 108 ltac:(clear; lia) ltac:(clear; lia) RP3 FR3 ST3 MU4 WM4 MI4 CE4)
          as (RP4 & FR4 & ST4).
        apply (TAIL m4 (wz 1)); [intros H; exfalso; apply H; reflexivity| intros _ _; exact (conj MU4 C1044)|
                                 intros _ H; exfalso; apply H; reflexivity| exact WM4| exact MI4| exact RP4| exact FR4|
                                 exact ST4].
      +  
        rewrite F4. rewrite F4 in TAIL.
        apply (CW.comp_wfF _ p (bv_unsigned tp + -164) e rt c108 m3 F fc);
          [clear - P0; lia| clear - PB HA1; lia| clear - TPR; lia| clear - TPRg; lia| exact SEPH| exact ER| exact RTR|
           exact R1| exact CE3| exact C1083| exact MI3|].
        intros m4 MU4 WM4 MI4 CE4 C1084.
        destruct (KEEPST m3 m4 108 112 ltac:(clear; lia) ltac:(clear; lia) RP3 FR3 ST3 MU4 WM4 MI4 CE4)
          as (RP4 & FR4 & ST4).
        apply (TAIL m4 (wz 1)); [intros H; exfalso; apply H; reflexivity| intros _ H; exfalso; exact (R1 H)|
                                 intros _ _; exact (conj MU4 C1084)| exact WM4| exact MI4| exact RP4| exact FR4|
                                 exact ST4].
    -  
      apply (CW.comp_wfN _ (bv_unsigned tp + -164) e fl m3 F fc);
        [clear - TPR; lia| clear - TPRg; lia| exact ER| exact FLR| exact F4| exact CE3|].
      apply (TAIL m3 (wz 11)); [intros _; reflexivity| intros H; exfalso; exact (F4 H)| intros H; exfalso; exact (F4 H)|
                                exact (FR.wmono_refl DI.psegsS m3)| exact MI3| exact RP3| exact FR3| exact ST3].
  Qed.

   

   
   
   
  Variable str_out : Z -> Z -> Prop.
  Variable GZERROR_STACK_S : Z.
   
  Hypothesis GZERR_DEPTH : 0 <= GZERROR_STACK_S /\ GZERROR_STACK_S + 96 <= CD.
   
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> LM.ro_addr DI.psegsS (Z_to_bv 64 x) = true) -> str_out a n.
   
  Hypothesis GZ_RHEAP_NOT_RO : forall (st : PState) (LB : list block) (m : mem) (a : Z),
    RHEAP st LB m -> GC.gz_in_blks LB a -> LM.ro_addr DI.psegsS (Z_to_bv 64 a) = false.
  Hypothesis GZ_BMAP_KEEP : GC.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
   
  Hypothesis H_ERR : @GO.gz_error_spec_s_stmtD rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    str_out RATPS prelro0S rclientS AP.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.

   
  Lemma comp_err_msg : forall (st0 : PState) (m0 m3 : mem) (LB LBL : list block) (sp tp : word)
      (L : N -> option block) (p : Z) (g1 : GS.gzst) (b0 : word) (e : Z),
    RHEAP st0 (LB ++ LBL) m0 -> LM.mem_inv DI.psegsS m3 ->
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m3 L p g1 ->
    (forall b k, GS.gz_msg_freed g1 = Some b -> L b = Some k -> In k (LB ++ LBL)) ->
    AP.d_errmsgstr <= bv_unsigned b0 ->
    bv_unsigned b0 + Z.of_nat (length (StrError.strerror_m e)) + 1 <= AP.d_errmsgstr + AP.dz_errmsgstr ->
    bytes_at DI.psegsS m3 (bv_unsigned b0) (map (Z_to_bv 8) (StrError.strerror_m e ++ [0])) ->
    GO.cstr DI.psegsS str_out m3 (bv_unsigned b0) (StrError.strerror_m e) /\ 0 < bv_unsigned b0
    /\ Z.of_nat (length (StrError.strerror_m e)) <= 40
    /\ exists slack : list byte, GO.msg_slack DI.psegsS m3 (bv_unsigned b0) (StrError.strerror_m e) slack
         /\ GO.kept_ro DI.psegsS SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned b0)
              (Z.of_nat (length (StrError.strerror_m e)) + 1 + Z.of_nat (length slack))
         /\ GO.msg_avoids_x L p g1 (bv_unsigned b0)
              (Z.of_nat (length (StrError.strerror_m e)) + 1 + Z.of_nat (length slack))
         /\ bv_unsigned b0 + Z.of_nat (length (StrError.strerror_m e)) + 1 + Z.of_nat (length slack) <= 2^47.
  Proof using GZ_RHEAP_NOT_RO GZ_STR_OUT_RO.
    intros st0 m0 m3 LB LBL sp tp L p g1 b0 e HR MI REP FB B1 B2 BA.
    pose proof (strerror_len40 e) as S40.
    assert (A0 : 0 < AP.d_errmsgstr) by (vm_compute; reflexivity).
    assert (AE : AP.d_errmsgstr + AP.dz_errmsgstr + 8 <= 2^47) by (vm_compute; discriminate).
    set (s := StrError.strerror_m e) in *. set (a := bv_unsigned b0) in *.
    assert (SLL : length (errtab_slack (a + Z.of_nat (length s) + 1)) = 8%nat) by (apply errtab_slack_len; lia).
    split; [| split; [lia| split; [lia|]]].
    - unfold GO.cstr, GC.cstr_at. split; [exact BA| split; [apply strerror_chars|]].
      apply GZ_STR_OUT_RO; [lia|]. intros x Hx. apply errtab_addr. lia.
    - exists (errtab_slack (a + Z.of_nat (length s) + 1)).
      split; [| split; [| split]].
      + unfold GO.msg_slack. split.
        * apply (LM.ro_bytes_at DI.psegsS m3 _ _ MI); [lia| rewrite SLL; lia|].
          apply errtab_slack_ro. lia.
        * rewrite SLL. pose proof (Z.mod_pos_bound (- (a + Z.of_nat (length s) + 1)) 8 ltac:(lia)). lia.
      + unfold GO.kept_ro, GzStrKeptRoP.gz_str_kept_ro. intros x Hx. right. apply errtab_addr.
        rewrite SLL in Hx. lia.
      + unfold GO.msg_avoids_x. intros x Hx HX. rewrite SLL in Hx.
        assert (RO : LM.ro_addr DI.psegsS (Z_to_bv 64 x) = true) by (apply errtab_addr; lia).
        pose proof REP as (pa & ma & ia & oa & nx & stw & jk & hw & efw & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                           & BS & CL & _).
        destruct HX as [HX|[HX|(b & HF & (b' & k & Hb' & Hk & Hr))]].
        * rewrite (rw_cells_not_ro m3 p _ x CL MI ltac:(cbn [GSP.gz_cells cells_size csize GSP.c4 GSP.c8 Nat.add]; lia))
            in RO. discriminate RO.
        * rewrite (rw_cells_not_ro m3 p _ x CL MI ltac:(cbn [GSP.gz_cells cells_size csize GSP.c4 GSP.c8 Nat.add]; lia))
            in RO. discriminate RO.
        * destruct Hb' as [<-|[]].
          rewrite (GZ_RHEAP_NOT_RO st0 (LB ++ LBL) m0 x HR (ex_intro _ k (conj (FB b k HF Hk) Hr))) in RO.
          discriminate RO.
      + rewrite SLL. lia.
  Qed.

   
  Lemma comp_cor_msg : forall (st0 : PState) (m0 m3 : mem) (LB LBL : list block) (sp tp : word)
      (L : N -> option block) (p : Z) (g1 : GS.gzst),
    RHEAP st0 (LB ++ LBL) m0 -> LM.mem_inv DI.psegsS m3 ->
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m3 L p g1 ->
    (forall b k, GS.gz_msg_freed g1 = Some b -> L b = Some k -> In k (LB ++ LBL)) ->
    GO.cstr DI.psegsS str_out m3 (bv_unsigned (wz CW.COMP_MSGC)) WM.MSG_CORRUPT /\ 0 < bv_unsigned (wz CW.COMP_MSGC)
    /\ Z.of_nat (length WM.MSG_CORRUPT) <= 40
    /\ exists slack : list byte, GO.msg_slack DI.psegsS m3 (bv_unsigned (wz CW.COMP_MSGC)) WM.MSG_CORRUPT slack
         /\ GO.kept_ro DI.psegsS SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned (wz CW.COMP_MSGC))
              (Z.of_nat (length WM.MSG_CORRUPT) + 1 + Z.of_nat (length slack))
         /\ GO.msg_avoids_x L p g1 (bv_unsigned (wz CW.COMP_MSGC))
              (Z.of_nat (length WM.MSG_CORRUPT) + 1 + Z.of_nat (length slack))
         /\ bv_unsigned (wz CW.COMP_MSGC) + Z.of_nat (length WM.MSG_CORRUPT) + 1 + Z.of_nat (length slack) <= 2^47.
  Proof using GZ_RHEAP_NOT_RO GZ_STR_OUT_RO.
    intros st0 m0 m3 LB LBL sp tp L p g1 HR MI REP FB.
    pose proof cormsg_bounds as AB.
    rewrite unsigned_lit by (clear - AB; lia).
    rewrite cormsg_len38.
    assert (SLL : length (skipn 39 cormsg_bytes) = 8%nat) by (rewrite length_skipn, cormsg_len; reflexivity).
    split; [| split; [clear - AB; lia| split; [clear; lia|]]].
    - unfold GO.cstr, GC.cstr_at. split; [| split; [exact cormsg_chars|]].
      + assert (BA : bytes_at DI.psegsS m3 CW.COMP_MSGC (map (Z_to_bv 8) (WM.MSG_CORRUPT ++ [0]))).
        { rewrite <- cormsg_text. apply (LM.ro_bytes_at DI.psegsS m3 _ _ MI);
            [clear - AB; lia| rewrite length_firstn, cormsg_len; clear - AB; lia|].
          apply ro_bytes_firstn. exact cormsg_ro. }
        exact BA.
      + apply GZ_STR_OUT_RO; [clear; lia|]. intros x Hx. apply cormsg_addr.
        pose proof cormsg_len38 as E38. assert (E38z : Z.of_nat 38 = 38) by reflexivity.
        clear - Hx E38 E38z. lia.
    - exists (skipn 39 cormsg_bytes). split; [| split; [| split]].
      + unfold GO.msg_slack. rewrite cormsg_len38. split.
        * apply (LM.ro_bytes_at DI.psegsS m3 _ _ MI); [clear - AB; zlits; lia| rewrite SLL; clear - AB; zlits; lia|].
          match goal with |- LM.ro_bytes _ ?A _ => replace A with (CW.COMP_MSGC + Z.of_nat 39) by (clear; zlits; lia) end.
          exact (ro_bytes_skipn DI.psegsS 39 _ _ cormsg_ro).
        * rewrite SLL. pose proof (Z.mod_pos_bound (- (CW.COMP_MSGC + Z.of_nat 38 + 1)) 8 ltac:(clear; lia)).
          zlits. lia.
      + unfold GO.kept_ro, GzStrKeptRoP.gz_str_kept_ro. intros x Hx. right. apply cormsg_addr.
        rewrite SLL in Hx. clear - Hx. zlits. lia.
      + unfold GO.msg_avoids_x. intros x Hx HX. rewrite SLL in Hx.
        assert (RO : LM.ro_addr DI.psegsS (Z_to_bv 64 x) = true) by (apply cormsg_addr; clear - Hx; zlits; lia).
        pose proof REP as (pa & ma & ia & oa & nx & stw & jk & hw & efw & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                           & BS & CL & _).
        destruct HX as [HX|[HX|(b & HF & (b' & k & Hb' & Hk & Hr))]].
        * rewrite (rw_cells_not_ro m3 p _ x CL MI ltac:(cbn [GSP.gz_cells cells_size csize GSP.c4 GSP.c8 Nat.add]; lia))
            in RO. discriminate RO.
        * rewrite (rw_cells_not_ro m3 p _ x CL MI ltac:(cbn [GSP.gz_cells cells_size csize GSP.c4 GSP.c8 Nat.add]; lia))
            in RO. discriminate RO.
        * destruct Hb' as [<-|[]].
          rewrite (GZ_RHEAP_NOT_RO st0 (LB ++ LBL) m0 x HR (ex_intro _ k (conj (FB b k HF Hk) Hr))) in RO.
          discriminate RO.
      + rewrite SLL. clear - AB. zlits. lia.
  Qed.

   
  Lemma comp_errx_fp : forall (L : N -> option block) (m : mem) (p : Z) (g g1 : GS.gzst) (a : Z),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g ->
    GS.gz_msg g1 = GS.gz_msg g -> GS.gz_err g1 = GS.gz_err g ->
    GO.gz_error_x L p g1 a -> GSP.gzfp L p g a.
  Proof.
    intros L m p g g1 a REP EM EE [Ha|[Ha|(b & HF & (b' & k & Hb' & Hk & Hr))]]; [left; lia| left; lia|].
    destruct Hb' as [<-|[]].
    assert (HF0 : GS.gz_msg_freed g = Some b) by (unfold GS.gz_msg_freed in *; rewrite EM, EE in HF; exact HF).
    unfold GS.gz_msg_freed in HF0. destruct (GS.gz_msg g) as [|b0 s0] eqn:Em; [discriminate HF0|].
    destruct (GS.gz_err g =? ZIface.Z_MEM_ERROR); [discriminate HF0|]. injection HF0 as HE. subst b0.
    pose proof (GSP.in_owned_msg g b s0 Em) as IO.
    pose proof REP as (pa & ma & ia & oa & nx & stw & jk & hw & efw & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & BS & CL & _ & _ & _ & _ & _ & _ & _ & _ & APT).
    right. exists b, k. split.
    - pose proof IO as IO'. unfold GSP.gz_owned in IO'. destruct (GS.gz_blks g); [destruct IO'| right; exact IO'].
    - split; [exact (GSP.owned_not_self L g p b APT BS IO)| split; [exact Hk| exact Hr]].
  Qed.

   
  Lemma comp_err_res : forall (m : mem) (d : DS) (LBL : list block) (p : Z) (g g1 : GS.gzst) (err : Z) (s : list Z)
      (gh0 : ZH.zgS),
    err <> ZIface.Z_MEM_ERROR -> WR.gz_wokwc g1 ->
    (GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g -> WR.gz_wokw g1) ->
    GS.gz_avail_in g1 <= GS.gz_avail_in g ->
    forall (g2 : GS.gzst) (gh : ZH.zgS),
      GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) g1 err (Some s) gh0 = Prog.MRet (g2, gh) ->
      WR.gz_wokwc g2 /\ (GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g -> WR.gz_wokw g2)
      /\ GS.gz_avail_in g2 <= GS.gz_avail_in g.
  Proof.
    intros m d LBL p g g1 err s gh0 NEM W1c W1s A1 g2 gh E.
    destruct (gz_error_h_result g1 err (Some s) _ _ _ E) as (alloc & EG2).
    destruct (gz_error_m_errmsg g1 err s alloc NEM) as (e' & mm & EQ2 & EMM).
    rewrite EQ2 in EG2. subst g2.
    split; [| split].
    - destruct W1c as (WC & XM & XS & XP). exact (conj WC (conj EMM (conj XS XP))).
    - intros WHS. destruct (W1s WHS) as (WK1 & XM & XS & XP). exact (conj WK1 (conj EMM (conj XS XP))).
    - exact A1.
  Qed.

  

  Lemma comp_ret_glue : forall (cor : bool) (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt DI.psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz (-1)) x19 x20 x21 x22 x23 x24
                             x25 x26 x27 x28 x29 x30 x31) F (wz CW.COMP_28c) fc None m (seg_rom DI.psegsS)) ->
    evt DI.psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (if cor then x18 else wz (-1)) x19
                             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (ret_pc (wz (if cor then CW.COMP_2d8 else CW.COMP_28c))) fc None m (seg_rom DI.psegsS)).
  Proof.
    intros cor Q m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 K.
    destruct cor; cbv iota beta.
    - rewrite (ret_pc_even CW.COMP_2d8) by (unfold CW.COMP_2d8; first [lia| reflexivity]).
      apply CW.comp_cg. exact K.
    - rewrite (ret_pc_even CW.COMP_28c) by (unfold CW.COMP_28c; first [lia| reflexivity]). exact K.
  Qed.

  

  Lemma comp_err_tail :
    forall (cor : bool) (err : Z) (s : list Z)
           (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc0 fc : bv 32) (m : mem) (st : PState) (d : DS)
           (LB LBL : list block) (lo B p : Z) (g g1 : GS.gzst) (ef : list Z) (j : list byte)
           (m3 : mem) (d2 : DS) (F3 : bvmap 5 word)
           (b0 y5 y6 y7 y9 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word),
      cpre CD CT m st d LB LBL ra sp tp fc0 lo B ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      0 <= p -> p + 248 <= ATOP ->
      err <> ZIface.Z_MEM_ERROR -> GS.gz_s32 err -> bv_signed (wz err) = err ->
      gz_samexo g g1 -> (forall b s', GS.gz_out g = Some (b, s') -> exists s1, GS.gz_out g1 = Some (b, s1)) ->
      (forall (g2 : GS.gzst) (gh : ZH.zgS),
         GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) g1 err (Some s) (ZH.gs0 d2) = Prog.MRet (g2, gh) ->
         WR.gz_wokwc g2 /\ (GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g -> WR.gz_wokw g2)
         /\ GS.gz_avail_in g2 <= GS.gz_avail_in g) ->
      (forall q, GS.gz_next_in g = GS.GpBuf q -> GS.gz_size g <> 0 -> exists q1, GS.gz_next_in g1 = GS.GpBuf q1) ->
      (GS.gz_size g1 <> 0 -> exists b s k, GS.gz_in g1 = Some (b, s) /\ bmapS (DState.d_blocks d) LBL b = Some k
         /\ rw_cells DI.psegsS m3 (p + 136) [GSP.c8 (GSP.gz_ptr_val (blk_addr k) (GS.gz_next_in g1))]) ->
      cpost sp tp LB LBL (GSP.gzfp (bmapS (DState.d_blocks d) LBL) p g) lo m st d2 m3 LBL fc B ->
      DState.d_sched32 d2 = DState.d_sched32 d -> DState.d_cfg d2 = DState.d_cfg d ->
      DState.d_alloc_n d2 = DState.d_alloc_n d -> DState.d_blocks d2 = DState.d_blocks d ->
      rw_cells DI.psegsS m3 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      stk DI.psegsS m3 lo (bv_unsigned sp + -96) -> LM.mem_inv DI.psegsS m3 ->
      GSP.gzrep DI.psegsS gz_defrep gz_infrep m3 (bmapS (DState.d_blocks d) LBL) p g1 ->
      ((forall b k, GS.gz_msg_freed g1 = Some b -> bmapS (DState.d_blocks d) LBL b = Some k -> In k (LB ++ LBL)) ->
       GO.cstr DI.psegsS str_out m3 (bv_unsigned b0) s /\ 0 < bv_unsigned b0 /\ Z.of_nat (length s) <= 40
       /\ exists slack : list byte, GO.msg_slack DI.psegsS m3 (bv_unsigned b0) s slack
            /\ GO.kept_ro DI.psegsS SYS_B sched_fp rclientS (LB ++ LBL) (Z_to_bv 64 (bv_unsigned sp - 96)) tp (bv_unsigned b0)
                 (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
            /\ GO.msg_avoids_x (bmapS (DState.d_blocks d) LBL) p g1 (bv_unsigned b0)
                 (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
            /\ bv_unsigned b0 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47) ->
      comp_ibk (bmapS (DState.d_blocks d) LBL) g m m3 ->
      implM DI.psegsS
        (ZH.zliftS raw_malloc raw_free ZHooksD.G0
           (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g1 err (Some s))
                        (fun g2 => ZIface.sret (-1, g2, ef))) d2) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR (wz (if cor then CW.COMP_2d8 else CW.COMP_28c)) (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) y9 (wz p)
                 (wz err) b0 y13 y14 y15 y16 y17 (if cor then y18 else wz (-1)) y19 y20 y21 y22 y23 y24 y25 s10 s11
                 y28 y29 y30 y31)
            F3 (wz AP.f_gz_error) fc None m3 (seg_rom DI.psegsS)).
  Proof.
    intros cor err s ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 fc m st d LB LBL lo B p g g1 ef j m3 d2 F3
           b0 y5 y6 y7 y9 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
           PRE WH P0 PB NEM ER32 ERS SX OUTK RES B1 C136 RP3 DS2 DC2 DA2 DB2 FR3 ST3 MI3 REP3 MSGP IBK3.
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    assert (LD2 : bmapS (DState.d_blocks d2) LBL = L) by (unfold L; rewrite DB2; reflexivity).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & STk & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    apply (cd_lower _ _ _ CD_GE) in LOD.
    pose proof WH as (MD & REP & HV & (WKc & NIc) & HIN).
    pose proof HIN as (NDB & HINB & HINJ).
    pose proof SX as (SXm & SXh & SXs & SXi & SXg & SXe & SXb & SXself).
    pose proof RP3 as ((MIk & STkk & RAk & RHk & LRk & RPk & SCk & ECk & SRk & LSk) & XPk & NDk & IDSk).
    set (X1 := GSP.gzfp L p g).
    assert (XIN : forall a, X1 a -> GC.gz_in_blks (LB ++ LBL) a).
    { intros a [Hs | (b & k & Hb & Hne & Lk & Hr)].
      - pose proof REP as (pa & ma & ia & oa & nx & stw & jk & hw & efw & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                           & (k & Lk & Ak & Sk) & _).
        destruct (HINB (GS.gz_self g) (or_introl eq_refl)) as (k' & Lk' & Ik').
        pose proof (eq_trans (eq_sym Lk') Lk) as Ek. injection Ek as <-.
        exists k'. split; [apply in_or_app; right; exact Ik'| lia].
      - destruct (HINB b Hb) as (k' & Lk' & Ik').
        pose proof (eq_trans (eq_sym Lk') Lk) as Ek. injection Ek as <-.
        exists k'. split; [apply in_or_app; right; exact Ik'| lia]. }
    assert (XBL : forall a, X1 a -> 0 <= a < ATOP).
    { intros a Ha. destruct (XIN a Ha) as (k & Ik & Hk).
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Ik) as (KA0 & KS0 & KAB). lia. }
    assert (FBL : forall b k, GS.gz_msg_freed g1 = Some b -> L b = Some k -> In k (LB ++ LBL)).
    { intros b k HF Lk. unfold GS.gz_msg_freed in HF. destruct (GS.gz_msg g1) as [|b' s'] eqn:Em1; [discriminate HF|].
      destruct (GS.gz_err g1 =? ZIface.Z_MEM_ERROR); [discriminate HF|]. injection HF as <-.
      assert (Em : GS.gz_msg g = GS.GzMsg b' s') by congruence. pose proof (GSP.in_owned_msg g b' s' Em) as IO.
      assert (IB : In b' (GS.gz_blks g)) by (unfold GSP.gz_owned in IO; destruct (GS.gz_blks g); [destruct IO| right; exact IO]).
      destruct (HINB b' IB) as (k' & Lk' & Ik').
      pose proof (eq_trans (eq_sym Lk') Lk) as Ek. injection Ek as <-.
      apply in_or_app; right; exact Ik'. }
    assert (EXF : forall a, GO.gz_error_x L p g1 a -> X1 a) by (intros a Ha; exact (comp_errx_fp L m p g g1 a REP SXg SXe Ha)).
     
    pose proof (@KIT.gzk_pre_k rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                  GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT
                  GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 CD CT GZERROR_STACK_S
                  GO.GZERROR_TICKS 96 m st d LB LBL ra (wz (if cor then CW.COMP_2d8 else CW.COMP_28c)) sp tp fc0 lo B X1 st
                  d2 m3 LBL fc) as CP.
    specialize (CP ltac:(clear; lia) eq_refl ltac:(clear - GZERR_DEPTH; lia)
                  ltac:(clear - GZERR_DEPTH; lia)
                  ltac:(unfold GO.GZERROR_TICKS; clear - CT_GE; lia) PRE RP3 XIN DS2 DC2 DA2
                  ltac:(replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia; exact ST3)
                  ltac:(destruct cor; cbv iota beta; unfold CW.COMP_28c, CW.COMP_2d8; rewrite unsigned_lit by lia;
                        reflexivity)).
     
    destruct (gz_error_h_run g1 err (Some s) (ZH.gs0 d2)) as (g2 & gh1 & E1 & SC1 & CF1).
    destruct (gz_error_h_result g1 err (Some s) _ _ _ E1) as (alloc & EG2).
    destruct (RES g2 gh1 E1) as (WC2 & WS2 & A2).
    destruct (gz_error_m_errmsg g1 err s alloc NEM) as (e' & mm & EQ2 & EMM).
    destruct gh1 as [t1 sc1 cf1 sy1 er1 lg1]. cbn [ZH.gs_sched32 ZH.gs_cfg ZH.gs0] in SC1, CF1. subst sc1 cf1.
    replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) by lia.
    refine (ZK.zliftS_seq raw_malloc raw_free DI.psegsS _ _ ZHooksD.G0
              (fun hk => GzErrorS.gz_error_h hk g1 err (Some s))
              (fun a hk => ZIface.sret (-1, a, ef)) d2 g2 t1 sy1 er1 lg1 (-1, g2, ef) t1 sy1 er1 [] st _ _ _ E1 _ _ _).
    { intros l. reflexivity. }
    {  
      eapply H_ERR.
      - apply unsigned_lit. lia.
      - exact ERS.
      - exact ER32.
      - cbv beta iota. rewrite LD2. exact (MSGP FBL).
      - rewrite EG2, EQ2 in WC2. exact (proj2 (proj2 (proj2 WC2))).
      - rewrite LD2. exact REP3.
      - rewrite LD2. unfold GSP.gz_in_heap. rewrite SXb. exact HIN.
      - exact CP. }
     
    intros d1 st1 ms1 (F' & fc' & FK & (POST1 & LKP)).
    destruct POST1 as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & LBL'
                       & -> & CP1 & BK1 & LK1 & REP1 & HIN1).
    rewrite LD2 in CP1, BK1. cbn [snd] in LKP.
    pose proof CP1 as ((MI1 & ST1 & RA1 & RH1 & LR1 & RP1 & SC1' & EC1 & SR1 & LS1) & XP1 & ND1 & IDS1).
    rewrite unsigned_lit in ST1 by lia.
    assert (FR1 : rw_cells DI.psegsS m' (bv_unsigned sp - 96)
                    [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (KIT.gzk_keep_frame DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS
               GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE LB LBL (Z_to_bv 64 (bv_unsigned sp - 96)) tp (GO.gz_error_x L p g1) lo m3 st1
               d1 m' LBL' fc' B (bv_unsigned sp - 96) _ CP1 ltac:(rewrite unsigned_lit by lia; reflexivity)).
      - intros a Ha. cbn [cells_size csize Nat.add] in Ha. split.
        + intros HX. pose proof (XBL a (EXF a HX)). lia.
        + exact (KIT.gzk_frame_not_xsys DI.psegsS SYS_B RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                   GZ_SCHED_BELOW CD CT 96 m st d LB LBL ra sp tp fc0 lo B
                   ltac:(pose proof CD_GE; lia) PRE a ltac:(lia)).
      - replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia. exact FR3. }
    apply (proj2 (ZK.zliftS_ret raw_malloc raw_free DI.psegsS _ ZHooksD.G0 (-1, g2, ef) d1 st1 _ _)).
    apply implMD_ret.
    apply comp_ret_glue.
    replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) in * by lia.
    eapply (CW.comp_epi _ (bv_unsigned sp) lo j); [exact MI1| exact ST1| clear - LOD; lia| exact FR1|].
    intros STF. rewrite wz_unsigned.
    apply evt_done.
     
    rewrite EQ2 in EG2. subst g2.
    assert (NODUP1 : List.NoDup (map blk_id LBL')).
    { pose proof (GZ_RHEAP_NODUP st1 (LB ++ LBL') m' RH1) as H. rewrite map_app in H.
      exact (NoDup_app_remove_l _ _ H). }
    assert (KEEPMAP : forall b5 s5', GS.gz_in g = Some (b5, s5') ->
              bmapS (DState.d_blocks d1) LBL' b5 = L b5).
    { intros b5 s5' Ein.
      assert (IB : In b5 (GS.gz_blks g)).
      { pose proof (GSP.in_owned_in g b5 s5' Ein) as IO. unfold GSP.gz_owned in IO.
        destruct (GS.gz_blks g); [destruct IO| right; exact IO]. }
      destruct (HINB b5 IB) as (k & Lk & Ik). fold L in Lk. rewrite Lk.
      assert (LU : ZHooksD.blk_lookup b5 (DState.d_blocks d2) = Some (blk_id k, blk_size k)).
      { rewrite <- LD2 in Lk. exact (GZ_BMAP_LOOKUP _ _ _ _ LRk Lk). }
      assert (NF : GS.gz_msg_freed g1 <> Some b5).
      { intros HF. unfold GS.gz_msg_freed in HF. destruct (GS.gz_msg g1) as [|b' s'] eqn:Em1; [discriminate HF|].
        destruct (GS.gz_err g1 =? ZIface.Z_MEM_ERROR); [discriminate HF|]. injection HF as HE. subst b'.
        assert (Em : GS.gz_msg g = GS.GzMsg b5 s') by congruence.
        exact (in_ne_msg g b5 s5' b5 s' (proj1 (NoDup_ListNoDup _) NDB) Ein Em eq_refl). }
      pose proof (LKP b5 _ LU NF) as LU1.
      assert (IK' : In k LBL') by (refine (LK1 b5 _ k LU LU1 _); rewrite LD2; exact Lk).
      apply (GZ_BMAP_KEEP (DState.d_blocks d2) LBL (DState.d_blocks d1) LBL' b5 k LRk LR1 NODUP1);
        [rewrite LD2; exact Lk| rewrite LU1, LU; reflexivity| exact IK']. }
    assert (KEEPMAPO : forall b5 s5', GS.gz_out g = Some (b5, s5') ->
              bmapS (DState.d_blocks d1) LBL' b5 = L b5).
    { intros b5 s5' Eout.
      assert (IB : In b5 (GS.gz_blks g)).
      { pose proof (GSP.in_owned_out g b5 s5' Eout) as IO. unfold GSP.gz_owned in IO.
        destruct (GS.gz_blks g); [destruct IO| right; exact IO]. }
      destruct (HINB b5 IB) as (k & Lk & Ik). fold L in Lk. rewrite Lk.
      assert (LU : ZHooksD.blk_lookup b5 (DState.d_blocks d2) = Some (blk_id k, blk_size k)).
      { rewrite <- LD2 in Lk. exact (GZ_BMAP_LOOKUP _ _ _ _ LRk Lk). }
      assert (NF : GS.gz_msg_freed g1 <> Some b5).
      { intros HF. unfold GS.gz_msg_freed in HF. destruct (GS.gz_msg g1) as [|b' s'] eqn:Em1; [discriminate HF|].
        destruct (GS.gz_err g1 =? ZIface.Z_MEM_ERROR); [discriminate HF|]. injection HF as HE. subst b'.
        assert (Em : GS.gz_msg g = GS.GzMsg b5 s') by congruence.
        exact (out_ne_msg g b5 s5' b5 s' (proj1 (NoDup_ListNoDup _) NDB) Eout Em eq_refl). }
      pose proof (LKP b5 _ LU NF) as LU1.
      assert (IK' : In k LBL') by (refine (LK1 b5 _ k LU LU1 _); rewrite LD2; exact Lk).
      apply (GZ_BMAP_KEEP (DState.d_blocks d2) LBL (DState.d_blocks d1) LBL' b5 k LRk LR1 NODUP1);
        [rewrite LD2; exact Lk| rewrite LU1, LU; reflexivity| exact IK']. }
     
    assert (XNE : forall a, GO.gz_error_x L p g1 a -> comp_notin L g a).
    { intros a [HX|[HX|(bm & HF & (b' & k' & Hb' & Hk' & Hr))]].
      - exact (comp_notin_state m L p g a REP ltac:(clear - HX; lia)).
      - exact (comp_notin_state m L p g a REP ltac:(clear - HX; lia)).
      - destruct Hb' as [<-|[]].
        unfold GS.gz_msg_freed in HF. destruct (GS.gz_msg g1) as [|b'' s''] eqn:Em1; [discriminate HF|].
        destruct (GS.gz_err g1 =? ZIface.Z_MEM_ERROR); [discriminate HF|]. injection HF as HE. subst b''.
        assert (Em : GS.gz_msg g = GS.GzMsg bm s'') by congruence.
        intros bi si ki Ein Lki Hri.
        assert (NE : bm <> bi).
        { intros E. subst bi. exact (in_ne_msg g bm si bm s'' (proj1 (NoDup_ListNoDup _) NDB) Ein Em eq_refl). }
        destruct (comp_blks_disj st m L LB LBL g bm bi k' ki HR HIN
                    (comp_owned_blks g bm (GSP.in_owned_msg g bm s'' Em))
                    (comp_owned_blks g bi (GSP.in_owned_in g bi si Ein)) NE Hk' Lki) as [H|H];
          clear - H Hr Hri; lia. }
    unfold comp_c_post5, GW.gz_w_post.
    do 14 eexists. exists F', fc', m', LBL'.
    split; [reflexivity|].
    split.
    {  
      assert (STK2 : stk DI.psegsS m' (bv_unsigned sp - 96) (bv_unsigned sp)).
      { pose proof (FR.stk_of_rw_cells DI.psegsS m' _ _ FR1) as SK. cbn [cells_size csize] in SK.
        replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK by lia.
        replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia. exact SK. }
      pose proof (KIT.gzk_tls_ok RHEAP RATPS GZ_RHEAP_TLS0 st (LB ++ LBL) m tp X1 HR HTP XIN) as XT.
      pose proof (@KIT.gzk_inv_extend rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                    rclientS GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                    GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT
                    CD CT 96 m st d LB LBL ra sp tp fc0 lo B X1 (GO.gz_error_x L p g1)
                    st d2 m3 LBL fc st1 d1 m' LBL' fc' ltac:(pose proof CD_GE; lia) PRE RP3 XIN XT DS2 DC2 DA2
                    CP1 STK2) as EXT.
      apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL _ X1 lo m st1 d1 m' LBL' fc' B EXT).
      intros a [H|H]; [exact H| exact (EXF a H)]. }
    split.
    {  
      intros x ex Hx. rewrite <- DB2 in Hx. destruct (BK1 x ex Hx) as [H|H]; [left; exact H| right].
      intros k Ik Ek a Ha. exact (EXF a (H k Ik Ek a Ha)). }
    split.
    { intros x ex k Hx Hx1 Hk. rewrite <- DB2 in Hx, Hk. exact (LK1 x ex k Hx Hx1 Hk). }
     
    assert (CELL2 : GS.gz_size (GS.gz_set_errmsg e' mm g1) <> 0 ->
              exists b s k, GS.gz_in (GS.gz_set_errmsg e' mm g1) = Some (b, s)
                /\ bmapS (DState.d_blocks d1) LBL' b = Some k
                /\ rw_cells DI.psegsS m' (p + 136)
                     [GSP.c8 (GSP.gz_ptr_val (blk_addr k) (GS.gz_next_in (GS.gz_set_errmsg e' mm g1)))]).
    { intros SZ2. destruct (C136 SZ2) as (b5 & s5' & k & Ein & Lk & C5). exists b5, s5', k.
      split; [exact Ein| split].
      - rewrite (KEEPMAP b5 s5' ltac:(rewrite <- SXi; exact Ein)). exact Lk.
      - apply (KIT.gzk_keep_blk DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                 GZ_RPRES_BLK GZ_HEAP_APART_XSYS st LB LBL (Z_to_bv 64 (bv_unsigned sp - 96)) tp (GO.gz_error_x L p g1)
                 lo m3 st1 d1 m' LBL' fc' B (p + 136) _ CP1 RHk HTP); [| exact C5].
        intros a Ha. cbn [cells_size csize GSP.c8 Nat.add] in Ha. split.
        + apply XIN. left. lia.
        + intros [HX|[HX|(b & HF & (b' & k' & Hb' & Hk' & Hr))]]; [lia| lia|].
          destruct Hb' as [<-|[]].
          pose proof REP3 as (pa & ma & ia & oa & nx & stw & jk & hw & efw & rs & fn & ni & no & ao & pad1 & pad2 & zr1
                              & zr2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & APT1).
          unfold GS.gz_msg_freed in HF. destruct (GS.gz_msg g1) as [|b'' s''] eqn:Em1; [discriminate HF|].
          destruct (GS.gz_err g1 =? ZIface.Z_MEM_ERROR); [discriminate HF|]. injection HF as HE. subst b''.
          pose proof (APT1 b k' (GSP.in_owned_msg g1 b s'' Em1) Hk') as AP1. lia. }
    split.
    {  
      split; [destruct WC2 as ((MDW & _) & _); exact MDW|].
      split; [exact REP1|].
      split; [cbn [GS.gz_set_errmsg GS.gz_set_msg GS.gz_set_err GS.gz_have]; rewrite SXh; exact HV|].
      split; [exact (conj WC2 CELL2)| exact HIN1]. }
    split.
    {  
      split.
      - intros b5 s5' Ein. exists s5'. split; [cbn [GS.gz_set_errmsg GS.gz_set_msg GS.gz_set_err GS.gz_in]; rewrite SXi;
          exact Ein|]. exact (KEEPMAP b5 s5' Ein).
      - intros b5 s5' Eout. destruct (OUTK b5 s5' Eout) as (s1' & Eo1). exists s1'.
        split; [cbn [GS.gz_set_errmsg GS.gz_set_msg GS.gz_set_err GS.gz_out]; exact Eo1|].
        exact (KEEPMAPO b5 s5' Eout). }
    split.
    {  
      intros WHS. pose proof (WS2 WHS) as WKW2.
      split; [destruct WC2 as ((MDW & _) & _); exact MDW|].
      split; [exact REP1|].
      split; [cbn [GS.gz_set_errmsg GS.gz_set_msg GS.gz_set_err GS.gz_have]; rewrite SXh; exact HV|].
      split; [| exact HIN1].
      split; [exact WKW2| exact CELL2]. }
    split.
    { exact A2. }
    split.
    { intros q Eq SZ. destruct (B1 q Eq SZ) as (q1 & Eq1). exists q1.
      cbn [GS.gz_set_errmsg GS.gz_set_msg GS.gz_set_err GS.gz_next_in]. exact Eq1. }
     
    exact (comp_ibk_trans _ g m m3 m' IBK3
             (comp_ibk_of_cpost st st1 m3 m' L d1 LB LBL LBL' g _ tp lo B fc' _ RHk HIN HTP XNE CP1)).
  Qed.

   
  Lemma comp_gzfp_below_r : forall (st : PState) (m : mem) (L : N -> option block) (LB LBL : list block) (p : Z)
      (g : GS.gzst) (a : Z),
    RHEAP st (LB ++ LBL) m -> GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g -> GSP.gz_in_heap L g LBL ->
    GSP.gzfp L p g a -> 0 <= a < ATOP.
  Proof using GZ_RHEAP_BELOW.
    intros st m L LB LBL p g a HR REP (NDB & HINB & HINJ) FP.
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & _).
    destruct FP as [Hs | (b & k & Hb & Hne & Lk & Hr)].
    - destruct BS as (k & Lk & Ak & Sk).
      destruct (HINB (GS.gz_self g) (or_introl eq_refl)) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR (in_or_app _ _ _ (or_intror Ik'))) as (A0 & S0 & AB). lia.
    - destruct (HINB b Hb) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR (in_or_app _ _ _ (or_intror Ik'))) as (A0 & S0 & AB). lia.
  Qed.
   
  Lemma comp_gzfp_below_r2 : forall (st : PState) (m mr : mem) (L : N -> option block) (LB LBL : list block) (p : Z)
      (g : GS.gzst) (a : Z),
    RHEAP st (LB ++ LBL) m -> GSP.gzrep DI.psegsS gz_defrep gz_infrep mr L p g -> GSP.gz_in_heap L g LBL ->
    GSP.gzfp L p g a -> 0 <= a < ATOP.
  Proof using GZ_RHEAP_BELOW.
    intros st m mr L LB LBL p g a HR REP (NDB & HINB & HINJ) FP.
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & _).
    destruct FP as [Hs | (b & k & Hb & Hne & Lk & Hr)].
    - destruct BS as (k & Lk & Ak & Sk).
      destruct (HINB (GS.gz_self g) (or_introl eq_refl)) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR (in_or_app _ _ _ (or_intror Ik'))) as (A0 & S0 & AB). lia.
    - destruct (HINB b Hb) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR (in_or_app _ _ _ (or_intror Ik'))) as (A0 & S0 & AB). lia.
  Qed.
  Lemma comp_gzfp_listed_r : forall (m : mem) (L : N -> option block) (LB LBL : list block) (p : Z) (g : GS.gzst) (a : Z),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g -> GSP.gz_in_heap L g LBL ->
    GSP.gzfp L p g a -> GC.gz_in_blks (LB ++ LBL) a.
  Proof.
    intros m L LB LBL p g a REP (NDB & HINB & HINJ) FP.
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & _).
    destruct FP as [Hs | (b & k & Hb & Hne & Lk & Hr)].
    - destruct BS as (k & Lk & Ak & Sk).
      destruct (HINB (GS.gz_self g) (or_introl eq_refl)) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      exists k. split; [apply in_or_app; right; exact Ik'| lia].
    - destruct (HINB b Hb) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      exists k. split; [apply in_or_app; right; exact Ik'| lia].
  Qed.

  

  Lemma comp_path_dirErr :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (flush : Z) (ext : list Z) (lo B q : Z) (gf : GS.gzst) (ef : list Z) (gh' : ZH.zgS),
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc lo B ->
      GS.gz_size g <> 0 -> GS.gz_direct g <> 0 -> GS.gz_avail_in g <> 0 -> GS.gz_next_in g = GS.GpBuf q ->
      WM.wr_direct (ZH.hooksS ZHooksD.G0) (S (Z.to_nat (GS.gz_avail_in g))) g ext (ghost_of d)
        = Prog.MRet ((false, gf, ef), gh') ->
      FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> FR.wmono DI.psegsS m m1 -> mem_inv DI.psegsS m1 ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      implM DI.psegsS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR rx (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6
                 r7 r8 r9 s10 s11 t3 t4 t5 t6)
            F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9
           t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush ext lo B q gf ef gh' WH PRE SZ DR AVN NIQ WD MU1 WM1 MI1 ST1 FR1.
    destruct (wr_direct_ghost _ _ _ _ _ _ _ _ WD) as (LG1 & SG1 & CG1 & ER1).
    specialize (ER1 eq_refl).
    destruct gh' as [tk1 sc1 cf1 sy1 er1 lg1]. cbn [ZH.gs_log ZH.gs_sched32 ZH.gs_cfg ZH.gs_errno ghost_of] in LG1, SG1, CG1, ER1.
    subst lg1 sc1 cf1.
    pose (GH1 := ZH.mkGS tk1 (DState.d_sched32 d) (DState.d_cfg d) sy1 er1 []).
    pose (G1 := if er1 =? WM.EAGAIN_W then GS.gz_set_again 1 gf else gf).
    pose (ME := fun (_ : unit) (hk : ZH.gzhooks ZH.zgS) =>
                  ZIface.sbind (GzErrorS.gz_error_h hk G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)))
                    (fun g2 => ZIface.sret (-1, g2, ef))).
    unfold GW.gz_comp_z.
    rewrite (zliftS_ext_gs0 _ (fun hk => ZIface.sbind ((fun _ _ => Prog.MRet (tt, GH1)) hk) (fun a => ME a hk)) d).
    2: { cbv beta. rewrite (comp_x_direrr g ext flush d gf ef _ SZ DR WD). reflexivity. }
    destruct (gz_error_ret_run G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)) (fun g2 => (-1, g2, ef)) GH1)
      as (a2' & gh2 & E2 & S2 & C2).
    destruct gh2 as [tk2 sc2 cf2 sy2 er2 lg2]. cbn [ZH.gs_sched32 ZH.gs_cfg] in S2, C2. unfold GH1 in S2, C2.
    cbn [ZH.gs_sched32 ZH.gs_cfg] in S2, C2. subst sc2 cf2.
    match goal with |- implM _ _ _ ?POST ?MS0 =>
      refine (ZK.zliftS_seq raw_malloc raw_free DI.psegsS _ _ ZHooksD.G0 (fun _ _ => Prog.MRet (tt, GH1)) ME d tt tk1 sy1
                er1 [] a2' tk2 sy2 er2 lg2 st
                (fun r s ms => implM DI.psegsS (ZH.zliftS raw_malloc raw_free ZHooksD.G0 (ME (fst r)) (snd r)) s POST ms)
                POST MS0 eq_refl _ _ (fun d1 s1 ms1 H => H))
    end.
    { intros l. exact (lfr_gz_error_ret G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)) (fun g2 => (-1, g2, ef)) _ _ _ E2 l). }
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free DI.psegsS _ ZHooksD.G0 _ d tt GH1); [reflexivity| reflexivity|].
     
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    destruct (comp_fields m _ p g REP) as (C40 & C64 & C144 & RG).
    pose proof WK as ((MDW & W2 & W8 & DIR & _ & _ & _ & _ & S0 & SN) & WX).
    destruct (SN SZ) as (SZW & (bi & bsi & GIN & LBI & BLI) & NIC & DR1C & _).
    assert (DR1 : GS.gz_direct g = 1) by (destruct DIR as [H|H]; [contradiction| exact H]).
    clear DIR.
    destruct (DR1C DR1) as (GON & GSN).
    destruct NIC as [(a' & Ha')|[(AV0 & _)|(q' & NIQ' & Q0 & AVP & QB)]];
      [rewrite NIQ in Ha'; discriminate Ha'| contradiction|].
    rewrite NIQ in NIQ'. injection NIQ' as <-.
    destruct (NI SZ) as (b & s & k & Ein & Lk & C136).
    rewrite GIN in Ein. injection Ein as <- <-.
    rewrite NIQ in C136. cbn [GSP.gz_ptr_val GSP.c8] in C136.
    pose proof REP as (pa & ma & iaw & oa & nx & stw & jk & hw & efw & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & BS & CL & _ & _ & _ & _ & _ & (Hpb & Hpc & Hmsg & Hbuf & Hs) & _ & _ & APT).
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 5 CL ltac:(cbn; lia)) as C28.
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 14 CL ltac:(cbn; lia)) as C76.
    cbn [GSP.gz_cells firstn nth cells_size csize GSP.c4 GSP.c8] in C28, C76. cbn [Nat.add] in C28, C76.
    assert (BU : GSP.gz_bufs g = true) by (unfold GSP.gz_bufs; rewrite (proj2 (Z.eqb_neq _ _) SZ); reflexivity).
    destruct (Hbuf BU) as (BI & _).
    assert (ILV : GS.gz_in_live g = (q, q + GS.gz_avail_in g)).
    { unfold GS.gz_in_live. rewrite NIQ.
      replace (GS.gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; exact AVN). reflexivity. }
    rewrite ILV, GIN in BI. cbn [fst snd] in BI.
    destruct BI as ((k' & Lk' & HA' & Hn') & Hlh & Hh & j1 & j2 & CINa).
    rewrite Lk in Lk'. injection Lk' as <-. subst iaw.
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    apply (cd_lower _ _ _ CD_GE) in LOD.
     
    assert (IBB : In bi (GS.gz_blks g)).
    { pose proof (GSP.in_owned_in g bi bsi GIN) as H. unfold GSP.gz_owned in H.
      destruct (GS.gz_blks g); [destruct H| right; exact H]. }
    destruct (proj1 (proj2 HIN) bi IBB) as (kk & Lkk & Ikk).
    rewrite Lk in Lkk. injection Lkk as <-.
    assert (IKL : In k (LB ++ LBL)) by (apply in_or_app; right; exact Ikk).
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR IKL) as (KA0 & KS0 & KAB).
    pose proof (GZ_RHEAP_POS st (LB ++ LBL) m k HR IKL) as KPOS.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
     
    destruct (KIT.gzk_cells_split DI.psegsS m (blk_addr k) [CB (Z.to_nat q) j1] _ _ CINa) as (_ & CMID & _).
    cbn [cells_size csize] in CMID. rewrite Nat.add_0_r, Z2Nat.id in CMID by (clear - Q0; lia).
    replace (q + GS.gz_avail_in g - q) with (GS.gz_avail_in g) in CMID by ring.
    pose proof (rw_cells_bytes_at _ _ _ _ CMID) as BAm. cbn [cells_bytes cbytes app] in BAm. rewrite app_nil_r in BAm.
    assert (SRCE : WM.in_src g ext = GS.gz_slice bsi q (q + GS.gz_avail_in g)).
    { unfold WM.in_src, WM.zfirst, WM.zskip, GS.gz_slice. rewrite NIQ, GIN. cbn [WM.buf_bytes].
      replace (q + GS.gz_avail_in g - q) with (GS.gz_avail_in g) by ring. reflexivity. }
    assert (LBS : length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g)).
    { rewrite SRCE. unfold GS.gz_slice. rewrite length_firstn, length_skipn. clear - Hh Q0 AVP. lia. }
    assert (BYT : Forall (fun b => 0 <= b < 256) (WM.in_src g ext)).
    { rewrite SRCE. unfold GS.gz_slice. apply forall_firstn_keep, forall_skipn_keep. exact BLI. }
     
    assert (KP := comp_frame_keep m m1 (bv_unsigned sp) lo HATOP ltac:(clear - LOD; lia) MU1).
    assert (KPC : forall A cs, rw_cells DI.psegsS m A cs -> 0 <= A -> A + Z.of_nat (cells_size cs) <= ATOP ->
                    rw_cells DI.psegsS m1 A cs).
    { intros A cs C H0 H1. apply (GSP.rw_cells_agree DI.psegsS m m1 _ _ C WM1). intros a Ha. apply KP.
      clear - H0 H1 Ha. lia. }
    pose proof (KPC _ _ C64 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C64'.
    pose proof (KPC _ _ C144 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C144'.
    pose proof (KPC _ _ C136 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C136'.
    pose proof (KPC _ _ C28 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C28'.
    pose proof (KPC _ _ C76 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C76'.
    assert (CIN1 : bytes_at DI.psegsS m1 (in_addr (blk_addr k) g) (map (Z_to_bv 8) (WM.in_src g ext))).
    { unfold in_addr. rewrite NIQ, SRCE. apply (bytes_at_agree DI.psegsS m m1 _ _ BAm). intros a Ha.
      rewrite length_map in Ha. unfold GS.gz_slice in Ha. rewrite length_firstn, length_skipn in Ha.
      apply KP. clear - Ha KA0 KAB Hh Hn' Q0 AVP. lia. }
    rewrite DR1 in C64'.
    apply evt_wz_tp.
    apply (CW.comp_dirA1 _ p 1 (GS.gz_avail_in g) (bv_unsigned tp) (wz (blk_addr k + q)) m1 F fc);
      [clear - PB; lia| clear - PB HAH; lia| clear; lia| clear; lia|
       clear - AVP QB W8 Q0 SZW; lia| exact AVN|
       clear - TPR TPRg; lia| exact C64'| exact C144'| exact C136'|].
    apply evt_unwz_tp.
     
    pose proof (KIT.gzk_inv_init DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                  CD CT 96 m st d LB LBL ra sp tp fc lo B m1
                  ltac:(pose proof CD_GE; lia) PRE) as INIT.
    assert (STF1 : stk DI.psegsS m1 lo (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells DI.psegsS m1 _ _ FR1) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK by lia.
      exact (FR.stk_merge DI.psegsS m1 lo (bv_unsigned sp + -96) (bv_unsigned sp) ST1 SK ltac:(lia)). }
    replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) in MU1 by lia.
    specialize (INIT MU1 WM1 MI1 STF1).
    replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) in MU1 by lia.
    set (X := GSP.gzfp (Lof d LBL) p g).
    assert (RP1 : cpost sp tp LB LBL X lo m st d m1 LBL fc B).
    { apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun _ => False) X lo m st d m1 LBL fc B INIT). intros x []. }
    assert (XIN : forall a, X a -> GC.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (comp_gzfp_listed_r m _ LB LBL p g a REP HIN Ha)).
    assert (XSB : forall a, p <= a < p + 248 -> X a) by (intros a Ha; left; exact Ha).
    destruct RG as (_ & _ & _ & RFD & _).
    replace (blk_addr k + q) with (in_addr (blk_addr k) g) by (unfold in_addr; rewrite NIQ; reflexivity).
    eapply (comp_dloop (S (Z.to_nat (GS.gz_avail_in g))) _ ra sp gp tp fc m st d LB LBL lo B X p (blk_addr k) (GS.gz_fd g)
              [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] F ext g m1 d
              (wz (GS.gz_again g)));
      [exact PRE| exact XIN| exact XSB| clear - PB; lia| clear - PB; lia| exact RFD| reflexivity| reflexivity|
       rewrite NIQ; exact Q0| unfold in_addr; rewrite NIQ; clear - KPOS Q0; lia| | | | clear - AVP QB W8 Q0 SZW; lia|
       clear; lia| exact LBS| exact BYT| exact RP1|
       reflexivity| reflexivity| reflexivity| symmetry; exact (ZK.zexit_gs0 d)| exact FR1| exact ST1|
       unfold in_addr; rewrite NIQ; exact C136'| exact C144'| exact C28'| exact C76'| exact CIN1| | ].
    -  
      intros a Ha. unfold in_addr in Ha. rewrite NIQ in Ha. rewrite HTP.
      apply (GZ_HEAP_APART_XSYS st (LB ++ LBL) m a HR). exists k. split; [exact IKL|].
      clear - Ha Hh Hn' Q0 AVP. lia.
    - unfold in_addr. rewrite NIQ. left. clear - KAB HATOP Hh Hn' Q0 AVP. lia.
    - unfold in_addr. rewrite NIQ. pose proof (APT bi k (GSP.in_owned_in g bi bsi GIN) Lk) as KAP.
      destruct KAP as [H|H]; [left| right]; clear - H Hh Hn' Q0 AVP; lia.
    -  
      intros gh2 m3 d3 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 EQ.
      rewrite WD in EQ. discriminate EQ.
    -  
      intros k0 r gh2 m2 d2 y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 K0 EQ GH DKE2 R0 RP2 DS2 DC2 DA2 FR2 ST2
             MI2 WMK2 C136e C144e C76e AG2.
      rewrite WD in EQ. injection EQ as EG EE EH.
      rewrite <- EH in GH.
      assert (ED2 : ZK.zexit GH1 d = d2) by (unfold GH1; rewrite GH; symmetry; exact DKE2).
      assert (EER : er1 = DslZlibS.zt_errno (DState.d_t d2)) by (apply (f_equal ZH.gs_errno) in GH; exact GH).
      assert (DB2 : DState.d_blocks d2 = DState.d_blocks d).
      { rewrite DKE2. unfold ZK.zexit. destruct d. reflexivity. }
      set (v := if er1 =? WM.EAGAIN_W then 1 else 0).
      assert (V01 : v = 0 \/ v = 1) by (unfold v; destruct (er1 =? WM.EAGAIN_W); [right| left]; reflexivity).
      assert (G1E : G1 = GS.gz_set_avail_in (GS.gz_avail_in g - k0)
                           (GS.gz_set_next_in (GS.GpBuf (q + k0)) (GS.gz_set_again v g))).
      { unfold G1, v. rewrite EG. destruct (er1 =? WM.EAGAIN_W).
        - exact (proj1 (g1_norm g ext q k0 1 NIQ)).
        - exact (proj2 (g1_norm g ext q k0 0 NIQ)). }
      eapply (comp_werr_pre _ ra sp gp tp fc m st d LB LBL lo B X p r
                [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m2 d2 F);
        [exact PRE| exact RP2| exact XIN| exact XSB| exact DS2| exact DC2| exact DA2| clear - PB; lia| clear - PB; lia|
         exact FR2| reflexivity| exact ST2| exact MI2| exact C76e| rewrite <- EER; exact ER1|].
      intros m3 b0 MU3 WM3 MI3 RP3 FR3 ST3 C763 B1 B2 BA.
      apply CW.comp_ecall288.
      apply evt_done. cbv beta. cbn [fst snd]. rewrite ED2. unfold ME. cbv beta.
      rewrite G1E. rewrite <- EER in B2, BA.
      unfold in_addr in C136e. rewrite NIQ in C136e.
      assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 76 <= a < p + 80) -> m3 (wa a) = m2 (wa a))
        by exact (munch1_agree _ _ m2 m3 MU3).
      assert (WMm3 : FR.wmono DI.psegsS m m3)
        by exact (FR.wmono_trans DI.psegsS _ _ _ (FR.wmono_trans DI.psegsS _ _ _ WM1 WMK2) WM3).
      assert (C136f : rw_cells DI.psegsS m3 (p + 136) [C8 (wz (blk_addr k + q + k0))]).
      { apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ C136e WM3). intros a Ha. cbn [cells_size csize] in Ha.
        apply AG3; clear - Ha PB HAH; lia. }
      assert (C144f : rw_cells DI.psegsS m3 (p + 144) [C4 (wz (GS.gz_avail_in g - k0))]).
      { apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ C144e WM3). intros a Ha. cbn [cells_size csize] in Ha.
        apply AG3; clear - Ha PB HAH; lia. }
      assert (C76f : rw_cells DI.psegsS m3 (p + 76) [C4 (wz v)]).
      { revert C763. unfold v. rewrite <- EER. change WM.EAGAIN_W with 11.
        destruct (er1 =? 11); intros C; exact C. }
      assert (AGm : forall a, GSP.gzfp (Lof d LBL) p g a -> ~ (p + 76 <= a < p + 80) -> ~ (p + 136 <= a < p + 148) ->
                      m3 (wa a) = m (wa a)).
      { intros a Ha H76 H136.
        pose proof (comp_gzfp_below_r st m _ LB LBL p g a HR REP HIN Ha) as Hb.
        rewrite (AG3 a ltac:(clear - Hb HAH; lia) H76).
        rewrite (AG2 a ltac:(clear - Hb HAH; lia) (XIN a Ha) H76 H136). exact (KP a Hb). }
      assert (REP3 : GSP.gzrep DI.psegsS gz_defrep gz_infrep m3 (Lof d LBL) p
                       (GS.gz_set_avail_in (GS.gz_avail_in g - k0) (GS.gz_set_next_in (GS.GpBuf (q + k0))
                          (GS.gz_set_again v g)))).
      { refine (comp_gzrep_dir m m3 (Lof d LBL) p q k0 v (blk_addr k + q + k0) (GS.GpBuf (q + k0)) g bi bsi k REP WMm3
                  GSN GON NIQ GIN Lk eq_refl ltac:(clear - K0; lia) _ _ AGm C76f C136f C144f).
        - unfold GS.gz_s32, v. destruct (er1 =? WM.EAGAIN_W); lia.
        - intros _. ring. }
       
      assert (IBK3 : comp_ibk (Lof d LBL) g m m3).
      { intros b5 sv5 k5 a E5 L5 H5.
        assert (NP : ~ (p <= a < p + 248))
          by (intros Hp; exact (comp_notin_state m _ p g a REP Hp b5 sv5 k5 E5 L5 H5)).
        exact (AGm a (comp_xown_fp m _ p g REP b5 k5 a (GSP.in_owned_in g b5 sv5 E5) L5 H5) ltac:(clear - NP; lia)
                 ltac:(clear - NP; lia)). }
      eapply (comp_err_tail false WM.ZW_ERRNO (StrError.strerror_m er1) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc
                fc m st d LB LBL lo B p g _ ef j m3 d2 F b0 _ _ _ _ _ _ _ _ _ (wz 0));
        [exact PRE| exact WH| clear - PB; lia| clear - PB; lia| intros HE; vm_compute in HE; discriminate HE|
         unfold GS.gz_s32, WM.ZW_ERRNO; clear; lia| vm_compute; reflexivity| |
         intros b5 s5' E5; rewrite GON in E5; discriminate E5| | | | exact RP3| exact DS2| exact DC2| exact DA2| exact DB2|
         exact FR3| exact ST3| exact MI3| exact REP3|
         intros FBL; exact (comp_err_msg st m m3 LB LBL (Z_to_bv 64 (bv_unsigned sp - 96)) tp _ p _ b0 er1 HR MI3 REP3 FBL
                              B1 B2 BA)| exact IBK3].
      +  
        unfold gz_samexo. cbn [GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again GS.gz_mode GS.gz_have GS.gz_size
          GS.gz_in GS.gz_msg GS.gz_err GS.gz_blks GS.gz_self]. repeat split; reflexivity.
      +  
        apply comp_err_res.
        * intros HE; vm_compute in HE; discriminate HE.
        * split; [exact (wokc_dir_step g q k0 v (proj1 WK) SZ NIQ ltac:(clear - K0; lia) V01)| exact WX].
        * intros (_ & _ & _ & (WKs & _) & _). destruct WKs as (WKs & WXs).
          split; [exact (wok_dir_step g q k0 v WKs SZ NIQ ltac:(clear - K0; lia) V01)| exact WXs].
        * cbn [GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again GS.gz_avail_in]. clear - K0; lia.
      + intros q2 _ _. exists (q + k0). reflexivity.
      + intros _. exists bi, bsi, k. split; [exact GIN|]. split; [exact Lk|].
        cbn [GSP.gz_ptr_val GSP.c8 GS.gz_next_in GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again].
        replace (blk_addr k + (q + k0)) with (blk_addr k + q + k0) by ring. exact C136f.
  Qed.

  

  Lemma comp_path_dirOK_c :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (flush : Z) (ext : list Z) (lo B q : Z) (gf : GS.gzst) (ef : list Z) (gh' : ZH.zgS),
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc lo B ->
      GS.gz_size g <> 0 -> GS.gz_direct g <> 0 -> GS.gz_avail_in g <> 0 -> GS.gz_next_in g = GS.GpBuf q ->
      WM.wr_direct (ZH.hooksS ZHooksD.G0) (S (Z.to_nat (GS.gz_avail_in g))) g ext (ghost_of d)
        = Prog.MRet ((true, gf, ef), gh') ->
      FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> FR.wmono DI.psegsS m m1 -> mem_inv DI.psegsS m1 ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      implM DI.psegsS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR rx (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6
                 r7 r8 r9 s10 s11 t3 t4 t5 t6)
            F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9
           t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush ext lo B q gf ef gh' WH PRE SZ DR AVN NIQ WD MU1 WM1 MI1 ST1 FR1.
    destruct (wr_direct_mret (S (Z.to_nat (GS.gz_avail_in g))) g ext (ghost_of d)) as (ok2 & g2 & e2 & gh2 & WD2 & LG).
    rewrite WD in WD2. injection WD2 as <- <- <- <-.
    unfold GW.gz_comp_z.
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free DI.psegsS _ ZHooksD.G0 _ d (0, gf, ef) gh').
    { unfold WM.gz_comp_x.
      destruct (Z.eqb_spec (GS.gz_size g) 0) as [E|_]; [contradiction|].
      cbn -[WM.wr_direct WM.gz_comp_tail ZH.hooksS ZH.gs0].
      destruct (Z.eqb_spec (GS.gz_direct g) 0) as [E|_]; [contradiction|].
      cbn -[WM.wr_direct WM.gz_comp_tail ZH.hooksS ZH.gs0].
      unfold ZIface.sbind. cbv beta. change (ZH.gs0 d) with (ghost_of d). rewrite WD. reflexivity. }
    { exact LG. }
     
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    destruct (comp_fields m _ p g REP) as (C40 & C64 & C144 & RG).
    pose proof WK as ((MDW & W2 & W8 & DIR & _ & _ & _ & _ & S0 & SN) & WX).
    destruct (SN SZ) as (SZW & (bi & bsi & GIN & LBI & BLI) & NIC & DR1C & _).
    assert (DR1 : GS.gz_direct g = 1) by (destruct DIR as [H|H]; [contradiction| exact H]).
    clear DIR.
    destruct (DR1C DR1) as (GON & GSN).
    destruct NIC as [(a' & Ha')|[(AV0 & _)|(q' & NIQ' & Q0 & AVP & QB)]];
      [rewrite NIQ in Ha'; discriminate Ha'| contradiction|].
    rewrite NIQ in NIQ'. injection NIQ' as <-.
    destruct (NI SZ) as (b & s & k & Ein & Lk & C136).
    rewrite GIN in Ein. injection Ein as <- <-.
    rewrite NIQ in C136. cbn [GSP.gz_ptr_val GSP.c8] in C136.
    pose proof REP as (pa & ma & iaw & oa & nx & stw & jk & hw & efw & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & BS & CL & _ & _ & _ & _ & _ & (Hpb & Hpc & Hmsg & Hbuf & Hs) & _ & _ & APT).
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 5 CL ltac:(cbn; lia)) as C28.
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 14 CL ltac:(cbn; lia)) as C76.
    cbn [GSP.gz_cells firstn nth cells_size csize GSP.c4 GSP.c8] in C28, C76. cbn [Nat.add] in C28, C76.
    assert (BU : GSP.gz_bufs g = true) by (unfold GSP.gz_bufs; rewrite (proj2 (Z.eqb_neq _ _) SZ); reflexivity).
    destruct (Hbuf BU) as (BI & _).
    assert (ILV : GS.gz_in_live g = (q, q + GS.gz_avail_in g)).
    { unfold GS.gz_in_live. rewrite NIQ.
      replace (GS.gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; exact AVN). reflexivity. }
    rewrite ILV, GIN in BI. cbn [fst snd] in BI.
    destruct BI as ((k' & Lk' & HA' & Hn') & Hlh & Hh & j1 & j2 & CINa).
    rewrite Lk in Lk'. injection Lk' as <-. subst iaw.
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    apply (cd_lower _ _ _ CD_GE) in LOD.
    assert (IBB : In bi (GS.gz_blks g)).
    { pose proof (GSP.in_owned_in g bi bsi GIN) as H. unfold GSP.gz_owned in H.
      destruct (GS.gz_blks g); [destruct H| right; exact H]. }
    destruct (proj1 (proj2 HIN) bi IBB) as (kk & Lkk & Ikk).
    rewrite Lk in Lkk. injection Lkk as <-.
    assert (IKL : In k (LB ++ LBL)) by (apply in_or_app; right; exact Ikk).
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR IKL) as (KA0 & KS0 & KAB).
    pose proof (GZ_RHEAP_POS st (LB ++ LBL) m k HR IKL) as KPOS.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    destruct (KIT.gzk_cells_split DI.psegsS m (blk_addr k) [CB (Z.to_nat q) j1] _ _ CINa) as (_ & CMID & _).
    cbn [cells_size csize] in CMID. rewrite Nat.add_0_r, Z2Nat.id in CMID by (clear - Q0; lia).
    replace (q + GS.gz_avail_in g - q) with (GS.gz_avail_in g) in CMID by ring.
    pose proof (rw_cells_bytes_at _ _ _ _ CMID) as BAm. cbn [cells_bytes cbytes app] in BAm. rewrite app_nil_r in BAm.
    assert (SRCE : WM.in_src g ext = GS.gz_slice bsi q (q + GS.gz_avail_in g)).
    { unfold WM.in_src, WM.zfirst, WM.zskip, GS.gz_slice. rewrite NIQ, GIN. cbn [WM.buf_bytes].
      replace (q + GS.gz_avail_in g - q) with (GS.gz_avail_in g) by ring. reflexivity. }
    assert (LBS : length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g)).
    { rewrite SRCE. unfold GS.gz_slice. rewrite length_firstn, length_skipn. clear - Hh Q0 AVP. lia. }
    assert (BYT : Forall (fun b => 0 <= b < 256) (WM.in_src g ext)).
    { rewrite SRCE. unfold GS.gz_slice. apply forall_firstn_keep, forall_skipn_keep. exact BLI. }
     
    assert (KP := comp_frame_keep m m1 (bv_unsigned sp) lo HATOP ltac:(clear - LOD; lia) MU1).
    assert (KPC : forall A cs, rw_cells DI.psegsS m A cs -> 0 <= A -> A + Z.of_nat (cells_size cs) <= ATOP ->
                    rw_cells DI.psegsS m1 A cs).
    { intros A cs C H0 H1. apply (GSP.rw_cells_agree DI.psegsS m m1 _ _ C WM1). intros a Ha. apply KP.
      clear - H0 H1 Ha. lia. }
    pose proof (KPC _ _ C64 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C64'.
    pose proof (KPC _ _ C144 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C144'.
    pose proof (KPC _ _ C136 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C136'.
    pose proof (KPC _ _ C28 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C28'.
    pose proof (KPC _ _ C76 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C76'.
    assert (CIN1 : bytes_at DI.psegsS m1 (in_addr (blk_addr k) g) (map (Z_to_bv 8) (WM.in_src g ext))).
    { unfold in_addr. rewrite NIQ, SRCE. apply (bytes_at_agree DI.psegsS m m1 _ _ BAm). intros a Ha.
      rewrite length_map in Ha. unfold GS.gz_slice in Ha. rewrite length_firstn, length_skipn in Ha.
      apply KP. clear - Ha KA0 KAB Hh Hn' Q0 AVP. lia. }
    rewrite DR1 in C64'.
    apply evt_wz_tp.
    apply (CW.comp_dirA1 _ p 1 (GS.gz_avail_in g) (bv_unsigned tp) (wz (blk_addr k + q)) m1 F fc);
      [clear - PB; lia| clear - PB HAH; lia| clear; lia| clear; lia|
       clear - AVP QB W8 Q0 SZW; lia| exact AVN|
       clear - TPR TPRg; lia| exact C64'| exact C144'| exact C136'|].
    apply evt_unwz_tp.
    pose proof (KIT.gzk_inv_init DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                  CD CT 96 m st d LB LBL ra sp tp fc lo B m1
                  ltac:(pose proof CD_GE; lia) PRE) as INIT.
    assert (STF1 : stk DI.psegsS m1 lo (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells DI.psegsS m1 _ _ FR1) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK by lia.
      exact (FR.stk_merge DI.psegsS m1 lo (bv_unsigned sp + -96) (bv_unsigned sp) ST1 SK ltac:(lia)). }
    replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) in MU1 by lia.
    specialize (INIT MU1 WM1 MI1 STF1).
    replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) in MU1 by lia.
    set (X := GSP.gzfp (Lof d LBL) p g).
    assert (RP1 : cpost sp tp LB LBL X lo m st d m1 LBL fc B).
    { apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun _ => False) X lo m st d m1 LBL fc B INIT). intros x []. }
    assert (XIN : forall a, X a -> GC.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (comp_gzfp_listed_r m _ LB LBL p g a REP HIN Ha)).
    assert (XSB : forall a, p <= a < p + 248 -> X a) by (intros a Ha; left; exact Ha).
    destruct RG as (_ & _ & _ & RFD & _).
    replace (blk_addr k + q) with (in_addr (blk_addr k) g) by (unfold in_addr; rewrite NIQ; reflexivity).
    eapply (comp_dloop (S (Z.to_nat (GS.gz_avail_in g))) _ ra sp gp tp fc m st d LB LBL lo B X p (blk_addr k) (GS.gz_fd g)
              [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] F ext g m1 d
              (wz (GS.gz_again g)));
      [exact PRE| exact XIN| exact XSB| clear - PB; lia| clear - PB; lia| exact RFD| reflexivity| reflexivity|
       rewrite NIQ; exact Q0| unfold in_addr; rewrite NIQ; clear - KPOS Q0; lia| | | | clear - AVP QB W8 Q0 SZW; lia|
       clear; lia| exact LBS| exact BYT| exact RP1|
       reflexivity| reflexivity| reflexivity| symmetry; exact (ZK.zexit_gs0 d)| exact FR1| exact ST1|
       unfold in_addr; rewrite NIQ; exact C136'| exact C144'| exact C28'| exact C76'| exact CIN1| | ].
    - intros a Ha. unfold in_addr in Ha. rewrite NIQ in Ha. rewrite HTP.
      apply (GZ_HEAP_APART_XSYS st (LB ++ LBL) m a HR). exists k. split; [exact IKL|].
      clear - Ha Hh Hn' Q0 AVP. lia.
    - unfold in_addr. rewrite NIQ. left. clear - KAB HATOP Hh Hn' Q0 AVP. lia.
    - unfold in_addr. rewrite NIQ. pose proof (APT bi k (GSP.in_owned_in g bi bsi GIN) Lk) as KAP.
      destruct KAP as [H|H]; [left| right]; clear - H Hh Hn' Q0 AVP; lia.
    -  
      intros gh2 m3 d3 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 EQ GH DKE3 RP3 DS3 DC3 DA3 FR3 ST3 MI3
             WMK3 C136f C144f C76f AG3.
      rewrite WD in EQ. injection EQ as EG EE EH.
      eapply (CW.comp_epi _ (bv_unsigned sp) lo j); [exact MI3| exact ST3| clear - LOD; lia| exact FR3|].
      intros STF. rewrite wz_unsigned.
      apply evt_done.
      assert (DD : ZK.zexit gh' d = d3) by (rewrite EH, GH; symmetry; exact DKE3).
      rewrite <- DD in RP3.
      rewrite EG, NIQ. cbn [WM.ptr_add].
      replace (GS.gz_avail_in g - GS.gz_avail_in g) with 0 by ring.
      unfold in_addr in C136f. rewrite NIQ in C136f.
      assert (WMm3 : FR.wmono DI.psegsS m m3) by exact (FR.wmono_trans DI.psegsS _ _ _ WM1 WMK3).
      assert (AGm : forall a, GSP.gzfp (Lof d LBL) p g a -> ~ (p + 76 <= a < p + 80) -> ~ (p + 136 <= a < p + 148) ->
                      m3 (wa a) = m (wa a)).
      { intros a Ha H76 H136.
        pose proof (comp_gzfp_below_r st m _ LB LBL p g a HR REP HIN Ha) as Hb.
        rewrite (AG3 a ltac:(clear - Hb HAH; lia) (XIN a Ha) H76 H136). exact (KP a Hb). }
      assert (REP3 : GSP.gzrep DI.psegsS gz_defrep gz_infrep m3 (Lof d LBL) p
                       (GS.gz_set_avail_in 0 (GS.gz_set_next_in (GS.GpBuf (q + GS.gz_avail_in g)) (GS.gz_set_again 0 g))))
        by exact (comp_gzrep_dirdone m m3 (Lof d LBL) p (blk_addr k + q + GS.gz_avail_in g)
                    (GS.GpBuf (q + GS.gz_avail_in g)) g REP WMm3 GSN GON AGm C76f C136f C144f).
      assert (CELL : GS.gz_size (GS.gz_set_avail_in 0 (GS.gz_set_next_in (GS.GpBuf (q + GS.gz_avail_in g))
                       (GS.gz_set_again 0 g))) <> 0 ->
                exists b s k0, GS.gz_in (GS.gz_set_avail_in 0 (GS.gz_set_next_in (GS.GpBuf (q + GS.gz_avail_in g))
                                 (GS.gz_set_again 0 g))) = Some (b, s)
                  /\ Lof d LBL b = Some k0
                  /\ rw_cells DI.psegsS m3 (p + 136) [GSP.c8 (GSP.gz_ptr_val (blk_addr k0) (GS.gz_next_in
                       (GS.gz_set_avail_in 0 (GS.gz_set_next_in (GS.GpBuf (q + GS.gz_avail_in g)) (GS.gz_set_again 0 g)))))]).
      { intros _. exists bi, bsi, k. split; [exact GIN|]. split; [exact Lk|].
        cbn [GSP.gz_ptr_val GSP.c8 GS.gz_next_in GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again].
        replace (blk_addr k + (q + GS.gz_avail_in g)) with (blk_addr k + q + GS.gz_avail_in g) by ring. exact C136f. }
      unfold comp_c_post5, GW.gz_w_post.
      do 14 eexists. exists F, fc, m3, LBL.
      split; [reflexivity|].
      split; [exact RP3|].
      split; [intros x e H; left; exact H|].
      split; [intros x e k0 H1 H2 H3; exact (BMAP_IN _ _ _ _ H3)|].
      split.
      { split; [exact MDW|]. split; [exact REP3|]. split; [exact HV|]. split; [| exact HIN].
        split; [split; [exact (wokc_dirdone g q (proj1 WK) SZ NIQ ltac:(clear - AVP; lia))| exact WX]| exact CELL]. }
      split; [split; intros b0 s0' E0; exists s0'; split; [exact E0| reflexivity| exact E0| reflexivity]|].
      split.
      { intros (_ & _ & _ & (WKs & _) & _).
        split; [exact MDW|]. split; [exact REP3|]. split; [exact HV|]. split; [| exact HIN].
        split; [exact (wok_dirdone g q WKs NIQ Q0 ltac:(clear - AVP; lia) QB)| exact CELL]. }
      split; [cbn [GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again GS.gz_avail_in]; clear - AVP; lia|].
      split; [intros q2 _ _; exists (q + GS.gz_avail_in g); reflexivity|].
       
      intros b5 sv5 k5 a E5 L5 H5.
      assert (NP : ~ (p <= a < p + 248))
        by (intros Hp; exact (comp_notin_state m _ p g a REP Hp b5 sv5 k5 E5 L5 H5)).
      exact (AGm a (comp_xown_fp m _ p g REP b5 k5 a (GSP.in_owned_in g b5 sv5 E5) L5 H5) ltac:(clear - NP; lia)
               ltac:(clear - NP; lia)).
    -  
      intros k0 r gh2 m2 d2 y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 K0 EQ.
      rewrite WD in EQ. discriminate EQ.
  Qed.

  

  Hypothesis GZ_RCLIENT_IMG : forall (LB : list block) (sp a : Z), rclientS LB sp a ->
    sp <= a \/ (AP.img_lo < a < AP.img_hi) \/ GC.gz_in_blks LB a.

   
  Lemma comp_client_run : forall (st : PState) (LBr LBs : list block) (m : mem) (SP a n : Z),
    RHEAP st LBr m -> (forall k', In k' LBs -> In k' LBr) -> (forall x, a <= x < a + n -> rclientS LBs SP x) -> 0 < n ->
    ATOP < SP -> SP <= a \/ a + n <= ATOP.
  Proof.
    intros st LBr LBs m SP a n RH SUB CL Hn HS.
    destruct (Z_le_gt_dec SP a) as [H|H]; [left; exact H| right].
    destruct (Z_le_gt_dec (a + n) ATOP) as [H'|H']; [exact H'| exfalso].
    pose proof (@ATOP_lo rc) as HA0.
    assert (AB : a < ATOP).
    { destruct (GZ_RCLIENT_IMG LBs SP a (CL a ltac:(lia))) as [Hs|[Hi|(k & Ik & Hk)]]; [lia| lia|].
      destruct (GZ_RHEAP_BELOW st LBr m k RH (SUB k Ik)) as (_ & _ & KB). lia. }
    assert (HAT : a <= ATOP < a + n) by lia.
    destruct (GZ_RCLIENT_IMG LBs SP ATOP (CL ATOP HAT)) as [Hs|[Hi|(k & Ik & Hk)]]; [lia| lia|].
    destruct (GZ_RHEAP_BELOW st LBr m k RH (SUB k Ik)) as (_ & _ & KB). lia.
  Qed.

End GzCompPaths.
