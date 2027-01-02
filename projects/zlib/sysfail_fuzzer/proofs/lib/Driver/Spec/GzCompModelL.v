(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate GzCompModelL to the zlib scripted driver library. *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP ZliftSKitP.
Import ListNotations.
Open Scope Z_scope.

Module GSP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.
Module GS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.
Module WM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWrite_m.
Module ZH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.
Module ZK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZliftSKitP.
Module WR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
Module FR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.
Module LM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunCPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunPf GzWritePf GzRunS GzWokC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRdiSymLoU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz Deflate Api14 GzHeader RefDeflateRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvDef GzDinvFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
Module MIP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.
Module CRC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunCPf.
Module DRA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.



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
     if r <? 0 then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((false, GS.gz_set_again 0 g, ext), gh1)
     else let '(g2, ext2) := WM.in_adv (GS.gz_set_again 0 g) ext r in
          WM.wr_direct (ZH.hooksS ZHooksD.G0) f g2 ext2 gh1).
Proof.
  intros f g ext gh Hav. cbn [WM.wr_direct].
  replace (GS.gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hav).
  unfold WM.write0. cbn -[WM.in_adv WM.wr_direct WM.in_src WM.zfirst SysState.sys_write Prelim.zlength].
  unfold ZH.sys_step. cbn -[WM.in_adv WM.wr_direct WM.in_src WM.zfirst SysState.sys_write Prelim.zlength].
  destruct (SysState.sys_write (ZH.gs_sys gh) 0 _ _ _ _) as [[r e'] s'].
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.mbind fst snd ZIface.sret ZIface.sbind]. unfold ZH.gs_with. cbn [ZH.gs_tick ZH.gs_log ZH.gs_sched32 ZH.gs_cfg].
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
     if r <? 0 then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((false, GS.gz_set_again 0 g), gh1)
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
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.mbind fst snd ZIface.sret ZIface.sbind]. unfold ZH.gs_with. cbn [ZH.gs_tick ZH.gs_log ZH.gs_sched32 ZH.gs_cfg].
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
  : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.M ((WM.cout * GS.gzst * list Z) * ZH.zgS) :=
  let '(g3, ext3, rc, made) := WM.defl_step (comp_g2 g) ext fl in
  if rc =? WM.ZW_STREAM_ERROR then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((WM.CoCorrupt, g3, ext3), gh)
  else if made =? 0 then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((WM.CoOk, g3, ext3), gh)
  else WM.dloop (ZH.hooksS ZHooksD.G0) f g3 ext3 fl rc gh.
Lemma dloop_nowr : forall (f : nat) (g : GS.gzst) (ext : list Z) (fl rt : Z) (gh : ZH.zgS),
  dl_need g fl rt = false -> WM.dloop (ZH.hooksS ZHooksD.G0) (S f) g ext fl rt gh = dl_defl f g ext fl gh.
Proof.
  intros f g ext fl rt gh N. unfold dl_need in N. cbn [WM.dloop]. rewrite N.
  unfold dl_defl, comp_g2, ZIface.sbind, ZIface.sret. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.mbind fst snd negb].
  match goal with |- context [WM.defl_step ?h ext fl] => destruct (WM.defl_step h ext fl) as [[[g3 e3] rc] made] end.
  destruct (rc =? WM.ZW_STREAM_ERROR); [reflexivity|]. destruct (made =? 0); reflexivity.
Qed.
Lemma dloop_wr : forall (f : nat) (g : GS.gzst) (ext : list Z) (fl rt : Z) (gh : ZH.zgS) (ok : bool) (g1 : GS.gzst)
    (gh1 : ZH.zgS),
  dl_need g fl rt = true ->
  WM.wr_out (ZH.hooksS ZHooksD.G0) (S (Z.to_nat (wno g - wnx g))) g gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((ok, g1), gh1) ->
  WM.dloop (ZH.hooksS ZHooksD.G0) (S f) g ext fl rt gh =
  (if ok then dl_defl f g1 ext fl gh1 else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((WM.CoWrite rt, g1, ext), gh1)).
Proof.
  intros f g ext fl rt gh ok g1 gh1 N W. unfold dl_need in N. unfold wno, wnx in W. cbn [WM.dloop]. rewrite N.
  unfold ZIface.sbind. cbv beta iota. rewrite W. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.mbind fst snd].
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
  wno g <= wnx g -> WM.wr_out (ZH.hooksS ZHooksD.G0) (S f) g gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((true, g), gh).
Proof.
  intros f g gh Hle. unfold wnx, wno in Hle. cbn [WM.wr_out].
  replace (GS.gz_next g <? WM.ptr_off (GS.gz_next_out g)) with false by (symmetry; apply Z.ltb_ge; exact Hle).
  reflexivity.
Qed.

 
Lemma wr_out_mret : forall (f : nat) (g : GS.gzst) (gh : ZH.zgS),
  exists ok g' gh', WM.wr_out (ZH.hooksS ZHooksD.G0) f g gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((ok, g'), gh') /\ ZH.gs_log gh' = ZH.gs_log gh.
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
  exists r gh', WM.dloop (ZH.hooksS ZHooksD.G0) f g ext fl rt gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (r, gh') /\ ZH.gs_log gh' = ZH.gs_log gh.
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
  WM.wr_out (ZH.hooksS ZHooksD.G0) f g gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((ok, g'), gh') ->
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
  WM.dloop (ZH.hooksS ZHooksD.G0) f g ext fl rt gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (r, gh') ->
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
  WM.wr_out (ZH.hooksS ZHooksD.G0) f g gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((ok, g'), gh') -> gz_keep7 g g'.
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
  WM.dloop (ZH.hooksS ZHooksD.G0) f g ext fl rt gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((co, g', e'), gh') -> gz_keep7 g g'.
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

 
#[local] Abbreviation in_addr ia g :=
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_ptr_val ia (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_next_in g)).

 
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
  intros ia g ext r Hq Hr Hl. unfold WM.in_adv, WM.in_src, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_ptr_val in *.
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
  WM.wr_direct (ZH.hooksS ZHooksD.G0) f g ext gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((ok, g', e'), gh') ->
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
  WM.wr_out (ZH.hooksS ZHooksD.G0) f g gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((ok, g'), gh') -> ok = false -> -2^31 <= ZH.gs_errno gh' < 2^31.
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
  WM.dloop (ZH.hooksS ZHooksD.G0) f g ext fl rt gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((WM.CoWrite rt', g', e'), gh') ->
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
  forall gh, exists a gh', m (ZH.hooksS ZHooksD.G0) gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh')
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
 
Lemma gzc_mbind_ret_inv : forall {A B : Type} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.M A) (f : A -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.M B) (b : B),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.mbind m f = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet b -> exists a, m = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet a /\ f a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet b.
Proof.
  intros A B m f b E. destruct m; cbn in E; try discriminate.
  eexists; split; [reflexivity| exact E].
Qed.
Lemma gz_error_h_result : forall (g1 : GS.gzst) (err : Z) (msg : option (list Z)) (gh : ZH.zgS) (a : GS.gzst)
    (gh' : ZH.zgS),
  GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) g1 err msg gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') ->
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
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((false, gf, ef), gh1) ->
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
  WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g)) (comp_g0 g) ext flush 0 (ZH.gs0 d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((WM.CoOk, gf, ef), gh1) ->
  WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g ext flush (ZH.gs0 d)
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((0, if flush =? WM.ZW_FINISH then GS.gz_set_reset 1 gf else gf, ef), gh1).
Proof.
  intros g ext flush d gf ef gh1 SZ DR FN RS DL.
  unfold WM.gz_comp_x.
  destruct (Z.eqb_spec (GS.gz_size g) 0) as [E|_]; [contradiction|].
  cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS ZH.gs0 GzErrorS.gz_error_h WM.werr].
  rewrite DR, FN. cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS ZH.gs0 GzErrorS.gz_error_h WM.werr].
  unfold WM.gz_comp_tail. rewrite RS. cbn -[WM.dloop ZH.hooksS ZH.gs0 GzErrorS.gz_error_h].
  try (unfold ZIface.sbind at 1). cbv beta.
  match goal with |- context [WM.dloop ?h ?n ?g1 ?e ?f ?r ?s] =>
    replace (WM.dloop h n g1 e f r s) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((WM.CoOk, gf, ef), gh1)) by (symmetry; exact DL) end.
  reflexivity.
Qed.



Lemma comp_x_deflcor : forall (g : GS.gzst) (ext : list Z) (flush : Z) (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj)
    (gf : GS.gzst) (ef : list Z) (gh1 : ZH.zgS),
  GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g = 0 ->
  negb (GS.gz_reset g =? 0) && (GS.gz_avail_in g =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
  WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g)) (comp_g0 g) ext flush 0 (ZH.gs0 d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((WM.CoCorrupt, gf, ef), gh1) ->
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
    replace (WM.dloop h n g1 e f r s) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((WM.CoCorrupt, gf, ef), gh1)) by (symmetry; exact DL) end.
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
  WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g)) (comp_g0 g) ext flush 0 (ZH.gs0 d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((WM.CoWrite rt, gf, ef), gh1) ->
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
    replace (WM.dloop h n g1 e f r s) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((WM.CoWrite rt, gf, ef), gh1)) by (symmetry; exact DL) end.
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
  WM.wr_out (ZH.hooksS ZHooksD.G0) f g gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((ok, g'), gh') -> ZH.gs_tick gh' = ZH.gs_tick gh.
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
  WM.dloop (ZH.hooksS ZHooksD.G0) f g ext fl rt gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (r, gh') -> ZH.gs_tick gh' = ZH.gs_tick gh.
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
  WM.wr_out (ZH.hooksS ZHooksD.G0) f g gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((ok, g'), gh') -> GS.gz_finish g' = GS.gz_finish g.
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
  WM.dloop (ZH.hooksS ZHooksD.G0) f g ext fl rt gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((co, g', e'), gh') -> GS.gz_finish g' = GS.gz_finish g.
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
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((r, G, e), gh') -> r = -1.
Proof.
  intros g1 err msg ef gh r G e gh' E. unfold ZIface.sbind in E.
  apply gzc_mbind_ret_inv in E. destruct E as ([a gh2] & _ & E). cbn [fst snd] in E.
  unfold ZIface.sret in E. injection E as <- _ _ _. reflexivity.
Qed.


Lemma nest_ok : forall (g : GS.gzst) (d : DS) (r : Z) (G : GS.gzst) (e : list Z) (gh' : ZH.zgS),
  GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g = 0 ->
  WM.gz_comp_tail (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g []
    WM.ZW_FINISH (ZH.gs0 d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((r, G, e), gh') -> r <> -1 ->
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
      WM.ZW_FINISH gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((r, G, e), gh')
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
               WM.ZW_FINISH gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a2, gh2) /\ WR.gz_wokw (snd (fst a2))).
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

 
Lemma cormsg_len38 : length WM.MSG_CORRUPT = 38%nat.
Proof. reflexivity. Qed.
Lemma cormsg_chars : Forall (fun c => 0 < c < 256) WM.MSG_CORRUPT.
Proof.
  assert (H : forallb (fun c => (0 <? c) && (c <? 256)) WM.MSG_CORRUPT = true) by (vm_compute; reflexivity).
  apply Forall_forall. intros c Hc. pose proof (proj1 (forallb_forall _ _) H c Hc) as Hc'.
  apply andb_prop in Hc' as [H1 H2]. apply Z.ltb_lt in H1. apply Z.ltb_lt in H2. lia.
Qed.
Lemma zliftS_ext_gs0 : forall {A : Type} (m m' : ZH.gzhooks ZH.zgS -> ZIface.SM ZH.zgS A) (d : DS),
  m (ZH.hooksS ZHooksD.G0) (ZH.gs0 d) = m' (ZH.hooksS ZHooksD.G0) (ZH.gs0 d) ->
  ZH.zliftS raw_malloc raw_free ZHooksD.G0 m d = ZH.zliftS raw_malloc raw_free ZHooksD.G0 m' d.
Proof. intros A m m' d E. rewrite !(ZK.zliftS_gs0 raw_malloc raw_free). rewrite E. reflexivity. Qed.

 
#[local] Abbreviation ghost_of d := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 d).

 
Lemma zexit_zexit : forall (g1 g2 : ZH.zgS) (d : DS), ZK.zexit g2 (ZK.zexit g1 d) = ZK.zexit g2 d.
Proof. intros g1 g2 d. destruct d. destruct d_t. reflexivity. Qed.

 
Lemma wr_direct_mret : forall (f : nat) (g : GS.gzst) (ext : list Z) (gh : ZH.zgS),
  exists ok g' e' gh', WM.wr_direct (ZH.hooksS ZHooksD.G0) f g ext gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((ok, g', e'), gh')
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

 

Section GzWalkKitCells.
  Variable segs : list Segment.

  Lemma gzk_cells_split : forall (m : mem) (A : Z) (pre : list cell) (c : cell) (post : list cell),
    rw_cells segs m A (pre ++ c :: post) ->
    rw_cells segs m A pre /\ rw_cells segs m (A + Z.of_nat (cells_size pre)) [c]
    /\ rw_cells segs m (A + Z.of_nat (cells_size pre) + Z.of_nat (csize c)) post.
  Proof using.
    intros m A pre c post H.
    apply (proj1 (MIP.rw_cells_app segs m A pre (c :: post))) in H. destruct H as [H1 H2].
    apply (proj1 (MIP.rw_cells_app segs m _ [c] post)) in H2. destruct H2 as [H2 H3].
    cbn [cells_size] in H3. rewrite Nat.add_0_r in H3.
    split; [exact H1|]. split; [exact H2| exact H3].
  Qed.

  Lemma gzk_cells_join : forall (m : mem) (A : Z) (pre : list cell) (c : cell) (post : list cell),
    rw_cells segs m A pre -> rw_cells segs m (A + Z.of_nat (cells_size pre)) [c] ->
    rw_cells segs m (A + Z.of_nat (cells_size pre) + Z.of_nat (csize c)) post ->
    rw_cells segs m A (pre ++ c :: post).
  Proof using.
    intros m A pre c post H1 H2 H3.
    apply (proj2 (MIP.rw_cells_app segs m A pre (c :: post))). split; [exact H1|].
    apply (proj2 (MIP.rw_cells_app segs m _ [c] post)). split; [exact H2|].
    cbn [cells_size]. rewrite Nat.add_0_r. exact H3.
  Qed.

   
  Lemma gzk_cells_nth : forall (m : mem) (A : Z) (cs : list cell) (k : nat),
    rw_cells segs m A cs -> (k < length cs)%nat ->
    rw_cells segs m (A + Z.of_nat (cells_size (firstn k cs))) [nth k cs (CB 0 [])].
  Proof using.
    intros m A cs k H Hk.
    assert (E : cs = firstn k cs ++ nth k cs (CB 0 []) :: skipn (S k) cs).
    { clear H. revert k Hk. induction cs as [|c cs IH]; intros k Hk; [cbn in Hk; exfalso; lia|].
      destruct k as [|k]; [reflexivity|]. cbn [firstn nth skipn app]. f_equal. apply IH. cbn in Hk. lia. }
    rewrite E in H. exact (proj1 (proj2 (gzk_cells_split m A _ _ _ H))).
  Qed.

  

  Lemma gzk_cells_upd : forall (m m' : mem) (A : Z) (pre : list cell) (c c' : cell) (post : list cell),
    rw_cells segs m A (pre ++ c :: post) -> FR.wmono segs m m' ->
    (forall a, ~ (A + Z.of_nat (cells_size pre) <= a < A + Z.of_nat (cells_size pre) + Z.of_nat (csize c)) ->
       m' (wa a) = m (wa a)) ->
    rw_cells segs m' (A + Z.of_nat (cells_size pre)) [c'] -> csize c' = csize c ->
    rw_cells segs m' A (pre ++ c' :: post).
  Proof using.
    intros m m' A pre c c' post H WM AG HC SZ.
    destruct (gzk_cells_split m A pre c post H) as (H1 & _ & H3).
    apply gzk_cells_join; [| exact HC|].
    - apply (GSP.rw_cells_agree segs m m' A pre H1 WM). intros a Ha. apply AG. lia.
    - rewrite SZ. apply (GSP.rw_cells_agree segs m m' _ post H3 WM). intros a Ha. apply AG. lia.
  Qed.
End GzWalkKitCells.

   
  Lemma comp_in_notin_strm : forall g bi si, List.NoDup (GS.gz_blks g) -> GS.gz_in g = Some (bi, si) ->
    ~ In bi (GS.gz_strm_blks (GS.gz_strm g)).
  Proof.
    intros g bi si ND EI H. unfold GS.gz_blks in ND. rewrite EI in ND. cbn [app] in ND.
    apply NoDup_cons_iff in ND. destruct ND as [_ ND]. apply NoDup_cons_iff in ND. destruct ND as [_ ND].
    apply NoDup_cons_iff in ND. destruct ND as [N _].
    apply N. apply in_or_app. right. apply in_or_app. right. exact H.
  Qed.
  Lemma comp_strm_in_blks : forall g x, In x (GS.gz_strm_blks (GS.gz_strm g)) -> In x (GS.gz_blks g).
  Proof. intros g x H. unfold GS.gz_blks. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right.
    apply in_or_app. right. exact H. Qed.
   
  Lemma comp_in_ne_out : forall g bi si b os, List.NoDup (GS.gz_blks g) -> GS.gz_in g = Some (bi, si) ->
    GS.gz_out g = Some (b, os) -> bi <> b.
  Proof.
    intros g bi si b os ND EI EO E. subst b. unfold GS.gz_blks in ND. rewrite EI, EO in ND. cbn [app] in ND.
    apply NoDup_cons_iff in ND. destruct ND as [_ ND]. apply NoDup_cons_iff in ND. destruct ND as [_ ND].
    apply NoDup_cons_iff in ND. destruct ND as [N _]. apply N. left. reflexivity.
  Qed.
   
  Definition comp_cbuf (g : GS.gzst) (ia ni sz : Z) : Prop :=
    forall q0, GS.gz_next_in g = GS.GpBuf q0 -> ni = ia + q0 /\ 0 <= q0 /\ q0 + GS.gz_avail_in g <= sz.
  Lemma comp_owned_blks : forall g b, In b (GSP.gz_owned g) -> In b (GS.gz_blks g).
  Proof. intros g b H. unfold GSP.gz_owned in H. destruct (GS.gz_blks g); [destruct H| right; exact H]. Qed.
   
  Lemma comp_wz_mod : forall x y : Z, x mod 2^64 = y mod 2^64 -> wz x = wz y.
  Proof. intros x y H. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. exact H. Qed.
   
  Lemma comp_in_src_dupd_at : forall g z' ds' o c a ext, GS.gz_next_in g = GS.GpAt a -> 0 <= c <= GS.gz_avail_in g ->
    WM.in_src (comp_dupd g z' ds' o c) (snd (WM.in_adv g ext c)) = skipn (Z.to_nat c) (WM.in_src g ext).
  Proof.
    intros g z' ds' o c a ext NA C. unfold WM.in_src. rewrite comp_dupd_next_in, NA. cbn [WM.ptr_add].
    rewrite comp_dupd_avail_in. unfold WM.in_adv. rewrite NA. cbn [snd]. unfold WM.zfirst, WM.zskip.
    rewrite skipn_firstn_comm. f_equal. lia.
  Qed.
   
  Lemma comp_cbuf_dupd : forall g z' ds' o c ia ni sz, comp_cbuf g ia ni sz -> 0 <= c <= GS.gz_avail_in g ->
    comp_cbuf (comp_dupd g z' ds' o c) ia (ni + c) sz.
  Proof.
    intros g z' ds' o c ia ni sz CB C q0 NQ. rewrite comp_dupd_next_in in NQ. rewrite comp_dupd_avail_in.
    destruct (GS.gz_next_in g) as [q|a] eqn:E; cbn [WM.ptr_add] in NQ; [injection NQ as <-| discriminate NQ].
    destruct (CB q E) as (NIQ & Q0 & QB). lia.
  Qed.



Lemma sys_write_enonneg : forall s e fd src n bn, 0 <= e < 2 ^ 31 ->
  0 <= snd (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sys_write s e fd src n bn)) < 2 ^ 31.
Proof.
  intros s e fd src n bn He. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sys_write.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.tick s OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.K_WRITE) as [en s1]. cbv zeta.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.desc_of s1 fd) as [dd|]; [| cbn; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.EBADF; lia].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst snd];
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.EBADF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.EFAULT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.EINVAL, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.ENOSPC, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.EIO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.EINTR,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.EAGAIN, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.EFBIG in *; lia.
Qed.

Lemma wr_direct_enonneg : forall (f : nat) (g : GS.gzst) (ext : list Z) (gh : ZH.zgS) (ok : bool) (g' : GS.gzst)
    (e' : list Z) (gh' : ZH.zgS),
  WM.wr_direct (ZH.hooksS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0) f g ext gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((ok, g', e'), gh') -> ok = false ->
  0 <= ZH.gs_errno gh' < 2 ^ 31.
Proof.
  induction f as [|f IH]; intros g ext gh ok g' e' gh' E HO.
  - cbn in E. injection E as <- _ _ <-. discriminate HO.
  - destruct (Z.eq_dec (GS.gz_avail_in g) 0) as [Z0|NZ].
    + cbn [WM.wr_direct] in E. rewrite Z0 in E. cbn in E. injection E as <- _ _ <-. discriminate HO.
    + rewrite (wr_direct_step f g ext gh NZ) in E. cbv zeta in E.
      pose proof (sys_write_enonneg (ZH.gs_sys gh) 0 (GS.gz_fd g)
                    (WM.zfirst (Z.min (GS.gz_avail_in g) WM.WMAX) (WM.in_src g ext))
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength (WM.zfirst (Z.min (GS.gz_avail_in g) WM.WMAX) (WM.in_src g ext))) false
                    ltac:(lia)) as ER.
      revert E ER. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sys_write _ _ _ _ _ _) as [[r e1] s1]. intros E ER. cbn [fst snd] in ER.
      revert E. destruct (r <? 0); intros E.
      * injection E as <- _ _ <-. cbn. exact ER.
      * revert E. destruct (WM.in_adv (GS.gz_set_again 0 g) ext r) as [g2 ext2]. intros E.
        exact (IH _ _ _ _ _ _ _ E HO).
Qed.

Lemma wr_out_enonneg : forall (f : nat) (g : GS.gzst) (gh : ZH.zgS) (ok : bool) (g' : GS.gzst) (gh' : ZH.zgS),
  WM.wr_out (ZH.hooksS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0) f g gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((ok, g'), gh') -> ok = false -> 0 <= ZH.gs_errno gh' < 2 ^ 31.
Proof.
  induction f as [|f IH]; intros g gh ok g' gh' E.
  - cbn in E. injection E as <- _ _. intros H; discriminate H.
  - destruct (Z_lt_le_dec (wnx g) (wno g)) as [LT|GE].
    + rewrite (wr_out_step f g gh LT) in E. cbv zeta in E.
      match type of E with context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sys_write ?s ?e ?fd ?src ?n ?bn] =>
        pose proof (sys_write_enonneg s e fd src n bn ltac:(lia)) as ER end.
      revert E ER. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sys_write _ _ _ _ _ _) as [[r e1] s1]. intros E ER. cbn [fst snd] in ER.
      revert E. destruct (r <? 0); intros E.
      * injection E as _ _ <-. intros _. cbn. exact ER.
      * exact (IH _ _ _ _ _ E).
    + rewrite (wr_out_done f g gh GE) in E. injection E as <- _ _. intros H; discriminate H.
Qed.

Lemma dloop_enonneg : forall (f : nat) (g : GS.gzst) (ext : list Z) (fl rt : Z) (gh : ZH.zgS) (rt' : Z) (g' : GS.gzst)
    (e' : list Z) (gh' : ZH.zgS),
  WM.dloop (ZH.hooksS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0) f g ext fl rt gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((WM.CoWrite rt', g', e'), gh') ->
  0 <= ZH.gs_errno gh' < 2 ^ 31.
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
      * cbv iota in E. injection E as _ _ _ <-. exact (wr_out_enonneg _ _ _ _ _ _ W eq_refl).
    + rewrite (dloop_nowr f g ext fl rt gh N) in E. unfold dl_defl in E. revert E.
      destruct (WM.defl_step (comp_g2 g) ext fl) as [[[g3 e3] rc] made]. cbv beta iota. intros E. revert E.
      destruct (rc =? WM.ZW_STREAM_ERROR); intros E; cbv iota in E; [discriminate E|].
      revert E. destruct (made =? 0); intros E; cbv iota in E; [discriminate E|].
      exact (IH _ _ _ _ _ _ _ _ _ E).
Qed.
