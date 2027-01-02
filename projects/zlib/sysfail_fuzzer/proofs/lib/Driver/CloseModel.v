(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzCloseM GzCloseRunS GzCloseRunNoWfPf
  GzipCloseOutcome GzipCloseReplay ZHooksS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).

Inductive routine := Generic | Reader | Writer.
Definition number k : N := match k with Generic=>0 | Reader=>1 | Writer=>2 end.
Definition closes k tag := match k with Generic=>true | Reader=>tag=?1 | Writer=>tag=?2 end.
Definition accepts k g := match k with
 | Generic => True | Reader => GzStateS.gz_mode g=GzStateS.GZ_READ | Writer => GzStateS.gz_mode g=GzStateS.GZ_WRITE end.

Lemma selects G k (g:GzStateS.gzst) : accepts k g ->
 (fun hk:ZHooksS.gzhooks G => GzCloseM.gzclose_m hk g) =
 match k with
 | Generic => fun hk => GzCloseM.gzclose_m hk g
 | Reader => fun hk => GzCloseM.gzclose_r_m hk g
 | Writer => fun hk => GzCloseM.gzclose_w_m hk g end.
Proof.
 destruct k;cbn [accepts];intros h;[reflexivity| |];unfold GzCloseM.gzclose_m;rewrite h;reflexivity.
Qed.

Lemma after_clear gh (d:DS) i ps :
 hclr i (GzipCloseOutcome.after gh d ps) = GzipCloseOutcome.after gh (hclr i d) ps.
Proof. destruct gh,d;reflexivity. Qed.

Lemma run (d:DS) i g :
 dinv d -> GzCloseRunS.gzclose_ok g -> GzStateS.gz_s32 (GzStateS.gz_err g) -> ZtInvU.ztinv d ->
 (forall b, In b (GzStateS.gz_blks g) -> In b (map fst (d_blocks d))) ->
 d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S < 2^31 ->
 exists a gh, GzCloseM.gzclose_m (ZHooksS.hooksS ZHooksD.G0) g (ZHooksS.gs0 d)=Prog.MRet (a,gh) /\
 -2^31<=a<2^31 /\ forall ps, length ps=GzipCloseOutcome.Facts.nZA (ZHooksS.gs_log gh) ->
 let d':=GzipCloseOutcome.after gh d ps in
 d_blocks d'=LibBlkMapA.bremsA (GzStateS.gz_blks g) (d_blocks d) /\
 0<=d_alloc_n d'<2^31 /\ ZtInvU.ztinv (hclr i d') /\ kill_frame_gz (hclr i d) (hclr i d').
Proof.
 intros di ok old_range zt own ticks.
 destruct (GzipCloseOutcome.run d i g di ok zt own ticks) as (a & gh & done & shape).
 change (GzCloseM.gzclose_m (ZHooksS.hooksS ZHooksD.G0) g (ZHooksS.gs0 d)=Prog.MRet (a,gh)) in done.
 exists a,gh. split;[exact done|]. split.
 - destruct (GzCloseRunNoWfPf.gzclose_run_nowf_s32_pf g ok (ZHooksS.gs0 d) eq_refl)
     as (r & gh' & eq & _ & _ & _ & _ & _ & _ & _ & _ & range).
   rewrite done in eq;injection eq as <- <-;exact (range old_range).
 - intros ps len. cbv zeta. rewrite after_clear. apply (shape ps len).
Qed.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
Lemma released_frame (d dx:DS) i : d_pc d<=d_fe d -> kill_frame_gz (hclr i d) (hclr i dx) ->
 ArmKitPA.mfSA GzCloseM.GZCLOSE_TICKS_S d (hclr i dx) /\ d_out_bytes dx=d_out_bytes d.
Proof.
 intros PC [E _ T]. split.
 - rewrite E. constructor;cbn;try reflexivity;try (exists nil;reflexivity);unfold GzCloseM.GZCLOSE_TICKS_S in *;cbn in T;try lia.
   all:exact T.
 - exact (f_equal d_out_bytes E).
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCloseArmS.
Lemma closes_model k t : GzCloseArmS.gzc_closes (number k) t=closes k t.
Proof. destruct k;unfold number,closes,GzCloseArmS.gzc_closes,DslZlibS.GZ_R,DslZlibS.GZ_W;cbn;destruct (t=?1),(t=?2);reflexivity. Qed.

Lemma matching k g tag :
 ((GzStateS.gz_mode g=GzStateS.GZ_READ /\ tag=DslZlibS.GZ_R) \/
  (GzStateS.gz_mode g=GzStateS.GZ_WRITE /\ tag=DslZlibS.GZ_W)) ->
 if closes k tag then accepts k g else
 match k with Generic=>False | Reader=>GzStateS.gz_mode g=GzStateS.GZ_WRITE | Writer=>GzStateS.gz_mode g=GzStateS.GZ_READ end.
Proof. intros [[M ->]|[M ->]];destruct k;try exact I;exact M. Qed.
