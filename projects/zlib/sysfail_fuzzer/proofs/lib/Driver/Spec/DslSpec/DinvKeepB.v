(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Trees DeflateLz Deflate
     DeflateParams InflateState Inflate InflateSync Uncompr ZChecksum GzHeader ZApiMisc DeflateApi2 InflateApi2 DeflateGz InflateHead InfBack.
Import -(notations) ZIface DeflateState Trees DeflateLz Deflate DeflateParams InflateState Inflate InflateSync Uncompr ZChecksum GzHeader ZApiMisc
     DeflateApi2 InflateApi2 DeflateGz InflateHead InfBack.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzCloseRunNoWf.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsFacts12 ZLogCompress ZLogDefInit ZLogUncompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation KILLP := (@z_killS PState bptr zkillD_defP zkillD_infP zkillD_gzP).

 
 
 
Definition WP {A} (j : Z) (m : MDP A) (V : A -> Prop) : Prop :=
  forall k (d0 d1 : DS), W k d0 d1 -> k + j <= ARM_TICKS_MAX -> dT (fun d => d = d1) m (fun a d => V a /\ W (k + j) d0 d).

Lemma stepP : forall {A B} (m : MDP A) (g : A -> MDP B) j k (d0 d1 : DS) (V : A -> Prop) (Q : B -> DS -> Prop),
  WP j m V -> W k d0 d1 -> k + j <= ARM_TICKS_MAX ->
  (forall a d2, V a -> W (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD m g) Q.
Proof.
  intros A B m g j k d0 d1 V Q Hm W1 Hk Hg. eapply dT_bind; [exact (Hm k d0 d1 W1 Hk)|].
  intros a. apply dT_at. intros d [Va W2]. exact (Hg a d Va W2).
Qed.

 
Lemma leafP : forall {A} (a : A) (V : A -> Prop) k k' (d0 d1 : DS), V a -> W k d0 d1 -> k <= k' ->
  dT (fun d => d = d1) (retD a : MDP A) (fun x d => V x /\ W k' d0 d).
Proof. intros A a V k k' d0 d1 Va W1 Hk. apply dT_ret. intros d ->. split; [exact Va| eapply W_mono; [exact W1| exact Hk]]. Qed.

Lemma WP_mono : forall {A} j j' (m : MDP A) (V V' : A -> Prop), WP j m V -> 0 <= j -> j <= j' -> (forall a, V a -> V' a) ->
  WP j' m V'.
Proof.
  intros A j j' m V V' Hm Hj Hj' HV k d0 d1 W1 Hk.
  eapply dT_conseq; [exact (Hm k d0 d1 W1 ltac:(lia))| intros d E; exact E|].
  intros a d [Va W2]. split; [exact (HV a Va)| eapply W_mono; [exact W2| lia]].
Qed.

Lemma WP_bind : forall {A B} (m : MDP A) (g : A -> MDP B) j1 j2 (V : A -> Prop) (U : B -> Prop),
  0 <= j1 -> 0 <= j2 -> WP j1 m V -> (forall a, V a -> WP j2 (g a) U) -> WP (j1 + j2) (bindD m g) U.
Proof.
  intros A B m g j1 j2 V U H1 H2 Hm Hg k d0 d1 W1 Hk.
  eapply (stepP m g j1 k d0 d1 V _ Hm W1 ltac:(lia)). intros a d2 Va W2.
  eapply dT_conseq; [exact (Hg a Va (k + j1) d0 d2 W2 ltac:(lia))| intros d E; exact E|].
  intros b d [Ub W3]. split; [exact Ub| eapply W_mono; [exact W3| lia]].
Qed.

Lemma WP_bindj : forall {A B} (m : MDP A) (g : A -> MDP B) j1 j2 j (V : A -> Prop) (U : B -> Prop),
  0 <= j1 -> 0 <= j2 -> j1 + j2 <= j -> WP j1 m V -> (forall a, V a -> WP j2 (g a) U) -> WP j (bindD m g) U.
Proof.
  intros A B m g j1 j2 j V U H1 H2 H3 Hm Hg.
  eapply WP_mono; [exact (WP_bind m g j1 j2 V U H1 H2 Hm Hg)| lia| exact H3| intros b Ub; exact Ub].
Qed.

Lemma WP_bind0 : forall {A B} (m : MDP A) (g : A -> MDP B) j (V : A -> Prop) (U : B -> Prop),
  0 <= j -> WP 0 m V -> (forall a, V a -> WP j (g a) U) -> WP j (bindD m g) U.
Proof. intros A B m g j V U Hj Hm Hg. exact (WP_bindj m g 0 j j V U ltac:(lia) Hj ltac:(lia) Hm Hg). Qed.

Lemma WP_ret : forall {A} (a : A) (V : A -> Prop), V a -> WP 0 (retD a : MDP A) V.
Proof. intros A a V Va k d0 d1 W1 Hk. apply dT_ret. intros d ->. split; [exact Va| eapply W_mono; [exact W1| lia]]. Qed.

Lemma WP_retj : forall {A} (a : A) j (V : A -> Prop), 0 <= j -> V a -> WP j (retD a : MDP A) V.
Proof. intros A a j V Hj Va. exact (WP_mono 0 j _ V V (WP_ret a V Va) ltac:(lia) Hj (fun b Vb => Vb)). Qed.

Lemma WP_JAt : forall {A} j (m : MDP A) (V : A -> Prop), JAt j m V -> 0 <= j -> WP j m V.
Proof.
  intros A j m V Hm Hj k d0 d1 W1 Hk. destruct W1 as (M1 & R & Hk0). pose proof M1 as (D1 & O1 & _).
  eapply dT_conseq; [exact (Hm d1 D1 O1)| intros d E; exact E|].
  intros a d [Va M2]. split; [exact Va|]. split; [exact (MJ_trans k j d0 d1 d M1 M2 Hk0 Hj)| split; [exact R| lia]].
Qed.

 
Lemma WP_dinv : forall {A} j (m : MDP A) (V : A -> Prop) (d0 : DS), WP j m V -> 0 <= j <= ARM_TICKS_MAX ->
  dinv d0 -> OKG d0 -> arm_room d0 -> dT (fun d => d = d0) m (fun _ d => dinv d).
Proof.
  intros A j m V d0 Hm Hj D O R. eapply dT_conseq; [exact (Hm 0 d0 d0 (W_start d0 D O R) ltac:(lia))| intros d E; exact E|].
  intros a d [_ ((D' & _) & _)]. exact D'.
Qed.

 
 
 
Lemma WP_choice : forall n, WP 0 (@dsl_choice PState bptr zt zobj n) (fun c => n <> 0%N -> (c < n)%N).
Proof. intros n. apply WP_JAt; [exact (choice_J n)| lia]. Qed.
Lemma WP_flag : WP 0 (@dsl_flag PState bptr zt zobj) (fun _ => True).
Proof. apply WP_JAt; [exact flag_J| lia]. Qed.
Lemma WP_u16 : WP 0 (@dsl_u16 PState bptr zt zobj) (fun _ => True).
Proof. apply WP_JAt; [exact u16_J| lia]. Qed.
Lemma WP_u32 : WP 0 (@dsl_u32 PState bptr zt zobj) (fun _ => True).
Proof. apply WP_JAt; [exact u32_J| lia]. Qed.
Lemma WP_bounded : forall cap, WP 0 (@dsl_bounded PState bptr zt zobj Lz cap) (fun n => (n <= cap)%N).
Proof. intros cap. apply WP_JAt; [exact (bounded_J cap)| lia]. Qed.
Lemma WP_take : forall cap, WP 0 (@dsl_take PState bptr zt zobj Lz cap)
  (fun bs => Forall (fun b => 0 <= b < 256) bs /\ (length bs <= N.to_nat cap)%nat).
Proof. intros cap. apply WP_JAt; [exact (take_J cap)| lia]. Qed.
Lemma WP_dup : forall p extra, WP 0 (dsl_dup (T:=zt) (H:=zobj) raw_malloc Lz p extra)
  (fun q => forall bs, q = Some bs -> bs = map byte_of p ++ repeatN extra 0).
Proof. intros p extra. apply WP_JAt; [exact (dup_J p extra)| lia]. Qed.
Lemma WP_cstr : forall cap, WP 0 (dsl_cstr (T:=zt) (H:=zobj) raw_malloc Lz cap) (fun _ => True).
Proof. intros cap. apply WP_JAt; [exact (cstr_J cap)| lia]. Qed.
Lemma WP_zalloc : forall n, WP 0 (dsl_zalloc (T:=zt) (H:=zobj) raw_malloc Lz n) (fun _ => True).
Proof. intros n. apply WP_JAt; [exact (zalloc_J n)| lia]. Qed.
Lemma WP_tget : WP 0 (@tget PState bptr zt zobj) (fun _ => True).
Proof. apply WP_JAt; [exact tget_JA| lia]. Qed.
Lemma WP_tput : forall t, WP 0 (@tput PState bptr zt zobj t) (fun _ => True).
Proof. intros t. apply WP_JAt; [exact (tput_J t)| lia]. Qed.
Lemma WP_hget : forall kind, WP 0 (dsl_hget (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz kind)
  (fun g => forall slot e, g = Some (slot, e) -> 0 <= h_n e < 2^64 /\ forall o, h_p e = Some o -> Forall (fun b => 0 <= b < 256) (zobj_bytes o)).
Proof. intros kind. apply WP_JAt; [exact (hget_J kind)| lia]. Qed.
Lemma WP_stage : forall cap kind, WP 0 (@stageD PState bptr cap kind) (fun bs => Forall (fun b => 0 <= b < 256) bs).
Proof. intros cap kind. apply WP_JAt; [exact (stage_J cap kind)| lia]. Qed.

 
Lemma WP_hstore : forall slot kind p n, 1 <= kind <= 64 -> 0 <= n < 2^64 ->
  hbytes_ok {| h_kind := kind; h_p := Some p; h_n := n |} -> (forall g, p = ZO_gz g -> GzCloseRunS.gzclose_ok g) ->
  WP 0 (@hstore PState bptr slot kind p n) (fun _ => True).
Proof.
  intros slot kind p n Hk Hn Hb Hg. apply WP_JAt; [| lia].
  intros d0 D O. unfold hstore, DslPrimD.modify. apply dT_modify. intros d ->. split; [exact I|].
  split; [| split].
  - apply dinv_set_h; [exact D| rewrite length_set_nthN; exact (vw_h_len _ (di_wf _ D))| | |].
    + rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
    + rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
    + rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| exact Hb].
  - apply OKG_set; [exact O|]. cbn. intros g E. injection E as E. exact (Hg g E).
  - apply mf_set_h; [apply mf_refl; [lia| exact (dinv_pc d0 D)]| lia].
Qed.

 
Lemma WP_hd_get : forall id, WP 0 (@hd_get PState bptr id) (fun _ => True).
Proof. intros id. unfold hd_get, DslPrimD.ret. eapply WP_bind0; [lia| exact WP_tget|]. intros t _. apply WP_ret. exact I. Qed.
Lemma WP_hd_new : forall h, WP 0 (@hd_new PState bptr h) (fun _ => True).
Proof.
  intros h. unfold hd_new, DslPrimD.ret. eapply WP_bind0; [lia| exact WP_tget|]. intros t _.
  destruct (zt_new_head t h) as [id t']. eapply WP_bind0; [lia| apply WP_tput|]. intros _ _. apply WP_ret. exact I.
Qed.
Lemma WP_hd_put : forall id h, WP 0 (@hd_put PState bptr id h) (fun _ => True).
Proof. intros id h. unfold hd_put. eapply WP_bind0; [lia| exact WP_tget|]. intros t _. apply WP_tput. Qed.

 
Lemma WP_note : forall line, WP 1 (dsl_note (ptr:=bptr) (T:=zt) (H:=zobj) ps_so set_so_ps Lz line) (fun _ => True).
Proof.
  intros line k d0 d1 W1 Hk. pose proof W1 as ((D1 & O1 & F1) & (_ & _ & Hob) & Hk0).
  eapply dT_conseq; [apply note_J; [exact D1| exact O1|]| intros d E; exact E|
    intros a d M; split; [exact I| destruct W1 as (M1 & R & _); split; [exact (MJ_trans k 1 d0 d1 d M1 M Hk0 ltac:(lia))| split; [exact R| lia]]]].
  destruct F1. unfold ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX in *. lia.
Qed.
Lemma WP_znote : forall line, WP 1 (znote (ptr:=bptr) ps_so set_so_ps line) (fun _ => True).
Proof. intros line. unfold znote. apply WP_note. Qed.
Lemma WP_report : forall what rc p, WP 1 (zreport (ptr:=bptr) ps_so set_so_ps what rc p) (fun _ => True).
Proof. intros what rc p. unfold zreport, dsl_report. apply WP_note. Qed.
Lemma WP_note_msg : forall z, WP 1 (@note_msg PState bptr ps_so set_so_ps z) (fun _ => True).
Proof. intros z. unfold note_msg, znote, zreport, dsl_report. destruct (_ =? _); apply WP_note. Qed.
Lemma WP_note_counters : forall z, WP 1 (@note_counters PState bptr ps_so set_so_ps z) (fun _ => True).
Proof. intros z. unfold note_counters, znote. apply WP_note. Qed.

 
Lemma WP_zlift : forall {A} n req garb (m : zhooks zghost -> SM zghost A), logD n req garb m -> 0 <= n ->
  WP n (ZHooksD.zliftD (T:=zt) (H:=zobj) raw_malloc raw_free req garb m) (fun _ => True).
Proof.
  intros A n req garb m LOG Hn k d0 d1 W1 Hk. pose proof W1 as ((D1 & O1 & F1) & (_ & Han & _) & Hk0).
  eapply dT_conseq; [apply zliftD_J; [exact Hn| exact LOG| exact D1| exact O1|]| intros d E; exact E|
    intros a d M; split; [exact I| destruct W1 as (M1 & R & _); split; [exact (MJ_trans k n d0 d1 d M1 M Hk0 Hn)| split; [exact R| lia]]]].
  destruct F1. unfold ARM_TICKS_MAX in *. lia.
Qed.
Lemma WP_zliftZC : forall {A} n req garb (m : zhooks zghost -> SM zghost A), logD n req garb m -> 0 <= n ->
  WP n (@ZHooksS.zliftZC PState bptr raw_malloc raw_free A req garb m) (fun _ => True).
Proof.
  intros A n req garb m LOG Hn k d0 d1 W1 Hk. pose proof W1 as ((D1 & O1 & F1) & (_ & Han & _) & Hk0).
  eapply dT_conseq; [apply zliftZC_J; [exact Hn| exact LOG| exact D1| exact O1|]| intros d E; exact E|
    intros a d M; split; [exact I| destruct W1 as (M1 & R & _); split; [exact (MJ_trans k n d0 d1 d M1 M Hk0 Hn)| split; [exact R| lia]]]].
  destruct F1. unfold ARM_TICKS_MAX in *. lia.
Qed.

 
Lemma WP_hput : forall kind p n, KGZ_J -> 1 <= kind <= 64 -> 0 <= n < 2^64 -> hbytes_ok {| h_kind := kind; h_p := p; h_n := n |} ->
  (forall g', p = Some (ZO_gz g') -> GzCloseRunS.gzclose_ok g') ->
  WP GZCLOSE_TICKS_S (dsl_hput (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz KILLP kind p n) (fun _ => True).
Proof.
  intros kind p n KG Hkind Hn Hb Hg k d0 d1 W1 Hk. pose proof W1 as ((D1 & O1 & F1) & (_ & Han & _) & Hk0).
  assert (HG0 : 0 <= GZCLOSE_TICKS_S) by (unfold GZCLOSE_TICKS_S; lia).
  eapply dT_conseq; [apply hput_J; [exact KG| exact D1| exact O1| | exact Hkind| exact Hn| exact Hb| exact Hg]| intros d E; exact E|
    intros a d M; split; [exact I| destruct W1 as (M1 & R & _); split; [exact (MJ_trans k _ d0 d1 d M1 M Hk0 HG0)| split; [exact R| lia]]]].
  destruct F1. unfold GZCLOSE_TICKS_S, ARM_TICKS_MAX in *. lia.
Qed.
Lemma WP_keep : forall kind p, KGZ_J -> 1 <= kind <= 64 -> (kind = K_RAW \/ kind = K_ZBUF) ->
  WP GZCLOSE_TICKS_S (@keepD PState bptr raw_malloc raw_free kind p) (fun _ => True).
Proof.
  intros kind p KG Hkind Hk2 k d0 d1 W1 Hk.
  eapply dT_conseq; [exact (keepW kind p k d0 d1 KG W1 Hk Hkind Hk2)| intros d E; exact E| intros a d W2; split; [exact I| exact W2]].
Qed.

 
 
 
Lemma kB_def : 1 <= K_DEF <= 64.   Proof. cbv; split; discriminate. Qed.
Lemma kB_raw : 1 <= K_RAW <= 64.   Proof. cbv; split; discriminate. Qed.
Lemma kB_zbuf : 1 <= K_ZBUF <= 64. Proof. cbv; split; discriminate. Qed.

Lemma hb_def : forall kind z ds n, hbytes_ok {| h_kind := kind; h_p := Some (ZO_def z ds); h_n := n |}.
Proof. intros kind z ds n bs [E|E]; cbn in E; discriminate E. Qed.
Lemma gz_def : forall z ds g, ZO_def z ds = ZO_gz g -> GzCloseRunS.gzclose_ok g.
Proof. intros z ds g E. discriminate E. Qed.
Lemma gz_defS : forall z ds g, Some (ZO_def z ds) = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g.
Proof. intros z ds g E. discriminate E. Qed.

 
Lemma lor_DEF_USED_u64 : forall a, 0 <= a < 2^64 -> 0 <= Z.lor a DEF_USED < 2^64.
Proof.
  intros a Ha. unfold DEF_USED. split; [apply Z.lor_nonneg; lia|].
  destruct (Z.eq_dec a 0) as [->|Hz]; [vm_compute; reflexivity|].
  apply Z.log2_lt_pow2; [pose proof (proj2 (Z.lor_nonneg a 256) ltac:(lia)); assert (Z.lor a 256 <> 0) by (intros E; apply Z.lor_eq_0_iff in E; lia); lia|].
  rewrite Z.log2_lor by lia. apply Z.max_lub_lt; [apply Z.log2_lt_pow2; lia| vm_compute; reflexivity].
Qed.
Lemma land_lnot_u64 : forall a c, 0 <= a < 2^64 -> 0 <= c -> 0 <= Z.land a (Z.lnot c) < 2^64.
Proof.
  intros a c Ha Hc. split; [apply Z.land_nonneg; lia|].
  destruct (Z.eq_dec (Z.land a (Z.lnot c)) 0) as [->|Hz]; [lia|].
  assert (E : a = Z.land a (Z.ones 64)) by (rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
  rewrite E at 1. rewrite <- Z.land_assoc.
  assert (Hb : 0 <= Z.land (Z.ones 64) (Z.lnot c)) by (rewrite <- Z.ldiff_land; apply Z.ldiff_nonneg; left; unfold Z.ones; vm_compute; discriminate).
  pose proof (proj2 (Z.land_nonneg a (Z.land (Z.ones 64) (Z.lnot c))) ltac:(lia)) as Hn.
  rewrite E, <- Z.land_assoc in Hz.
  assert (Ha0 : a <> 0) by (intros ->; rewrite Z.land_0_l in Hz; congruence).
  apply Z.log2_lt_pow2; [lia|]. eapply Z.le_lt_trans; [apply Z.log2_land; lia|].
  eapply Z.le_lt_trans; [apply Z.le_min_l|]. apply Z.log2_lt_pow2; lia.
Qed.
Lemma land_DEF_USED_u64 : forall a, 0 <= a < 2^64 -> 0 <= Z.land a (Z.lnot DEF_USED) < 2^64.
Proof. intros a Ha. apply land_lnot_u64; [exact Ha| unfold DEF_USED; lia]. Qed.

Lemma wb_of_range : forall base wrap, 8 <= base <= 15 -> -15 <= wb_of base wrap <= 31.
Proof. intros base wrap H. unfold wb_of. destruct (wrap =? 0)%N; [lia| destruct (wrap =? 1)%N; lia]. Qed.
Lemma wb_n_range : forall wb, -16 <= wb <= 47 -> 0 <= wb + WB_BIAS < 2^64.
Proof. intros wb H. unfold WB_BIAS. lia. Qed.

 
Lemma want_def_n : forall (bs wrap : N), (bs < 8)%N ->
  0 <= wb_of (if ((8 + Z.of_N bs =? 8) && negb (wrap =? 0)%N)%bool then 9 else 8 + Z.of_N bs) wrap + WB_BIAS < 2^64.
Proof.
  intros bs wrap Hb. apply wb_n_range.
  pose proof (wb_of_range (if ((8 + Z.of_N bs =? 8) && negb (wrap =? 0)%N)%bool then 9 else 8 + Z.of_N bs) wrap
                ltac:(destruct (_ && _)%bool; lia)). lia.
Qed.
Lemma def_new_n : forall (plain : bool) (bs wrap : N), (bs < 8)%N ->
  0 <= (if plain then 15 else wb_of (8 + Z.of_N bs) wrap) + WB_BIAS < 2^64.
Proof.
  intros plain bs wrap Hb. apply wb_n_range. destruct plain; [lia|].
  pose proof (wb_of_range (8 + Z.of_N bs) wrap ltac:(lia)). lia.
Qed.

 
 
 
 
Fixpoint chronoB (i : nat) (t : Z) (es : list zev) : Prop :=
  match es with
  | [] => True
  | ZA b _ :: es' => b = Z.to_N (ticks i t) /\ chronoB (S i) t es'
  | _ :: _ => False
  end.

Lemma chronoB_ids : forall es i t, chronoB i t es -> 0 <= t -> t + Z.of_nat i + Z.of_nat (length es) < 2^32 ->
  Forall (fun b => t + Z.of_nat i <= Z.of_N b < t + Z.of_nat i + Z.of_nat (length es)) (za_list es) /\ List.NoDup (za_list es).
Proof.
  induction es as [|[b r| tk| b] es IH]; cbn [chronoB za_list length]; intros i t H Ht Hn; try tauto.
  - split; constructor.
  - destruct H as (-> & H). destruct (IH (S i) t H Ht ltac:(lia)) as [F D].
    rewrite ticks_eq by lia. split.
    + constructor; [lia|]. eapply Forall_impl; [| exact F]. cbv beta. intros x Hx. lia.
    + constructor; [| exact D]. intros Hin. pose proof (proj1 (Forall_forall _ _) F _ Hin) as Hx. cbv beta in Hx. lia.
Qed.

Lemma chronoB_logIdsOK : forall es t t', chronoB 0 t es -> 0 <= t -> t' = t + Z.of_nat (length es) -> t' < 2^32 ->
  logIdsOK t t' es.
Proof.
  intros es t t' H Ht -> Hn. destruct (chronoB_ids es 0 t H Ht ltac:(lia)) as [F D]. split; [| exact D].
  eapply Forall_impl; [| exact F]. cbv beta. intros b Hb. lia.
Qed.

 
Lemma logD_dinit : forall zc lvl method wb ml st, logD 5 req_fa G0 (fun hk => deflateInit2_m hk zc lvl method wb ml st).
Proof.
  intros zc lvl method wb ml st t sc cf a g' Ht Hr E. cbv beta in E.
  destruct (ZLogDefInit.deflateInit2_run req_fa t sc cf zc lvl method wb ml st ZLogDefInit.req_fa_ok) as (r & g1 & E1 & _ & _ & CASES).
  pose proof (eq_trans (eq_sym E1) E) as E2. injection E2 as Ea Eg. subst a g'.
  destruct CASES as [[_ LT]|(_ & F0 & F1 & F2 & F3 & F4 & _ & _ & ->)].
  - destruct (lt_tick _ _ _ LT) as (k & Ek & Hk).
    replace (zg_tick (ZLogDefInit.ggh t sc cf 0 [])) with t in Ek by reflexivity.
    rewrite ticks_eq in Ek by lia. split; [lia| right; exact (lt_bal _ _ _ LT)].
  - cbn [ZLogDefInit.ggh zg_tick zg_log]. unfold ZLogDefInit.gtk.
    rewrite ticks_eq by lia. split; [lia| left].
    apply chronoB_logIdsOK; [| exact Ht| | lia].
    + unfold ZLogDefInit.ginit_evs, ZLogDefInit.gev. rewrite F0, F1, F2, F3, F4. cbn [rev app chronoB].
      repeat first [exact I| split| reflexivity].
    + rewrite length_rev. reflexivity.
Qed.



Lemma logD_c2 : forall dl inb lvl, 0 <= dl -> Forall (fun b => 0 <= b < 256) inb ->
  logD 5 req_zc G0 (fun hk => compress2_m hk dl inb lvl).
Proof.
  intros dl inb lvl Hd Hb. apply logD_of_log_lemma; [lia|]. eapply log_lemmaR_weak.
  exact (proj2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.LOGC2 dl inb lvl Hd Hb).
Qed.
Lemma logD_c : forall dl inb, 0 <= dl -> Forall (fun b => 0 <= b < 256) inb ->
  logD 5 req_zc G0 (fun hk => compress_m hk dl inb).
Proof.
  intros dl inb Hd Hb. apply logD_of_log_lemma; [lia|]. eapply log_lemmaR_weak.
  exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsFacts12.LOGC_of_C2
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.LOGC2) dl inb Hd Hb).
Qed.
Lemma logD_u2 : forall dl inb n, 0 <= dl -> Forall (fun b => 0 <= b < 256) inb ->
  logD 2 req_zc G0 (fun hk => uncompress2_hm ivar_16 hk dl inb n).
Proof.
  intros dl inb n Hd Hb. apply logD_of_log_lemma; [lia|]. eapply log_lemmaR_weak.
  exact (proj2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogUncompress.LOGU2 dl inb n Hd Hb).
Qed.

 
 
 
Ltac rm := cbv [ARM_TICKS_MAX GZCLOSE_TICKS_S] in *; lia.
 
Ltac st t := eapply stepP; [t| eassumption| rm|].
 
Ltac lf := eapply leafP; [| eassumption| rm].

 
 
 
Definition WDEF (w : option defh) : Prop := forall slot hn z ds, w = Some (slot, hn, z, ds) -> 0 <= hn < 2^64.
Lemma WDEF_None : WDEF None.  Proof. intros slot hn z ds E. discriminate E. Qed.

Lemma WP_want_def : KGZ_J -> WP 21 (@want_def PState bptr raw_malloc raw_free ps_so set_so_ps) WDEF.
Proof.
  intros KG k d0 d1 W1 Hk. unfold want_def.
  st ltac:(apply WP_hget). intros g d2 Hg W2.
  destruct g as [[slot e]|].
  - destruct (h_p e) as [o|] eqn:Ep; [destruct o as [bs|bs|z ds|z st|gg|fd]|]; lf; try exact WDEF_None.
    intros slot' hn z' ds' E. injection E as <- <- <- <-. exact (proj1 (Hg slot e eq_refl)).
  - st ltac:(apply WP_zalloc). intros ok d3 _ W3.
    destruct (negb ok); [lf; exact WDEF_None|].
    st ltac:(apply WP_choice). intros lv d4 _ W4.
    st ltac:(apply WP_choice). intros bs d5 Hbs W5.
    st ltac:(apply WP_choice). intros wrap d6 _ W6.
    st ltac:(apply WP_choice). intros mlc d7 _ W7.
    st ltac:(apply WP_choice). intros stc d8 _ W8.
    st ltac:(apply WP_zlift; [apply logD_dinit| lia]). intros r d9 _ W9.
    destruct r as [os zr].
    st ltac:(apply WP_znote). intros [] d10 _ W10.
    destruct os as [ds|]; [| lf; exact WDEF_None].
    destruct (zr_rc zr =? Z_OK); [| lf; exact WDEF_None].
    st ltac:(apply WP_hput; [exact KG| exact kB_def| apply want_def_n; apply Hbs; discriminate| apply hb_def| apply gz_defS]).
    intros slot d11 _ W11.
    lf. intros slot' hn z' ds' E. injection E as _ <- _ _. apply want_def_n. apply Hbs. discriminate.
Qed.

 
Ltac stw KG := st ltac:(apply WP_want_def; exact KG).

 
 
 
 
Lemma op1_WP : KGZ_J -> WP 22 (z_stepD_allP 1) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_compress.
  st ltac:(apply WP_tget). intros t d2 _ W2.
  destruct (negb _); [lf; exact I|].
  st ltac:(apply WP_stage). intros inb d3 Hinb W3.
  st ltac:(apply WP_flag). intros f1 d4 _ W4.
  eapply (stepP _ _ 0 _ _ _ (fun dl => 0 <= dl)); [| eassumption| rm|].
  { destruct f1.
    - unfold DslPrimD.ret. apply WP_ret. destruct (_ <? _); [lia| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsFacts12.compressBound_nonneg].
    - eapply WP_bind0; [lia| apply WP_bounded|]. intros b _. unfold DslPrimD.ret. apply WP_ret. lia. }
  intros dlen d5 Hdl W5.
  st ltac:(apply WP_choice). intros lv d6 _ W6.
  st ltac:(apply WP_flag). intros f2 d7 _ W7.
  st ltac:(apply WP_zliftZC; [destruct f2; [exact (logD_c2 _ _ _ Hdl Hinb)| exact (logD_c _ _ Hdl Hinb)]| lia]). intros r d8 _ W8.
  destruct r as [[rc out] dlen'].
  st ltac:(apply WP_znote). intros [] d9 _ W9.
  eapply (stepP _ _ 16 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct (_ && _)%bool.
    - eapply (WP_bindj _ _ 1 15 16); [lia| lia| unfold GZCLOSE_TICKS_S; lia| apply WP_report|].
      intros _ _. apply WP_keep; [exact KG| exact kB_zbuf| right; reflexivity].
    - eapply WP_mono; [apply WP_znote| lia| lia| auto]. }
  intros _ d10 _ W10. unfold DslPrimD.ret. lf. exact I.
Qed.

 
Lemma op2_WP : KGZ_J -> WP 19 (z_stepD_allP 2) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_uncompress.
  st ltac:(apply WP_tget). intros t d2 _ W2.
  destruct (negb _); [lf; exact I|].
  st ltac:(apply WP_stage). intros inb d3 Hinb W3.
  st ltac:(apply WP_bounded). intros dl d4 _ W4.
  st ltac:(apply WP_flag). intros two d5 _ W5.
  st ltac:(apply WP_zliftZC; [apply logD_u2; [lia| exact Hinb]| lia]). intros r d6 _ W6.
  destruct r as [[[rc out] dlen'] slen'].
  st ltac:(apply WP_znote). intros [] d7 _ W7.
  eapply (stepP _ _ 16 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct (_ && _)%bool.
    - eapply (WP_bindj _ _ 1 15 16); [lia| lia| unfold GZCLOSE_TICKS_S; lia| apply WP_report|].
      intros _ _. apply WP_keep; [exact KG| exact kB_raw| left; reflexivity].
    - unfold DslPrimD.ret. apply WP_retj; [lia| exact I]. }
  intros _ d8 _ W8. unfold DslPrimD.ret. lf. exact I.
Qed.

 
Lemma op3_WP : KGZ_J -> WP 21 (z_stepD_allP 3) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_def_new.
  st ltac:(apply WP_choice). intros lv d2 _ W2.
  st ltac:(apply WP_choice). intros mlc d3 _ W3.
  st ltac:(apply WP_choice). intros stc d4 _ W4.
  st ltac:(apply WP_choice). intros bs d5 Hbs W5.
  st ltac:(apply WP_choice). intros wrap d6 _ W6.
  st ltac:(apply WP_flag). intros plain d7 _ W7.
  st ltac:(apply WP_zalloc). intros ok d8 _ W8.
  destruct (negb ok); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply WP_zlift; [destruct plain; exact (logD_dinit _ _ _ _ _ _)| lia]). intros r d9 _ W9.
  destruct r as [os zr].
  st ltac:(apply WP_znote). intros [] d10 _ W10.
  destruct os as [ds|].
  - destruct (zr_rc zr =? Z_OK).
    + st ltac:(apply WP_hput; [exact KG| exact kB_def| apply def_new_n; apply Hbs; discriminate| apply hb_def| apply gz_defS]).
      intros slot d11 _ W11. unfold DslPrimD.ret. lf. exact I.
    + st ltac:(apply WP_note_msg). intros [] d11 _ W11. unfold DslPrimD.ret. lf. exact I.
  - st ltac:(apply WP_note_msg). intros [] d11 _ W11. unfold DslPrimD.ret. lf. exact I.
Qed.

 
Lemma op4_WP : KGZ_J -> WP 24 (z_stepD_allP 4) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_def_params_r2.
  stw KG. intros w d2 Hw W2.
  st ltac:(apply WP_choice). intros lv d3 _ W3.
  st ltac:(apply WP_choice). intros stc d4 _ W4.
  st ltac:(apply WP_tget). intros t d5 _ W5.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z ds eq_refl) as Hn.
  destruct (negb (zt_out_ok t)); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply WP_hstore; [exact kB_def| exact (lor_DEF_USED_u64 hn Hn)| apply hb_def| apply gz_def]). intros [] d6 _ W6.
  st ltac:(apply WP_bounded). intros oc d7 _ W7.
  st ltac:(apply WP_hd_get). intros gzh d8 _ W8.
  match goal with |- context [deflateParams_pm ?a ?b ?c ?e ?f] => destruct (deflateParams_pm a b c e f) as [ds' zr] end.
  match goal with |- context [deflatePending14_m ?a] => destruct (deflatePending14_m a) as [[x0 pending] bits] end.
  st ltac:(apply WP_hstore; [exact kB_def| exact (lor_DEF_USED_u64 hn Hn)| apply hb_def| apply gz_def]). intros [] d9 _ W9.
  st ltac:(apply WP_znote). intros [] d10 _ W10.
  eapply (stepP _ _ 1 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct (zr_output zr); [unfold DslPrimD.ret; apply WP_retj; [lia| exact I]| apply WP_report]. }
  intros [] d11 _ W11.
  st ltac:(apply WP_note_msg). intros [] d12 _ W12.
  unfold DslPrimD.ret. lf. exact I.
Qed.

 
Lemma op5_WP : KGZ_J -> WP 22 (z_stepD_allP 5) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_def_tune.
  stw KG. intros w d2 Hw W2.
  st ltac:(apply WP_bounded). intros g d3 _ W3.
  st ltac:(apply WP_bounded). intros l d4 _ W4.
  st ltac:(apply WP_bounded). intros n d5 _ W5.
  st ltac:(apply WP_choice). intros c d6 _ W6.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z ds eq_refl) as Hn.
  match goal with |- context [deflateTune_m ?a ?b ?c ?e ?f] => destruct (deflateTune_m a b c e f) as [ds' rc] end.
  st ltac:(apply WP_hstore; [exact kB_def| exact Hn| apply hb_def| apply gz_def]). intros [] d7 _ W7.
  st ltac:(apply WP_znote). intros [] d8 _ W8.
  unfold DslPrimD.ret. lf. exact I.
Qed.

 
Lemma op6_WP : KGZ_J -> WP 22 (z_stepD_allP 6) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_def_setdict.
  stw KG. intros w d2 Hw W2.
  st ltac:(apply WP_tget). intros t d3 _ W3.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z ds eq_refl) as Hn.
  destruct (negb (zt_dict_ok t)); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply WP_stage). intros dd d4 _ W4.
  match goal with |- context [Api14.deflateSetDictionary14_m ?a ?b ?c] => destruct (Api14.deflateSetDictionary14_m a b c) as [ds' zr] end.
  st ltac:(apply WP_hstore; [exact kB_def| exact Hn| apply hb_def| apply gz_def]). intros [] d5 _ W5.
  st ltac:(apply WP_znote). intros [] d6 _ W6.
  unfold DslPrimD.ret. lf. exact I.
Qed.

 
Lemma op7_WP : KGZ_J -> WP 38 (z_stepD_allP 7) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_def_getdict_r2.
  stw KG. intros w d2 Hw W2.
  st ltac:(apply WP_tget). intros t d3 _ W3.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  destruct (negb (zt_dict_ok t)); [unfold DslPrimD.ret; lf; exact I|].
  match goal with |- context [deflateGetDictionary_m ?a] => destruct (deflateGetDictionary_m a) as [rc dd] end.
  st ltac:(apply WP_znote). intros [] d4 _ W4.
  eapply (stepP _ _ 16 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct (_ && _)%bool.
    - eapply (WP_bindj _ _ 1 15 16); [lia| lia| unfold GZCLOSE_TICKS_S; lia| apply WP_report|].
      intros _ _. apply WP_keep; [exact KG| exact kB_raw| left; reflexivity].
    - unfold DslPrimD.ret. apply WP_retj; [lia| exact I]. }
  intros _ d5 _ W5. unfold DslPrimD.ret. lf. exact I.
Qed.

 
Lemma op8_WP : KGZ_J -> WP 22 (z_stepD_allP 8) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_def_header.
  stw KG. intros w d2 Hw W2.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z ds eq_refl) as Hn.
  eapply (stepP _ _ 0 _ _ _ (fun pre => forall ds1 z1 hn1 rw, pre = Some (ds1, z1, hn1, rw) -> 0 <= hn1 < 2^64));
    [| eassumption| rm|].
  { unfold DslPrimD.ret. destruct (_ && _)%bool.
    - destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr]. cbv beta iota zeta.
      destruct (zr_rc zr =? Z_OK).
      + eapply WP_bind0; [lia| apply WP_hstore; [exact kB_def| exact (land_DEF_USED_u64 hn Hn)| apply hb_def| apply gz_def]|].
        intros _ _. apply WP_ret. intros ds1 z1 hn1 rw E. injection E as _ _ <- _. exact (land_DEF_USED_u64 hn Hn).
      + eapply WP_bind0; [lia| apply WP_hstore; [exact kB_def| exact Hn| apply hb_def| apply gz_def]|].
        intros _ _. apply WP_ret. intros ds1 z1 hn1 rw E. discriminate E.
    - apply WP_ret. intros ds1 z1 hn1 rw E. injection E as _ _ <- _. exact Hn. }
  intros pre d3 Hpre W3.
  destruct pre as [[[[ds1 z1] hn1] rw]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hpre ds1 z1 hn1 rw eq_refl) as Hn1.
  st ltac:(apply WP_zalloc). intros ok d4 _ W4.
  destruct (negb ok); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply WP_flag). intros text d5 _ W5.
  st ltac:(apply WP_u32). intros time d6 _ W6.
  st ltac:(apply WP_choice). intros os d7 _ W7.
  st ltac:(apply WP_choice). intros xf d8 _ W8.
  st ltac:(apply WP_flag). intros hcrc d9 _ W9.
  st ltac:(apply WP_flag). intros fe d10 _ W10.
  eapply (stepP _ _ 0 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct fe; [| unfold DslPrimD.ret; apply WP_ret; exact I].
    eapply WP_bind0; [lia| apply WP_take|]. intros lit _. eapply WP_mono; [apply WP_dup| lia| lia| auto]. }
  intros ex d11 _ W11.
  st ltac:(apply WP_flag). intros fn d12 _ W12.
  eapply (stepP _ _ 0 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct fn; [apply WP_cstr| unfold DslPrimD.ret; apply WP_ret; exact I]. }
  intros nm d13 _ W13.
  st ltac:(apply WP_flag). intros fc d14 _ W14.
  eapply (stepP _ _ 0 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct fc; [apply WP_cstr| unfold DslPrimD.ret; apply WP_ret; exact I]. }
  intros cm d15 _ W15.
  st ltac:(apply WP_hd_new). intros hid d16 _ W16.
  match goal with |- context [deflateSetHeader_m ?a ?b] => destruct (deflateSetHeader_m a b) as [ds2 rc] end.
  st ltac:(apply WP_hstore; [exact kB_def| exact Hn1| apply hb_def| apply gz_def]). intros [] d17 _ W17.
  st ltac:(apply WP_znote). intros [] d18 _ W18.
  unfold DslPrimD.ret. lf. exact I.
Qed.

 
Lemma op9_WP : KGZ_J -> WP 22 (z_stepD_allP 9) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_def_prime.
  stw KG. intros w d2 Hw W2.
  st ltac:(apply WP_choice). intros b d3 _ W3.
  st ltac:(apply WP_u16). intros value d4 _ W4.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z ds eq_refl) as Hn.
  match goal with |- context [deflatePending14_m ds] => destruct (deflatePending14_m ds) as [[x0 pending0] x1] end.
  cbv beta iota zeta.
  assert (H1 : exists hn1 ds1 z1 rrc, 0 <= hn1 < 2^64 /\
     (if (negb (Z.land hn DEF_USED =? 0) || negb (pending0 =? 0))%bool
      then let '(dsr, zr) := Api14.deflateReset14_m ds (mkZCall [] 0 z) in (dsr, zr_strm zr, Z.land hn (Z.lnot DEF_USED), zr_rc zr)
      else (ds, z, hn, Z_OK)) = (ds1, z1, hn1, rrc)).
  { destruct (_ || _)%bool.
    - destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr].
      exists (Z.land hn (Z.lnot DEF_USED)), dsr, (zr_strm zr), (zr_rc zr). split; [exact (land_DEF_USED_u64 hn Hn)| reflexivity].
    - exists hn, ds, z, Z_OK. split; [exact Hn| reflexivity]. }
  destruct H1 as (hn1 & ds1 & z1 & rrc & Hn1 & E1). rewrite E1. cbv beta iota zeta.
  destruct (negb (rrc =? Z_OK)).
  - st ltac:(apply WP_hstore; [exact kB_def| exact Hn| apply hb_def| apply gz_def]). intros [] d5 _ W5.
    unfold DslPrimD.ret. lf. exact I.
  - match goal with |- context [Api14.deflatePrime14_m ?a ?b ?c] => destruct (Api14.deflatePrime14_m a b c) as [ds2 rc] end.
    match goal with |- context [deflatePending14_m ds2] => destruct (deflatePending14_m ds2) as [[y0 pending] pbits] end.
    st ltac:(apply WP_hstore; [exact kB_def| exact Hn1| apply hb_def| apply gz_def]). intros [] d5 _ W5.
    st ltac:(apply WP_znote). intros [] d6 _ W6.
    unfold DslPrimD.ret. lf. exact I.
Qed.

 
Lemma op10_WP : KGZ_J -> WP 40 (z_stepD_allP 10) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_def_push_r2.
  stw KG. intros w d2 Hw W2.
  st ltac:(apply WP_tget). intros t d3 _ W3.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z ds eq_refl) as Hn.
  destruct (negb _); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply WP_stage). intros inb d4 _ W4.
  st ltac:(apply WP_bounded). intros oc d5 _ W5.
  st ltac:(apply WP_choice). intros fl d6 _ W6.
  st ltac:(apply WP_hd_get). intros gzh d7 _ W7.
  match goal with |- context [deflate_gm ?a ?b ?c ?e] => destruct (deflate_gm a b c e) as [ds' zr] end.
  st ltac:(apply WP_hstore; [exact kB_def| exact (lor_DEF_USED_u64 hn Hn)| apply hb_def| apply gz_def]). intros [] d8 _ W8.
  st ltac:(apply WP_znote). intros [] d9 _ W9.
  st ltac:(apply WP_report). intros [] d10 _ W10.
  st ltac:(apply WP_note_counters). intros [] d11 _ W11.
  st ltac:(apply WP_note_msg). intros [] d12 _ W12.
  st ltac:(apply WP_keep; [exact KG| exact kB_zbuf| right; reflexivity]). intros [] d13 _ W13.
  unfold DslPrimD.ret. lf. exact I.
Qed.

 
Lemma op11_WP : KGZ_J -> WP 22 (z_stepD_allP 11) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_def_query.
  stw KG. intros w d2 Hw W2.
  st ltac:(apply WP_u32). intros sl d3 _ W3.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  match goal with |- context [deflatePending14_m ds] => destruct (deflatePending14_m ds) as [[rc pending] bits] end.
  st ltac:(apply WP_hd_get). intros gzh d4 _ W4.
  st ltac:(apply WP_znote). intros [] d5 _ W5.
  unfold DslPrimD.ret. lf. exact I.
Qed.

 
Lemma op13_WP : KGZ_J -> WP 22 (z_stepD_allP 13) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_def_reset_r2.
  stw KG. intros w d2 Hw W2.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z ds eq_refl) as Hn.
  match goal with |- context [Api14.deflateReset14_m ?a ?b] => destruct (Api14.deflateReset14_m a b) as [ds' zr] end.
  st ltac:(apply WP_hstore; [exact kB_def| destruct (zr_rc zr =? Z_OK); [exact (land_DEF_USED_u64 hn Hn)| exact Hn]| apply hb_def| apply gz_def]).
  intros [] d3 _ W3.
  st ltac:(apply WP_znote). intros [] d4 _ W4.
  unfold DslPrimD.ret. lf. exact I.
Qed.

 
 
 
Ltac adB opW j := intros RUN d s (D & R & Hp);
  exact (WP_dinv j _ _ d (opW (DinvKeepGz.KGZ_J_of_run RUN)) ltac:(cbv [ARM_TICKS_MAX]; lia) D (DPRE_okg d Hp) R d s eq_refl).

Lemma ad_step_1 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 1).
Proof. adB op1_WP 22. Qed.
Lemma ad_step_2 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 2).
Proof. adB op2_WP 19. Qed.
Lemma ad_step_3 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 3).
Proof. adB op3_WP 21. Qed.
Lemma ad_step_4 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 4).
Proof. adB op4_WP 24. Qed.
Lemma ad_step_5 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 5).
Proof. adB op5_WP 22. Qed.
Lemma ad_step_6 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 6).
Proof. adB op6_WP 22. Qed.
Lemma ad_step_7 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 7).
Proof. adB op7_WP 38. Qed.
Lemma ad_step_8 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 8).
Proof. adB op8_WP 22. Qed.
Lemma ad_step_9 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 9).
Proof. adB op9_WP 22. Qed.
Lemma ad_step_10 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 10).
Proof. adB op10_WP 40. Qed.
Lemma ad_step_11 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 11).
Proof. adB op11_WP 22. Qed.
Lemma ad_step_13 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 13).
Proof. adB op13_WP 22. Qed.
