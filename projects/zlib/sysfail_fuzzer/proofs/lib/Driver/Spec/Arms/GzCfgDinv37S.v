(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS GzBufferS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBufferLawsS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepS SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
 
 
 
Lemma hget_slot37 : forall kind (d0 : DS), dinv d0 -> OKG d0 ->
  dT (fun d => d = d0) (dsl_hget (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz kind)
     (fun w d => (forall slot e, w = Some (slot, e) -> e = nthN slot (d_h d0) h_empty /\ 0 <= h_n e < 2^64)
                 /\ MJ 0 d0 d /\ d_h d = d_h d0).
Proof.
  intros kind d0 Hd Ho. unfold dsl_hget.
  eapply dT_bind; [exact (JK_of _ _ _ (choice_J _) ltac:(apply KH_choice) ltac:(apply KB_choice) d0 Hd Ho)|].
  intros start. apply dT_pure. intros d1 [[_ M1] [H1 _]]. pose proof M1 as (D1 & O1 & F1). cbv beta.
  assert (HE : forall slot, 0 <= h_n (nthN slot (d_h d1) h_empty) < 2^64).
  { intros slot. rewrite nthN_nth.
    destruct (nth_in_or_default (N.to_nat slot) (d_h d1) h_empty) as [Hin| ->]; [| cbn; lia].
    exact (proj2 (proj1 (Forall_forall _ _) (vw_h _ (di_wf _ D1)) _ Hin)). }
  destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start kind (d_h d1)) as [slot|]; cbn [fst snd].
  - split; [| split; [exact M1 | exact H1]]. intros slot' e E. inversion E; subst.
    split; [rewrite H1; reflexivity | apply HE].
  - split; [| split; [exact M1 | exact H1]]. intros slot' e E. discriminate.
Qed.

 
 
 
 
Lemma tbl37m : forall k, (k < 21)%N -> nthN k GzCfgArmsS.GZ_BUFFER_SIZES 0 <> 2^31 ->
  0 <= nthN k GzCfgArmsS.GZ_BUFFER_SIZES 0 <= 65536.
Proof.
  intros k Hk NE.
  assert (FB : forallb (fun s => (s =? 2^31) || ((0 <=? s) && (s <=? 65536))) GzCfgArmsS.GZ_BUFFER_SIZES = true)
    by (vm_compute; reflexivity).
  assert (IN : In (nthN k GzCfgArmsS.GZ_BUFFER_SIZES 0) GzCfgArmsS.GZ_BUFFER_SIZES).
  { rewrite nthN_nth. apply nth_In. change (length GzCfgArmsS.GZ_BUFFER_SIZES) with 21%nat. lia. }
  pose proof (proj1 (forallb_forall _ _) FB _ IN) as H. cbv beta in H.
  apply orb_true_iff in H as [H|H]; [apply Z.eqb_eq in H; contradiction|].
  apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

 
Lemma gzclose_ok_buffer37 : forall g sz, GzCloseRunS.gzclose_ok g -> (sz <> 2^31 -> 0 <= sz <= 65536) ->
  GzCloseRunS.gzclose_ok (snd (GzBufferS.gzbuffer_m g sz)).
Proof.
  intros g sz H SZ. unfold GzBufferS.gzbuffer_m. cbv zeta.
  destruct (GzBufferS.gzbuffer_rc (gz_mode g) (gz_size g) sz =? 0) eqn:RC; cbn [snd]; [| exact H].
  apply Z.eqb_eq in RC. unfold GzBufferS.gzbuffer_rc in RC.
  destruct (negb ((gz_mode g =? GZ_WRITE) || (gz_mode g =? GZ_READ))); [discriminate|].
  destruct (Z.leb_spec (2^31) sz) as [L|L]; [discriminate|].
  destruct (Z.eqb_spec (gz_size g) 0) as [S0|S0]; cbn [negb] in RC; [| discriminate].
  assert (WR : 8 <= GzBufferS.gzbuffer_want sz <= 65536).
  { assert (sz <= 65536) by (apply SZ; lia). unfold GzBufferS.gzbuffer_want. destruct (Z.ltb_spec 8 sz); lia. }
  destruct H as (ND & MD & BF & ER).
  split; [exact ND|]. split; [| split; [exact BF | exact ER]].
  destruct MD as [[MR RH]|[MW WW]].
  - left. split; [exact MR | exact (GzBufferLawsS.gz_rhinv_set_want g _ RH WR)].
  - right. split; [exact MW | exact (GzBufferLawsS.gz_wokw_set_want g _ WW S0 WR)].
Qed.

Lemma ad_step_37 : keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d)
                     (GzCfgArmsS.op_gz_buffer (St:=PState) (ptr:=bptr) ps_so set_so_ps).
Proof.
  intros d0 s (D0 & R0 & _ & O0 & _).
  enough (H : dT (fun d => d = d0) (GzCfgArmsS.op_gz_buffer (St:=PState) (ptr:=bptr) ps_so set_so_ps) (fun _ d => dinv d))
    by exact (H d0 s eq_refl).
  unfold GzCfgArmsS.op_gz_buffer, DslPrimD.ret, DslPrimD.modify, znote.
  eapply dT_bind; [exact (hget_slot37 K_GZ d0 D0 O0)|]. intros w. apply dT_at. intros d1 (Hw & M1 & H1).
  pose proof M1 as (D1 & O1 & F1).
  eapply dT_bind; [exact (JK_of _ _ _ (choice_J 21) ltac:(apply KH_choice) ltac:(apply KB_choice) d1 D1 O1)|].
  intros sel. apply dT_at. intros d2 [[Vs M2] [H2 B2]]. pose proof M2 as (D2 & O2 & F2).
  pose proof (MJ_trans 0 0 d0 d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02.
  destruct w as [[slot e]|]; [| apply dT_ret; intros d ->; exact D2].
  destruct (Hw slot e eq_refl) as [Ee EN].
  destruct (h_p e) as [o|] eqn:HP; [| apply dT_ret; intros d ->; exact D2].
  destruct o as [bs|bs|z ds|z st|g|fd]; try (apply dT_ret; intros d ->; exact D2).
   
  cbv zeta.
  assert (OKg : GzCloseRunS.gzclose_ok g) by (apply (O2 slot g); rewrite H2, H1, <- Ee; exact HP).
  pose proof (gzclose_ok_buffer37 g (nthN sel GzCfgArmsS.GZ_BUFFER_SIZES 0) OKg
                (tbl37m sel ltac:(apply Vs; discriminate))) as OKg'.
  destruct (GzBufferS.gzbuffer_m g (nthN sel GzCfgArmsS.GZ_BUFFER_SIZES 0)) as [r g'] eqn:EB.
  cbn [snd] in OKg'. cbv beta iota.
  apply dT_modify_bind.
  set (E' := {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |} : handle DslZlibS.zobj).
  assert (M3 : MJ 0 d0 (sd_h d2 (set_nthN slot (d_h d2) E'))).
  { split; [| split].
    - apply dinv_set_h; [exact D2 | rewrite length_set_nthN; exact (vw_h_len _ (di_wf _ D2)) | | |].
      + rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D2)) |].
        unfold E'. cbn [h_kind h_n]. split; [unfold K_GZ; lia | exact EN].
      + rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D2) |].
        unfold E'. cbn [h_kind]. unfold K_GZ. intros Hk. lia.
      + rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D2) |].
        unfold E', hbytes_ok. cbn [h_p]. intros bs0 [E0|E0]; discriminate E0.
    - apply OKG_set; [exact O2 |]. unfold E'. cbn [h_p]. intros g0 Hg0. injection Hg0 as <-. exact OKg'.
    - apply mf_set_h; [exact (proj2 (proj2 M02)) | lia]. }
  pose proof M3 as (D3 & O3 & F3).
  eapply dT_bind.
  { eapply note_J; [exact D3 | exact O3 |].
    destruct F3. cbn [d_out_bytes sd_h] in *. pose proof R0 as (_ & _ & RO). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO. lia. }
  intros []. apply dT_at. intros d4 M4. apply dT_ret. intros d ->. exact (proj1 M4).
Qed.
