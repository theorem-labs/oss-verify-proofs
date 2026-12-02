(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzWrite_m GzPut_m GzFlushM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS GzqM GzReadM GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysReach GzSysKeep GzReadKeepS SysState GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model2.
Open Scope Z_scope.

 
#[local] Abbreviation RK_write := GzSysKeep.gz_runkeep_gz_write_m.
#[local] Abbreviation RK_zero := GzSysKeep.gz_runkeep_gz_zero_m.
#[local] Abbreviation RK_comp := GzSysKeep.gz_runkeep_gz_comp_m.
#[local] Abbreviation RK_look := (GzReadKeepS.rd_look_runkeep StrError.strerror_m).

Section TopsW.

  Lemma gz_runkeep_gzfwrite_m : forall g a src size nitems,
    SysReach.gz_runkeep (gz_mode g) snd (fun hk => GzPut_m.gzfwrite_m hk g a src size nitems).
  Proof.
    intros g a src size nitems. unfold GzPut_m.gzfwrite_m.
    destruct (negb (GzPut_m.gz_guard_w g)); [apply SysReach.gz_runkeep_ret; reflexivity|].
    apply (SysReach.gz_runkeep_bind _ (fun g' => g')); [apply SysReach.gz_runkeep_gz_error_h|]. intros g1 M1.
    destruct (negb (size =? 0) && (GzPut_m.SIZE_T_MOD <=? size * nitems)).
    - apply (SysReach.gz_runkeep_bind _ (fun g' => g')); [rewrite <- M1; apply SysReach.gz_runkeep_gz_error_h|].
      intros g2 M2. apply SysReach.gz_runkeep_ret. exact M2.
    - destruct (size * nitems =? 0); [apply SysReach.gz_runkeep_ret; exact M1|].
      apply (SysReach.gz_runkeep_bind _ snd); [rewrite <- M1; apply RK_write|].
      intros [put g2] M2. apply SysReach.gz_runkeep_ret. exact M2.
  Qed.

  Lemma gz_runkeep_gzputc_m : forall g a c,
    SysReach.gz_runkeep (gz_mode g) snd (fun hk => GzPut_m.gzputc_m hk g a c).
  Proof.
    intros g a c. unfold GzPut_m.gzputc_m.
    destruct (negb (GzPut_m.gz_guard_w g)); [apply SysReach.gz_runkeep_ret; reflexivity|].
    apply (SysReach.gz_runkeep_bind _ (fun g' => g')); [apply SysReach.gz_runkeep_gz_error_h|]. intros g1 M1.
    apply (SysReach.gz_runkeep_bind _ snd).
    - destruct (gz_skip g1 =? 0); [apply SysReach.gz_runkeep_ret; exact M1|]. rewrite <- M1. apply RK_zero.
    - intros [z g2] M2. destruct (z =? -1); [apply SysReach.gz_runkeep_ret; exact M2|].
      apply (SysReach.gz_runkeep_bind _ snd); [rewrite <- M2; apply RK_write|].
      intros [put g3] M3. apply SysReach.gz_runkeep_ret. exact M3.
  Qed.

  Lemma gz_runkeep_gzputs_m : forall g a str,
    SysReach.gz_runkeep (gz_mode g) snd (fun hk => GzPut_m.gzputs_m hk g a str).
  Proof.
    intros g a str. unfold GzPut_m.gzputs_m.
    destruct (negb (GzPut_m.gz_guard_w g)); [apply SysReach.gz_runkeep_ret; reflexivity|].
    apply (SysReach.gz_runkeep_bind _ (fun g' => g')); [apply SysReach.gz_runkeep_gz_error_h|]. intros g1 M1.
    destruct (2147483648 <=? GzWrite_m.zlen str).
    - apply (SysReach.gz_runkeep_bind _ (fun g' => g')); [rewrite <- M1; apply SysReach.gz_runkeep_gz_error_h|].
      intros g2 M2. apply SysReach.gz_runkeep_ret. exact M2.
    - apply (SysReach.gz_runkeep_bind _ snd); [rewrite <- M1; apply RK_write|].
      intros [put g2] M2. apply SysReach.gz_runkeep_ret. exact M2.
  Qed.

  Lemma gz_runkeep_gzflush_m : forall g flush,
    SysReach.gz_runkeep (gz_mode g) snd (fun hk => GzFlushM.gzflush_m hk g flush).
  Proof.
    intros g flush. unfold GzFlushM.gzflush_m.
    destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0)));
      [apply SysReach.gz_runkeep_ret; reflexivity|].
    apply (SysReach.gz_runkeep_bind _ (fun g' => g')); [apply SysReach.gz_runkeep_gz_error_h|]. intros g1 M1.
    destruct ((flush <? 0) || (GzWrite_m.ZW_FINISH <? flush)); [apply SysReach.gz_runkeep_ret; exact M1|].
    apply (SysReach.gz_runkeep_bind _ snd).
    - destruct (gz_skip g1 =? 0); [apply SysReach.gz_runkeep_ret; exact M1|]. rewrite <- M1. apply RK_zero.
    - intros [r g2] M2. destruct (negb (gz_skip g1 =? 0) && (r =? -1)); [apply SysReach.gz_runkeep_ret; exact M2|].
      apply (SysReach.gz_runkeep_bind _ snd); [rewrite <- M2; apply RK_comp|].
      intros [r3 g3] M3. apply SysReach.gz_runkeep_ret. exact M3.
  Qed.

  Lemma gz_clearerr_eof_mode : forall g, gz_mode (GzqS.gz_clearerr_eof g) = gz_mode g.
  Proof. intros g. unfold GzqS.gz_clearerr_eof. repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    reflexivity. Qed.

  Lemma gz_runkeep_gzclearerr_hm : forall g,
    SysReach.gz_runkeep (gz_mode g) (fun g' => g') (fun hk => GzqM.gzclearerr_hm hk g).
  Proof.
    intros g. unfold GzqM.gzclearerr_hm.
    destruct (GzqS.gz_valid g); [|apply SysReach.gz_runkeep_ret; reflexivity].
    rewrite <- (gz_clearerr_eof_mode g). apply SysReach.gz_runkeep_gz_error_h.
  Qed.

  Lemma gz_skip_have_mode : forall g, gz_mode (GzReadM.gz_skip_have_m g) = gz_mode g.
  Proof. intros g. unfold GzReadM.gz_skip_have_m. repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    reflexivity. Qed.

  Lemma gz_runkeep_gzdirect_hm : forall g,
    SysReach.gz_runkeep (gz_mode g) snd (fun hk => GzqM.gzdirect_hm hk g).
  Proof.
    intros g. unfold GzqM.gzdirect_hm.
    apply (SysReach.gz_runkeep_bind _ (fun g' => g')).
    - destruct (GzqS.gzdirect_looks g); [|apply SysReach.gz_runkeep_ret; reflexivity].
      apply (SysReach.gz_runkeep_bind _ snd); [apply RK_look|].
      intros rg M. apply SysReach.gz_runkeep_ret. rewrite gz_skip_have_mode. exact M.
    - intros g1 M1. apply SysReach.gz_runkeep_ret. exact M1.
  Qed.

   
  Lemma gz_set_next_in_mode : forall p g, gz_mode (gz_set_next_in p g) = gz_mode g.
  Proof. reflexivity. Qed.
  Lemma gz_set_pos_mode : forall v g, gz_mode (gz_set_pos v g) = gz_mode g.
  Proof. reflexivity. Qed.
  Lemma gz_set_avail_in_mode : forall v g, gz_mode (gz_set_avail_in v g) = gz_mode g.
  Proof. reflexivity. Qed.
  Lemma gzv_set_inb_mode : forall s g, gz_mode (GzPrintf_m.gzv_set_inb s g) = gz_mode g.
  Proof. intros s g. unfold GzPrintf_m.gzv_set_inb. destruct (gz_in g) as [[b x]|]; reflexivity. Qed.

  Lemma gz_runkeep_vacate_x : forall g, SysReach.gz_runkeep (gz_mode g) snd (fun hk => GzPrintf_m.vacate_x hk g).
  Proof.
    intros g. unfold GzPrintf_m.vacate_x.
    destruct (gz_next_in g) as [q|a0]; [|apply SysReach.gz_runkeep_ret; reflexivity].
    destruct (q + gz_avail_in g <=? gz_size g); [apply SysReach.gz_runkeep_ret; reflexivity|].
    apply (SysReach.gz_runkeep_bind _ (fun r => snd (fst r))); [apply GzSysKeep.gz_runkeep_gz_comp_x|].
    intros [[x g1] y] M1. cbn [snd fst] in M1.
    destruct (gz_avail_in g1 =? 0); apply SysReach.gz_runkeep_ret; cbn [snd].
    - rewrite gz_set_next_in_mode. exact M1.
    - rewrite gz_set_next_in_mode, gzv_set_inb_mode. exact M1.
  Qed.

  Lemma gz_runkeep_gzv_stall : forall g, SysReach.gz_runkeep (gz_mode g) snd (fun hk => GzPrintf_m.gzv_stall hk g).
  Proof.
    intros g. unfold GzPrintf_m.gzv_stall.
    apply (SysReach.gz_runkeep_bind _ (fun g' => g')); [apply SysReach.gz_runkeep_gz_error_h|].
    intros g1 M1. apply SysReach.gz_runkeep_ret. exact M1.
  Qed.

  Lemma gz_runkeep_gzv_tail : forall g r, SysReach.gz_runkeep (gz_mode g) snd (fun hk => GzPrintf_m.gzv_tail hk g r).
  Proof.
    intros g r. unfold GzPrintf_m.gzv_tail. cbv zeta.
    apply (SysReach.gz_runkeep_bind _ snd).
    { rewrite <- (gz_set_avail_in_mode (SysState.m32 (gz_avail_in g + r)) g).
      rewrite <- (gz_set_pos_mode (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g)).
      apply gz_runkeep_vacate_x. }
    intros [v g1] M1. cbn [snd] in M1.
    destruct (v =? 1).
    - match goal with |- SysReach.gz_runkeep _ _ (fun hk => if ?c then _ else _) => destruct c end.
      + match goal with |- SysReach.gz_runkeep _ _ (fun hk => GzPrintf_m.gzv_stall hk ?G) =>
          assert (MG : gz_mode G = gz_mode g) by (rewrite gz_set_pos_mode, gz_set_avail_in_mode; exact M1);
          rewrite <- MG; apply gz_runkeep_gzv_stall end.
      + apply SysReach.gz_runkeep_ret. cbn [snd]. rewrite gz_set_pos_mode, gz_set_avail_in_mode. exact M1.
    - destruct (negb (gz_err g1 =? Z_OK) && (gz_again g1 =? 0)); apply SysReach.gz_runkeep_ret; exact M1.
  Qed.

  Lemma gz_runkeep_gzvprintf_x : forall g0 out r,
    SysReach.gz_runkeep (gz_mode g0) snd (fun hk => GzPrintf_m.gzvprintf_x hk g0 out r).
  Proof.
    intros g0 out r. unfold GzPrintf_m.gzvprintf_x.
    destruct (negb (gz_mode g0 =? GZ_WRITE) || (negb (gz_err g0 =? Z_OK) && (gz_again g0 =? 0)));
      [apply SysReach.gz_runkeep_ret; reflexivity|].
    apply (SysReach.gz_runkeep_bind _ (fun g' => g')); [apply SysReach.gz_runkeep_gz_error_h|]. intros g1 M1.
    apply (SysReach.gz_runkeep_bind _ snd).
    { destruct (gz_size g1 =? 0); [rewrite <- M1; apply GzSysKeep.gz_runkeep_gz_init_m| apply SysReach.gz_runkeep_ret; exact M1]. }
    intros [ri g2] M2. cbn [snd] in M2. destruct (ri =? -1); [apply SysReach.gz_runkeep_ret; exact M2|].
    apply (SysReach.gz_runkeep_bind _ snd).
    { destruct (negb (gz_skip g2 =? 0));
        [rewrite <- M2; apply GzSysKeep.gz_runkeep_gz_zero_m| apply SysReach.gz_runkeep_ret; exact M2]. }
    intros [rz g3] M3. cbn [snd] in M3. destruct (rz =? -1); [apply SysReach.gz_runkeep_ret; exact M3|].
    apply (SysReach.gz_runkeep_bind _ snd); [rewrite <- M3; apply gz_runkeep_vacate_x|].
    intros [v g4] M4. cbn [snd] in M4.
    destruct (negb (gz_err g4 =? Z_OK) && (gz_again g4 =? 0)); [apply SysReach.gz_runkeep_ret; exact M4|].
    destruct (negb (gz_err g4 =? Z_OK) && (v =? 1)); [rewrite <- M4; apply gz_runkeep_gzv_stall|].
    cbv zeta.
    remember (if gz_avail_in g4 =? 0 then gz_set_next_in (GpBuf 0) g4 else g4) as g5 eqn:E5.
    assert (M5 : gz_mode g5 = gz_mode g0).
    { subst g5. destruct (gz_avail_in g4 =? 0); [rewrite gz_set_next_in_mode|]; exact M4. }
    clear E5.
    match goal with |- SysReach.gz_runkeep _ _ (fun hk => if ?c then _ else _) => destruct c end.
    - apply SysReach.gz_runkeep_ret. cbn [snd]. rewrite gzv_set_inb_mode. exact M5.
    - match goal with |- SysReach.gz_runkeep _ _ (fun hk => GzPrintf_m.gzv_tail hk ?G r) =>
        assert (MG : gz_mode G = gz_mode g0) by (rewrite gzv_set_inb_mode; exact M5);
        rewrite <- MG; apply gz_runkeep_gzv_tail end.
  Qed.

  Lemma gz_runkeep_gzprintf_x : forall g0 fmt args,
    SysReach.gz_runkeep (gz_mode g0) snd (fun hk => GzPrintf_m.gzprintf_x hk g0 fmt args).
  Proof.
    intros g0 fmt args. unfold GzPrintf_m.gzprintf_x.
    destruct (Printf_model2.printf_pieces2 fmt args) as [[ps r]|]; apply gz_runkeep_gzvprintf_x.
  Qed.
End TopsW.
