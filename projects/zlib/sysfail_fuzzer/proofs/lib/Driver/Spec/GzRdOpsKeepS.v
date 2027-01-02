(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRdOpsM SysReach.
Import ListNotations.
Open Scope Z_scope.

Section RdOpsKeep.
  Variable strerr : Z -> list Z.
  Variable gzerr : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> Z -> option (list Z) -> ZIface.SM G gzst.
  Variable look : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> ZIface.SM G (Z * gzst).
  Variable decomp : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> gz_target -> Z -> ZIface.SM G (Z * list Z * gzst).

  Hypothesis ER : forall g err msg,
    SysReach.gz_runkeep (gz_mode g) (fun x => x) (fun hk => gzerr hk g err msg).
  Hypothesis LK : forall g,
    SysReach.gz_runkeep (gz_mode g) snd (fun hk => look hk g).
  Hypothesis RD : forall fuel sfuel ffuel len g,
    SysReach.gz_runkeep (gz_mode g) snd
      (fun hk => GzReadM.gz_read_m strerr (@gzerr) (@look) (@decomp) hk fuel sfuel ffuel len g).
  Hypothesis SK : forall sfuel ffuel g,
    SysReach.gz_runkeep (gz_mode g) snd
      (fun hk => GzReadM.gz_skip_m strerr (@gzerr) (@look) (@decomp) hk sfuel ffuel g).

   
  Lemma gz_again_clear_runkeep : forall g,
    SysReach.gz_runkeep (gz_mode g) (fun x => x) (fun hk => GzRdOpsM.gz_again_clear (@gzerr) hk g).
  Proof using ER LK RD SK.
    intros g. unfold GzRdOpsM.gz_again_clear.
    destruct (negb (gz_again g =? 0)).
    - exact (ER g Z_OK None).
    - apply SysReach.gz_runkeep_ret. reflexivity.
  Qed.

   
  Lemma gzgetc_m_runkeep : forall fuel sfuel ffuel g,
    SysReach.gz_runkeep (gz_mode g) snd
      (fun hk => GzRdOpsM.gzgetc_m strerr (@gzerr) (@look) (@decomp) hk fuel sfuel ffuel g).
  Proof using ER LK RD SK.
    intros fuel sfuel ffuel g. unfold GzRdOpsM.gzgetc_m.
    destruct (negb (gz_mode g =? GZ_READ)); [apply SysReach.gz_runkeep_ret; reflexivity|].
    destruct (gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)); [apply SysReach.gz_runkeep_ret; reflexivity|].
    eapply (SysReach.gz_runkeep_bind (gz_mode g) (fun x => x) snd); [apply gz_again_clear_runkeep|].
    intros g1 M1. cbv beta in M1 |- *.
    destruct (negb (gz_have g1 =? 0)); [apply SysReach.gz_runkeep_ret; exact M1|].
    rewrite <- M1.
    eapply (SysReach.gz_runkeep_bind (gz_mode g1) snd snd); [apply RD|].
    intros r M2. cbv beta in M2 |- *.
    destruct (fst r) as [|b bs]; apply SysReach.gz_runkeep_ret; exact M2.
  Qed.

   
  Lemma gzgetc_macro_m_runkeep : forall fuel sfuel ffuel g,
    SysReach.gz_runkeep (gz_mode g) snd
      (fun hk => GzRdOpsM.gzgetc_macro_m strerr (@gzerr) (@look) (@decomp) hk fuel sfuel ffuel g).
  Proof using ER LK RD SK.
    intros fuel sfuel ffuel g. unfold GzRdOpsM.gzgetc_macro_m.
    destruct (negb (gz_have g =? 0)); [apply SysReach.gz_runkeep_ret; reflexivity|].
    apply gzgetc_m_runkeep.
  Qed.

   
  Lemma gzfread_m_runkeep : forall fuel sfuel ffuel size nitems g,
    SysReach.gz_runkeep (gz_mode g) snd
      (fun hk => GzRdOpsM.gzfread_m strerr (@gzerr) (@look) (@decomp) hk fuel sfuel ffuel size nitems g).
  Proof using ER LK RD SK.
    intros fuel sfuel ffuel size nitems g. unfold GzRdOpsM.gzfread_m.
    destruct (negb (gz_mode g =? GZ_READ)); [apply SysReach.gz_runkeep_ret; reflexivity|].
    destruct (gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)); [apply SysReach.gz_runkeep_ret; reflexivity|].
    eapply (SysReach.gz_runkeep_bind (gz_mode g) (fun x => x) snd); [apply gz_again_clear_runkeep|].
    intros g1 M1. cbv beta in M1 |- *.
    destruct (negb (size =? 0) && (2 ^ 64 <=? size * nitems)).
    - destruct (gz_serious g1); [apply SysReach.gz_runkeep_ret; exact M1|].
      rewrite <- M1.
      eapply (SysReach.gz_runkeep_bind (gz_mode g1) (fun x => x) snd); [apply ER|].
      intros g2 M2. cbv beta in M2 |- *.
      apply SysReach.gz_runkeep_ret. exact M2.
    - destruct (size * nitems =? 0); [apply SysReach.gz_runkeep_ret; exact M1|].
      rewrite <- M1.
      eapply (SysReach.gz_runkeep_bind (gz_mode g1) snd snd); [apply RD|].
      intros r M2. cbv beta in M2 |- *.
      apply SysReach.gz_runkeep_ret. exact M2.
  Qed.

   
  Lemma gzungetc_m_runkeep : forall sfuel ffuel c g,
    SysReach.gz_runkeep (gz_mode g) snd
      (fun hk => GzRdOpsM.gzungetc_m strerr (@gzerr) (@look) (@decomp) hk sfuel ffuel c g).
  Proof using ER LK RD SK.
    intros sfuel ffuel c g. unfold GzRdOpsM.gzungetc_m.
    destruct (negb (gz_mode g =? GZ_READ)); [apply SysReach.gz_runkeep_ret; reflexivity|].
    eapply (SysReach.gz_runkeep_bind (gz_mode g) (fun x => x) snd).
    { destruct ((gz_how g =? LOOK) && (gz_have g =? 0)).
      - eapply (SysReach.gz_runkeep_bind (gz_mode g) snd (fun x => x)); [apply LK|].
        intros r M. cbv beta in M |- *.
        apply SysReach.gz_runkeep_ret. exact M.
      - apply SysReach.gz_runkeep_ret. reflexivity. }
    intros g1 M1. cbv beta in M1 |- *.
    destruct (gz_serious g1 && (gz_again g1 =? 0) && (gz_size g1 =? 0)); [apply SysReach.gz_runkeep_ret; exact M1|].
    rewrite <- M1.
    eapply (SysReach.gz_runkeep_bind (gz_mode g1) (fun x => x) snd); [apply gz_again_clear_runkeep|].
    intros g2 M2. cbv beta in M2 |- *.
    rewrite <- M2.
    eapply (SysReach.gz_runkeep_bind (gz_mode g2) snd snd).
    { destruct (negb (gz_skip g2 =? 0)); [apply SK | apply SysReach.gz_runkeep_ret; reflexivity]. }
    intros r M3. cbv beta zeta in M3 |- *.
    destruct (fst r =? -1); [apply SysReach.gz_runkeep_ret; exact M3|].
    destruct (c <? 0); [apply SysReach.gz_runkeep_ret; exact M3|].
    destruct (gz_have (snd r) =? 0); [apply SysReach.gz_runkeep_ret; exact M3|].
    destruct (gz_have (snd r) =? 2 * gz_size (snd r)).
    - destruct (gz_serious (snd r)); [apply SysReach.gz_runkeep_ret; exact M3|].
      rewrite <- M3.
      eapply (SysReach.gz_runkeep_bind (gz_mode (snd r)) (fun x => x) snd); [apply ER|].
      intros g4 M4. cbv beta in M4 |- *.
      apply SysReach.gz_runkeep_ret. exact M4.
    - apply SysReach.gz_runkeep_ret.
      destruct (gz_next (snd r) =? 0); exact M3.
  Qed.
End RdOpsKeep.
