(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate InflateSync InflateHead GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzReadM GzRdOpsM GzGetsM GzReadFuel ZHookAgreeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNIKit ErrnoNIPrim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS StrError GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsGenS48 ZArmsGenS ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadArmS GzRdArmsS GzGetsArmS.
From Stdlib Require Import ZArith NArith List Bool.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation gnst := ErrnoNIPrim.gnst.

 
Definition ag0 (g : gzst) : Prop := gz_again g = 0.

 
 
 

Local Ltac fs HF := repeat first
  [ apply ZHookAgreeS.sm_fsim_ret
  | apply ZHookAgreeS.sm_fsim_zalloc; exact HF
  | apply ZHookAgreeS.sm_fsim_zfree; exact HF
  | apply ZHookAgreeS.sm_fsim_bind; [| intros ?]
  | match goal with
    | |- ZHookAgreeS.sm_fsim _ (if ?b then _ else _) _ => destruct b
    | |- ZHookAgreeS.sm_fsim _ (match ?x with _ => _ end) _ => destruct x
    end ].

Lemma init2_uniform : forall iv zc w,
  ZHookAgreeS.zh_uniform (fun (G : Type) (hk : ZIface.zhooks G) => Inflate.inflateInit2_m iv hk zc w).
Proof.
  intros iv zc w G1 G2 R h1 h2 HF.
  change (ZHookAgreeS.sm_fsim R (Inflate.inflateInit2_m iv h1 zc w) (Inflate.inflateInit2_m iv h2 zc w)).
  unfold Inflate.inflateInit2_m, Inflate.inflateReset2. cbv beta zeta. fs HF.
Qed.

Lemma resetH_uniform : forall st z,
  ZHookAgreeS.zh_uniform (fun (G : Type) (hk : ZIface.zhooks G) => InflateSync.inflateResetH_m hk st z).
Proof.
  intros st z G1 G2 R h1 h2 HF.
  change (ZHookAgreeS.sm_fsim R (InflateSync.inflateResetH_m h1 st z) (InflateSync.inflateResetH_m h2 st z)).
  unfold InflateSync.inflateResetH_m, InflateSync.inflateResetH. cbv beta zeta. fs HF.
Qed.

 
 
 

Lemma sr_bind_ret : forall {A B : Type} (P : Prop) (Q : B -> Prop) (x : A) (f : A -> ZIface.SM ZHooksS.zgS B),
  ErrnoNIKit.sm_rel2 P Q (f x) (f x) ->
  ErrnoNIKit.sm_rel2 P Q (ZIface.sbind (ZIface.sret x) f) (ZIface.sbind (ZIface.sret x) f).
Proof. intros A B P Q x f H. exact H. Qed.

 
Lemma sr_absurd : forall {A : Type} (P : Prop) (Q : A -> Prop) m, (P -> False) -> ErrnoNIKit.sm_rel2 P Q m m.
Proof.
  intros A P Q m N. eapply ErrnoNIKit.sm_rel2_mono; [apply (ErrnoNIPrim.sm_rel2_same Q m) | exact N | exact (fun _ H => H)].
Qed.

Local Ltac dif := match goal with |- context [if ?b then _ else _] => destruct b eqn:? end.

 
Local Ltac via L := eapply ErrnoNIKit.sm_rel2_mono; [eapply L | exact (fun H => H) | exact (fun _ H => H)].

Local Ltac sret_ok := apply ErrnoNIKit.sm_rel2_ret;
  first [ exact (fun H => H) | intros [HP HN]; split; [exact HP | first [exact HN | reflexivity]] ].

Section ReadFacts.
  Variable garb : Z -> Z -> Z.
  Variable strerror_m : Z -> list Z.
  #[local] Notation hk := (ZHooksS.hooksS garb).

  Lemma sr_malloc : forall (P : Prop) n,
    ErrnoNIKit.sm_rel2 P (fun _ => P) (ZHooksS.gh_malloc hk n) (ZHooksS.gh_malloc hk n).
  Proof. intros P n. exact (ErrnoNIKit.sm_rel2_tramp_alloc garb P n). Qed.

  Lemma sr_free : forall (P : Prop) b,
    ErrnoNIKit.sm_rel2 P (fun _ => P) (ZHooksS.gh_free hk b) (ZHooksS.gh_free hk b).
  Proof. intros P b. exact (ErrnoNIKit.sm_rel2_tramp_free P b). Qed.

  Lemma sr_read : forall (P : Prop) fd n,
    ErrnoNIKit.sm_rel2 P (fun _ => P) (ZHooksS.gh_read hk fd n) (ZHooksS.gh_read hk fd n).
  Proof. intros P fd n. exact (ErrnoNIKit.sm_rel2_sys_read P fd n). Qed.

  Lemma sr_init2 : forall (P : Prop) iv zc w,
    ErrnoNIKit.sm_rel2 P (fun _ => P) (Inflate.inflateInit2_m iv (ZHooksS.gh_z hk) zc w)
      (Inflate.inflateInit2_m iv (ZHooksS.gh_z hk) zc w).
  Proof.
    intros P iv zc w.
    exact (ErrnoNIKit.sm_rel2_uniform (fun G h => Inflate.inflateInit2_m iv h zc w) garb P (init2_uniform iv zc w)).
  Qed.

  Lemma sr_resetH : forall (P : Prop) st z,
    ErrnoNIKit.sm_rel2 P (fun _ => P) (InflateSync.inflateResetH_m (ZHooksS.gh_z hk) st z)
      (InflateSync.inflateResetH_m (ZHooksS.gh_z hk) st z).
  Proof.
    intros P st z.
    exact (ErrnoNIKit.sm_rel2_uniform (fun G h => InflateSync.inflateResetH_m h st z) garb P (resetH_uniform st z)).
  Qed.

  Lemma sr_inflate : forall (P : Prop) iv st zc fl hd,
    ErrnoNIKit.sm_rel2 P (fun _ => P) (InflateHead.inflate_hm iv (ZHooksS.gh_z hk) st zc fl hd)
      (InflateHead.inflate_hm iv (ZHooksS.gh_z hk) st zc fl hd).
  Proof.
    intros P iv st zc fl hd.
    exact (ErrnoNIKit.sm_rel2_uniform (fun G h => InflateHead.inflate_hm iv h st zc fl hd) garb P
             (ZHookAgreeS.infl_hm_uniform iv st zc fl hd)).
  Qed.

   
  Lemma ag0_error_m : forall g e m a, ag0 g -> ag0 (gz_error_m g e m a).
  Proof.
    intros g e m a N. unfold gz_error_m.
    destruct m as [s|]; [destruct (e =? Z_MEM_ERROR); [exact N | destruct a; exact N] | exact N].
  Qed.

  Lemma sr_error_h : forall (P : Prop) g err msg,
    ErrnoNIKit.sm_rel2 (P /\ ag0 g) (fun g' => P /\ ag0 g')
      (GzErrorS.gz_error_h hk g err msg) (GzErrorS.gz_error_h hk g err msg).
  Proof.
    intros P g err msg. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h.
    eapply (ErrnoNIKit.sm_rel2_bind _ (fun _ => P /\ ag0 g)).
    - destruct (gz_msg_freed g); [apply sr_free | apply ErrnoNIKit.sm_rel2_ret; exact (fun H => H)].
    - intros u. destruct msg as [s|].
      + destruct (err =? Z_MEM_ERROR).
        * apply ErrnoNIKit.sm_rel2_ret. intros [HP HN]. exact (conj HP (ag0_error_m _ _ _ _ HN)).
        * eapply ErrnoNIKit.sm_rel2_bind; [apply sr_malloc|]. intros r.
          apply ErrnoNIKit.sm_rel2_ret. intros [HP HN]. exact (conj HP (ag0_error_m _ _ _ _ HN)).
      + apply ErrnoNIKit.sm_rel2_ret. intros [HP HN]. exact (conj HP (ag0_error_m _ _ _ _ HN)).
  Qed.

  Lemma sr_load_loop : forall (P : Prop) f fd len acc,
    ErrnoNIKit.sm_rel2 P (fun _ => P) (GzReadM.gz_load_loop hk f fd len acc) (GzReadM.gz_load_loop hk f fd len acc).
  Proof.
    intros P f. induction f as [|f IH]; intros fd len acc; cbn [GzReadM.gz_load_loop].
    - apply ErrnoNIKit.sm_rel2_ret. exact (fun H => H).
    - cbv beta zeta. eapply ErrnoNIKit.sm_rel2_bind; [apply sr_read|]. intros [r bytes]. cbv beta iota.
      repeat dif; first [apply IH | apply ErrnoNIKit.sm_rel2_ret; exact (fun H => H)].
  Qed.

   
  Lemma sr_load : forall (P : Prop) (Q : Z * list Z * gzst -> Prop) g len,
    ErrnoNIKit.sm_rel2 P Q (GzReadM.gz_load_m strerror_m (@GzErrorS.gz_error_h) hk g len)
      (GzReadM.gz_load_m strerror_m (@GzErrorS.gz_error_h) hk g len).
  Proof.
    intros P Q g len. unfold GzReadM.gz_load_m. cbv beta zeta.
    eapply (ErrnoNIKit.sm_rel2_bind _ (fun _ => False));
      [exact (ErrnoNIKit.sm_rel2_gh_set_errno garb P (fun _ => False) 0)|].
    intros u. apply ErrnoNIPrim.sm_rel2_same.
  Qed.

   
  Local Ltac step3 L1 L2 L3 := first
    [ apply ErrnoNIPrim.sm_rel2_same
     
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (ZHooksS.gh_errno _) _) _ =>
        apply sr_absurd; intros [_ HA]; unfold ag0 in HA; cbn [snd] in HA;
        match goal with E : negb (gz_again _ =? 0) = true |- _ => rewrite HA in E; discriminate E end end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sret _) _ => sret_ok end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (ZIface.sret _) _) _ => apply sr_bind_ret end
    | dif
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (GzReadM.gz_load_m _ _ _ _ _) _) _ =>
        eapply (ErrnoNIKit.sm_rel2_bind _ (fun _ => False)); [apply sr_load | intros ?] end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind _ _) _ =>
        eapply ErrnoNIKit.sm_rel2_bind;
          [ first [ via sr_error_h | via sr_malloc | via sr_free | via sr_read | via sr_init2 | via sr_resetH
                  | via sr_inflate | via L1 | via L2 | via L3 ]
          | intros ? ] end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (match ?x with _ => _ end) _ => destruct x end
    | via L1 | via L2 | via L3
    | progress cbn [option_map fst snd]
    | match goal with |- context [match ?x with _ => _ end] => destruct x end ].
  Local Ltac step L1 L2 := step3 L1 L2 L2.

  Lemma sr_avail : forall (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ ag0 g) (fun r => P /\ ag0 (snd r))
      (GzReadM.gz_avail_m strerror_m (@GzErrorS.gz_error_h) hk g)
      (GzReadM.gz_avail_m strerror_m (@GzErrorS.gz_error_h) hk g).
  Proof. intros P g. unfold GzReadM.gz_avail_m. cbv beta zeta. repeat step sr_avail sr_avail. Qed.

   
  Lemma sr_inf_reset : forall (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ ag0 g) (fun g' => P /\ ag0 g') (GzReadM.gz_inf_reset hk g) (GzReadM.gz_inf_reset hk g).
  Proof. intros P g. unfold GzReadM.gz_inf_reset. cbv beta zeta. repeat step sr_avail sr_avail. Qed.

  Lemma sr_look_alloc : forall (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ ag0 g) (fun r => P /\ ag0 (snd r))
      (GzReadM.gz_look_alloc (@GzErrorS.gz_error_h) hk g) (GzReadM.gz_look_alloc (@GzErrorS.gz_error_h) hk g).
  Proof.
    intros P g. unfold GzReadM.gz_look_alloc, GzReadM.gz_free_opt. cbv beta zeta. repeat step sr_avail sr_avail.
  Qed.

  Lemma sr_look : forall (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ ag0 g) (fun r => P /\ ag0 (snd r))
      (GzReadM.gz_look_m strerror_m (@GzErrorS.gz_error_h) hk g)
      (GzReadM.gz_look_m strerror_m (@GzErrorS.gz_error_h) hk g).
  Proof.
    intros P g. unfold GzReadM.gz_look_m. cbv beta zeta.
    repeat first [ step sr_look_alloc sr_avail | step sr_inf_reset sr_inf_reset ].
  Qed.

  Lemma sr_decomp_loop : forall f (P : Prop) had ret acc g,
    ErrnoNIKit.sm_rel2 (P /\ ag0 g) (fun r => P /\ ag0 (snd r))
      (GzReadM.gz_decomp_loop strerror_m (@GzErrorS.gz_error_h) hk f had ret acc g)
      (GzReadM.gz_decomp_loop strerror_m (@GzErrorS.gz_error_h) hk f had ret acc g).
  Proof.
    induction f as [|f IH]; intros P had ret acc g; unfold GzReadM.gz_decomp_loop in *; cbv beta iota zeta.
    - sret_ok.
    - repeat step sr_avail IH.
  Qed.

  Lemma sr_decomp : forall (P : Prop) f g tgt n,
    ErrnoNIKit.sm_rel2 (P /\ ag0 g) (fun r => P /\ ag0 (snd r))
      (GzReadM.gz_decomp_m strerror_m (@GzErrorS.gz_error_h) hk f g tgt n)
      (GzReadM.gz_decomp_m strerror_m (@GzErrorS.gz_error_h) hk f g tgt n).
  Proof.
    intros P f g tgt n. unfold GzReadM.gz_decomp_m. cbv beta zeta.
    repeat step sr_decomp_loop sr_decomp_loop.
  Qed.

   
  Section Layer.
  Variable df : nat.
  #[local] Notation LK := (fun G : Type => @GzReadFuel.rd_look strerror_m G).
  #[local] Notation DC := (fun G : Type => @GzReadFuel.rd_decomp strerror_m df G).

  Lemma sr_rd_look : forall (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ ag0 g) (fun r => P /\ ag0 (snd r)) (LK _ hk g) (LK _ hk g).
  Proof. intros P g. exact (sr_look P g). Qed.

  Lemma sr_rd_decomp : forall (P : Prop) g tgt n,
    ErrnoNIKit.sm_rel2 (P /\ ag0 g) (fun r => P /\ ag0 (snd r)) (DC _ hk g tgt n) (DC _ hk g tgt n).
  Proof. intros P g tgt n. exact (sr_decomp P df g tgt n). Qed.

  Lemma sr_look_snd : forall (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ ag0 g) (fun g' => P /\ ag0 g')
      (ZIface.sbind (LK _ hk g) (fun r => ZIface.sret (snd r))) (ZIface.sbind (LK _ hk g) (fun r => ZIface.sret (snd r))).
  Proof. intros P g. eapply ErrnoNIKit.sm_rel2_bind; [via sr_rd_look | intros r; sret_ok]. Qed.

  Lemma sr_fetch_loop : forall f (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ ag0 g) (fun r => P /\ ag0 (snd r))
      (GzReadM.gz_fetch_loop strerror_m (@GzErrorS.gz_error_h) LK DC hk f g)
      (GzReadM.gz_fetch_loop strerror_m (@GzErrorS.gz_error_h) LK DC hk f g).
  Proof.
    induction f as [|f IH]; intros P g; unfold GzReadM.gz_fetch_loop in *; cbv beta iota zeta.
    - sret_ok.
    - repeat step3 sr_rd_look sr_rd_decomp IH.
  Qed.

  Lemma sr_fetch_m : forall (P : Prop) f g,
    ErrnoNIKit.sm_rel2 (P /\ ag0 g) (fun r => P /\ ag0 (snd r))
      (GzReadM.gz_fetch_m strerror_m (@GzErrorS.gz_error_h) LK DC hk f g)
      (GzReadM.gz_fetch_m strerror_m (@GzErrorS.gz_error_h) LK DC hk f g).
  Proof. intros P f g. unfold GzReadM.gz_fetch_m. repeat step sr_fetch_loop sr_fetch_loop. Qed.

  Lemma sr_skip_loop : forall f ff (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ ag0 g) (fun r => P /\ ag0 (snd r))
      (GzReadM.gz_skip_loop strerror_m (@GzErrorS.gz_error_h) LK DC hk f ff g)
      (GzReadM.gz_skip_loop strerror_m (@GzErrorS.gz_error_h) LK DC hk f ff g).
  Proof.
    induction f as [|f IH]; intros ff P g; unfold GzReadM.gz_skip_loop in *; cbv beta iota zeta.
    - sret_ok.
    - repeat step sr_fetch_m IH.
  Qed.

  Lemma sr_skip_m : forall (P : Prop) f ff g,
    ErrnoNIKit.sm_rel2 (P /\ ag0 g) (fun r => P /\ ag0 (snd r))
      (GzReadM.gz_skip_m strerror_m (@GzErrorS.gz_error_h) LK DC hk f ff g)
      (GzReadM.gz_skip_m strerror_m (@GzErrorS.gz_error_h) LK DC hk f ff g).
  Proof. intros P f ff g. unfold GzReadM.gz_skip_m. via sr_skip_loop. Qed.

  Lemma sr_read_loop : forall f ff len acc (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ ag0 g) (fun r => P /\ ag0 (snd r))
      (GzReadM.gz_read_loop strerror_m (@GzErrorS.gz_error_h) LK DC hk f ff len acc g)
      (GzReadM.gz_read_loop strerror_m (@GzErrorS.gz_error_h) LK DC hk f ff len acc g).
  Proof.
    induction f as [|f IH]; intros ff len acc P g; unfold GzReadM.gz_read_loop in *; cbv beta iota zeta.
    - sret_ok.
    - repeat step3 sr_fetch_m sr_rd_decomp IH.
  Qed.

  Lemma sr_read_m : forall f sf ff len (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ ag0 g) (fun r => P /\ ag0 (snd r))
      (GzReadM.gz_read_m strerror_m (@GzErrorS.gz_error_h) LK DC hk f sf ff len g)
      (GzReadM.gz_read_m strerror_m (@GzErrorS.gz_error_h) LK DC hk f sf ff len g).
  Proof.
    intros f sf ff len P g. unfold GzReadM.gz_read_m. cbv beta zeta. repeat step3 sr_skip_m sr_read_loop sr_read_loop.
  Qed.

  Lemma sr_gzgets_loop : forall f ff left acc (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ ag0 g) (fun r => P /\ ag0 (snd r))
      (GzGetsM.gzgets_loop strerror_m (@GzErrorS.gz_error_h) LK DC hk f ff left acc g)
      (GzGetsM.gzgets_loop strerror_m (@GzErrorS.gz_error_h) LK DC hk f ff left acc g).
  Proof.
    induction f as [|f IH]; intros ff left acc P g; unfold GzGetsM.gzgets_loop in *; cbv beta iota zeta.
    - sret_ok.
    - repeat step sr_fetch_m IH.
  Qed.

   
  Local Ltac opstep L1 L2 L3 := first
    [ match goal with |- ErrnoNIKit.sm_rel2 (?P /\ gnst ?g) _ (if negb (gz_mode ?g =? GZ_READ) then _ else _) _ =>
        let EM := fresh "EM" in destruct (negb (gz_mode g =? GZ_READ)) eqn:EM;
        [ sret_ok
        | apply negb_false_iff, Z.eqb_eq in EM;
          eapply (ErrnoNIKit.sm_rel2_mono (P /\ ag0 g) (P /\ gnst g) (fun r => P /\ ag0 (snd r)) _);
          [ | intros [HP HN]; exact (conj HP (HN EM)) | intros r [HP HA]; exact (conj HP (fun _ => HA)) ] ] end
    | step3 L1 L2 L3 ].

   
  Lemma sr_gzread : forall f sf ff len (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ gnst g) (fun r => P /\ gnst (snd r))
      (GzReadM.gzread_m strerror_m (@GzErrorS.gz_error_h) LK DC hk f sf ff len g)
      (GzReadM.gzread_m strerror_m (@GzErrorS.gz_error_h) LK DC hk f sf ff len g).
  Proof. intros f sf ff len P g. unfold GzReadM.gzread_m. cbv beta zeta. repeat opstep sr_read_m sr_read_m sr_read_m. Qed.

  Lemma sr_gzfread : forall f sf ff size nitems (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ gnst g) (fun r => P /\ gnst (snd r))
      (GzRdOpsM.gzfread_m strerror_m (@GzErrorS.gz_error_h) LK DC hk f sf ff size nitems g)
      (GzRdOpsM.gzfread_m strerror_m (@GzErrorS.gz_error_h) LK DC hk f sf ff size nitems g).
  Proof.
    intros f sf ff size nitems P g. unfold GzRdOpsM.gzfread_m, GzRdOpsM.gz_again_clear. cbv beta zeta.
    repeat opstep sr_read_m sr_read_m sr_read_m.
  Qed.

  Lemma sr_gzgetc : forall f sf ff (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ gnst g) (fun r => P /\ gnst (snd r))
      (GzRdOpsM.gzgetc_m strerror_m (@GzErrorS.gz_error_h) LK DC hk f sf ff g)
      (GzRdOpsM.gzgetc_m strerror_m (@GzErrorS.gz_error_h) LK DC hk f sf ff g).
  Proof.
    intros f sf ff P g. unfold GzRdOpsM.gzgetc_m, GzRdOpsM.gz_again_clear. cbv beta zeta.
    repeat opstep sr_read_m sr_read_m sr_read_m.
  Qed.

  Lemma sr_gzgetc_macro : forall f sf ff (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ gnst g) (fun r => P /\ gnst (snd r))
      (GzRdOpsM.gzgetc_macro_m strerror_m (@GzErrorS.gz_error_h) LK DC hk f sf ff g)
      (GzRdOpsM.gzgetc_macro_m strerror_m (@GzErrorS.gz_error_h) LK DC hk f sf ff g).
  Proof.
    intros f sf ff P g. unfold GzRdOpsM.gzgetc_macro_m. dif; [sret_ok | via sr_gzgetc].
  Qed.

  Lemma sr_gzungetc : forall sf ff c (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ gnst g) (fun r => P /\ gnst (snd r))
      (GzRdOpsM.gzungetc_m strerror_m (@GzErrorS.gz_error_h) LK DC hk sf ff c g)
      (GzRdOpsM.gzungetc_m strerror_m (@GzErrorS.gz_error_h) LK DC hk sf ff c g).
  Proof.
    intros sf ff c P g. unfold GzRdOpsM.gzungetc_m, GzRdOpsM.gz_again_clear. cbv beta zeta.
    repeat opstep sr_look_snd sr_skip_m sr_skip_m.
  Qed.

  Lemma sr_gzgets : forall sf ff len (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ gnst g) (fun r => P /\ gnst (snd r))
      (GzGetsM.gzgets_m strerror_m (@GzErrorS.gz_error_h) LK DC hk sf ff len g)
      (GzGetsM.gzgets_m strerror_m (@GzErrorS.gz_error_h) LK DC hk sf ff len g).
  Proof.
    intros sf ff len P g. unfold GzGetsM.gzgets_m. cbv beta zeta.
    repeat opstep sr_skip_m sr_gzgets_loop sr_gzgets_loop.
  Qed.
  End Layer.
End ReadFacts.

 
 
 

Lemma slotp_hl : forall w, ErrnoNIKit.slotp (fun d => ErrnoNIKit.nst d /\ ErrnoNIPrim.hlink w d).
Proof.
  intros w d1 d2 E [N H]. split; [exact (ErrnoNIKit.nst_slotp d1 d2 E N)|].
  intros slot e Hw. rewrite <- E. exact (H slot e Hw).
Qed.

Local Ltac mret := apply ErrnoNIKit.md_rel2_ret;
  [ reflexivity | first [ exact (fun d H => H) | intros d [H _]; exact H | intros d [[H _] _]; exact H ] ].

Local Ltac mhget := eapply ErrnoNIKit.md_rel2_bind;
  [ apply (ErrnoNIPrim.md_rel2_hget _ _ _ ErrnoNIKit.nst_slotp) | intros ? ? <- ].

Local Ltac mhstore := eapply ErrnoNIKit.md_rel2_bind;
  [ eapply ErrnoNIKit.md_rel2_mono;
      [ apply ErrnoNIPrim.md_rel2_hstore
      | let d := fresh "d" in let N := fresh "N" in let HG := fresh "HG" in let g0 := fresh "g0" in
        let E0 := fresh "E0" in
        intros d [[N _] HG]; split; [exact N | intros g0 E0; injection E0 as <-; exact HG]
      | let E0 := fresh "E0" in intros ? ? E0; exact E0
      | let H := fresh "H" in intros ? ? H; exact H ]
  | intros ? ? <- ].

Local Ltac mblind := eapply ErrnoNIKit.md_rel2_bind;
  [ eapply ErrnoNIPrim.md_blind_rel2;
      [ first [ apply ErrnoNIPrim.md_blind_choice | apply ErrnoNIPrim.md_blind_bounded | apply ErrnoNIPrim.md_blind_flag
              | apply ErrnoNIPrim.md_blind_znote | apply ErrnoNIPrim.md_blind_zreport | apply ErrnoNIPrim.md_blind_ret ]
      | first [ exact ErrnoNIKit.nst_slotp | apply slotp_hl ] ]
  | intros ? ? <- ].

 
Local Ltac mlift g e Ep := eapply ErrnoNIKit.md_rel2_bind;
  [ eapply (ErrnoNIKit.zliftS_rel _ _ _ (gnst g) (fun a => gnst (snd a)));
    [ apply (proj2 (ErrnoNIKit.sm_errno_ok_rel2 _ _ _ _)); cbv beta;
      repeat match goal with |- ErrnoNIKit.sm_rel2 _ _ (if ?b then _ else _) _ => destruct b end;
      (eapply ErrnoNIKit.sm_rel2_mono;
        [ first [ eapply sr_gzread | eapply sr_gzfread | eapply sr_gzgetc | eapply sr_gzgetc_macro | eapply sr_gzungetc
                | eapply sr_gzgets ]
        | let H := fresh "H" in intros H; exact (conj I H)
        | let H := fresh "H" in intros ? [_ H]; exact H ])
    | apply slotp_hl
    | let d := fresh "d" in let N := fresh "N" in let H := fresh "H" in
      intros d [N H]; exact (ErrnoNIPrim.nst_hlink d _ e g N (H _ e eq_refl) Ep) ]
  | intros ? ? <- ].

Local Ltac mstep := first
  [ match goal with |- ErrnoNIKit.md_rel2 eq _ _ (DslMonad.retD _) _ => mret end
  | match goal with |- ErrnoNIKit.md_rel2 eq _ _ (DslPrimD.ret _) _ => mret end
  | match goal with |- ErrnoNIKit.md_rel2 eq _ _ (DslMonad.bindD (DslPrimD.dsl_hget _ _) _) _ => mhget end
  | match goal with |- ErrnoNIKit.md_rel2 eq _ _ (DslMonad.bindD (ZArmsGen.hstore _ _ _ _) _) _ => mhstore end
  | match goal with |- context [if ?b then _ else _] => destruct b end
  | match goal with |- ErrnoNIKit.md_rel2 eq _ _ (DslMonad.bindD (ZHooksS.zliftS _ _ _ _) _) _ => fail 1 end
  | match goal with |- ErrnoNIKit.md_rel2 eq ErrnoNIKit.nst _ (DslMonad.bindD (DslMonad.bindD _ _) _) _ =>
      eapply (ErrnoNIKit.md_rel2_bind eq eq ErrnoNIKit.nst (fun _ => ErrnoNIKit.nst)); [ | intros ? ? <-] end
  | match goal with |- ErrnoNIKit.md_rel2 eq _ _ (DslMonad.bindD _ _) _ => mblind end
  | match goal with |- ErrnoNIKit.md_rel2 eq _ _ (match ?x with _ => _ end) _ => destruct x end
  | progress cbv beta iota zeta ].

Section Op39.
   
  Hypothesis ZKGZ :
    forall g, ErrnoNIKit.md_errno_ok (@ZArmsD.zkillD_gz PState.PState ProgDeps.bptr ProgDeps.raw_malloc ProgDeps.raw_free g).

  Lemma ZSTEPS_errno_ok_39 : forall sc, ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS sc 39%N).
  Proof using ZKGZ.
    intros sc. unfold ErrnoNIKit.md_errno_ok, ZArmsModelS.ZSTEPS, ZArmsGenS48.z_stepS_fin, ZArmsGenS.z_stepS_allP.
    destruct (39 <=? 26)%N eqn:E; [discriminate E|]. cbv beta iota.
    pose proof (ErrnoNIPrim.md_errno_ok_keepD _ _ (ErrnoNIPrim.md_errno_ok_killD _ _ ZKGZ)) as KEEP.
    unfold GzReadArmS.op_gz_read. cbv beta zeta.
    eapply ErrnoNIKit.md_rel2_bind; [apply (ErrnoNIPrim.md_rel2_hget _ _ _ ErrnoNIKit.nst_slotp) | intros w ? <-].
    do 2 mblind.
    destruct w as [[slot e]|]; cbv beta iota; [|mret].
    destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota; [|mret].
    destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota zeta; try mret.
    mlift g e Ep.
    repeat first
      [ match goal with |- ErrnoNIKit.md_rel2 eq _ _ (DslMonad.bindD (ZArmsD.keepD _ _ _ _) _) _ =>
          eapply ErrnoNIKit.md_rel2_bind; [apply KEEP | intros ? ? <-] end
      | match goal with |- ErrnoNIKit.md_rel2 eq _ _ (ZArmsD.keepD _ _ _ _) _ => apply KEEP end
      | mstep ].
  Qed.
End Op39.

Lemma ZSTEPS_errno_ok_40 : forall sc, ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS sc 40%N).
Proof.
  intros sc. unfold ErrnoNIKit.md_errno_ok, ZArmsModelS.ZSTEPS, ZArmsGenS48.z_stepS_fin, ZArmsGenS.z_stepS_allP.
  destruct (40 <=? 26)%N eqn:E; [discriminate E|]. cbv beta iota.
  unfold GzRdArmsS.op_gz_fread, GzRdArmsS.gz_of. cbv beta zeta.
  eapply ErrnoNIKit.md_rel2_bind; [apply (ErrnoNIPrim.md_rel2_hget _ _ _ ErrnoNIKit.nst_slotp) | intros w ? <-].
  do 3 mblind.
  destruct w as [[slot e]|]; cbv beta iota; [|mret].
  destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota; [|mret].
  destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota; try mret.
  mlift g e Ep.
  repeat mstep.
Qed.

Lemma ZSTEPS_errno_ok_41 : forall sc, ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS sc 41%N).
Proof.
  intros sc. unfold ErrnoNIKit.md_errno_ok, ZArmsModelS.ZSTEPS, ZArmsGenS48.z_stepS_fin, ZArmsGenS.z_stepS_allP.
  destruct (41 <=? 26)%N eqn:E; [discriminate E|]. cbv beta iota.
  unfold GzRdArmsS.op_gz_getc, GzRdArmsS.gz_of. cbv beta zeta.
  eapply ErrnoNIKit.md_rel2_bind; [apply (ErrnoNIPrim.md_rel2_hget _ _ _ ErrnoNIKit.nst_slotp) | intros w ? <-].
  mblind.
  destruct w as [[slot e]|]; cbv beta iota; [|mret].
  destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota; [|mret].
  destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota; try mret.
  mlift g e Ep.
  repeat mstep.
Qed.

Lemma ZSTEPS_errno_ok_42 : forall sc, ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS sc 42%N).
Proof.
  intros sc. unfold ErrnoNIKit.md_errno_ok, ZArmsModelS.ZSTEPS, ZArmsGenS48.z_stepS_fin, ZArmsGenS.z_stepS_allP.
  destruct (42 <=? 26)%N eqn:E; [discriminate E|]. cbv beta iota.
  unfold GzRdArmsS.op_gz_ungetc, GzRdArmsS.gz_of. cbv beta zeta.
  eapply ErrnoNIKit.md_rel2_bind; [apply (ErrnoNIPrim.md_rel2_hget _ _ _ ErrnoNIKit.nst_slotp) | intros w ? <-].
  mblind. cbv beta zeta.
  destruct w as [[slot e]|]; cbv beta iota; [|mret].
  destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota; [|mret].
  destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota; try mret.
  mlift g e Ep.
  repeat mstep.
Qed.

Lemma ZSTEPS_errno_ok_43 : forall sc, ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS sc 43%N).
Proof.
  intros sc. unfold ErrnoNIKit.md_errno_ok, ZArmsModelS.ZSTEPS, ZArmsGenS48.z_stepS_fin, ZArmsGenS.z_stepS_allP.
  destruct (43 <=? 26)%N eqn:E; [discriminate E|]. cbv beta iota.
  unfold GzGetsArmS.op_gz_gets. cbv beta zeta.
  eapply ErrnoNIKit.md_rel2_bind; [apply (ErrnoNIPrim.md_rel2_hget _ _ _ ErrnoNIKit.nst_slotp) | intros w ? <-].
  mblind.
  destruct w as [[slot e]|]; cbv beta iota; [|mret].
  destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota; [|mret].
  destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota zeta; try mret.
  mlift g e Ep.
  repeat mstep.
Qed.
