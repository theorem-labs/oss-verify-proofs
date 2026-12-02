(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzRunFacts GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzFlushM GzWrite_m GzWriteRun GzWriteTotPf GzPutRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS StrError GzReadM GzReadFuel GzReadRunPf GzqS GzqM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate InflateState InflateSync.
From Stdlib Require Import Lia.
Import ListNotations.
Open Scope Z_scope.

 
Lemma gz_msg_free_totL : forall garb g (R : unit -> Prop), R tt ->
  GzRunFacts.gz_totL garb (fun hk => GzErrorS.gz_msg_free_h hk g) R.
Proof.
  intros garb g R HR. unfold GzErrorS.gz_msg_free_h, gz_msg_freed.
  destruct (gz_msg g) as [|b s]; cbv beta iota; [apply GzRunFacts.gz_totL_ret; exact HR |].
  destruct (gz_err g =? Z_MEM_ERROR); [apply GzRunFacts.gz_totL_ret; exact HR |].
  apply GzRunFacts.gz_totL_free. exact HR.
Qed.

 
Theorem gzrewind_totL : forall garb g,
  GzRunFacts.gz_totL garb (fun hk => GzSeekM.gzrewind_m hk g) (fun _ => True).
Proof.
  intros garb g. unfold GzSeekM.gzrewind_m.
  destruct (GzSeekM.gzrewind_ok g); [| apply GzRunFacts.gz_totL_ret; exact I].
  apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True).
  - apply GzRunFacts.gz_totL_lseek. intros _; exact I.
  - intros r _. destruct (r =? -1); [apply GzRunFacts.gz_totL_ret; exact I |].
    apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True).
    + apply gz_msg_free_totL. exact I.
    + intros ? _. apply GzRunFacts.gz_totL_ret. exact I.
Qed.

 
Theorem gzseek_totL : forall garb g offset whence,
  GzRunFacts.gz_totL garb (fun hk => GzSeekM.gzseek_m hk g offset whence) (fun _ => True).
Proof.
  intros garb g offset whence. unfold GzSeekM.gzseek_m, GzSeekM.gzseek64_m.
  destruct (GzSeekM.gzseek64_plan g offset whence) as [| disp pos | pos | pos].
  - apply GzRunFacts.gz_totL_ret. exact I.
  - apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True).
    + apply GzRunFacts.gz_totL_lseek. intros _; exact I.
    + intros r _. destruct (r =? -1); [apply GzRunFacts.gz_totL_ret; exact I |].
      apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True).
      * apply gz_msg_free_totL. exact I.
      * intros ? _. apply GzRunFacts.gz_totL_ret. exact I.
  - apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True).
    + apply gzrewind_totL.
    + intros [rr g1] _. destruct (rr =? -1); apply GzRunFacts.gz_totL_ret; exact I.
  - apply GzRunFacts.gz_totL_ret. exact I.
Qed.

 
Theorem gzflush_totL : forall g flush, (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
  GzRunFacts.gz_totL ZHooksD.G0 (fun hk => GzFlushM.gzflush_m hk g flush) (fun _ => True).
Proof.
  intros g flush HW. unfold GzFlushM.gzflush_m.
  destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))) eqn:E;
    [apply GzRunFacts.gz_totL_ret; exact I |].
  apply orb_false_iff in E. destruct E as [E1 _]. apply negb_false_iff, Z.eqb_eq in E1.
  pose proof (HW E1) as W.
  apply GzRunFacts.gz_totL_bind
    with (R1 := fun g1 => GzWriteRun.gz_wokw g1 /\ gz_path g1 = gz_path g /\ gz_skip g1 = gz_skip g).
  - exact (GzPutRunPf.err0_totL g W).
  - intros g1 (W1 & _ & _).
    destruct ((flush <? 0) || (GzWrite_m.ZW_FINISH <? flush)) eqn:F; [apply GzRunFacts.gz_totL_ret; exact I |].
    apply orb_false_iff in F. destruct F as [F1 F2]. apply Z.ltb_ge in F1. apply Z.ltb_ge in F2.
    apply GzRunFacts.gz_totL_bind with (R1 := fun p : Z * gzst => GzWriteRun.gz_wokw (snd p)).
    + destruct (gz_skip g1 =? 0) eqn:S; [apply GzRunFacts.gz_totL_ret; exact W1 |].
      apply GzRunFacts.gz_totL_weaken with (R := GzWriteRun.wtot g1); [intros r Hr; exact (proj1 Hr) |].
      apply GzWriteTotPf.gz_zero_tot; [exact W1 |].
      pose proof W1 as ((_ & _ & _ & _ & SK & _) & _). apply Z.eqb_neq in S. lia.
    + intros [r g2] W2. cbn [snd] in W2. cbv beta iota.
      destruct (negb (gz_skip g1 =? 0) && (r =? -1)); [apply GzRunFacts.gz_totL_ret; exact I |].
      apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True).
      * eapply GzRunFacts.gz_totL_weaken; [intros ? _; exact I |].
        apply GzWriteTotPf.gz_comp_tot; [exact W2 | unfold GzWrite_m.ZW_FINISH in F2; lia].
      * intros [r3 g3] _. cbv beta iota. apply GzRunFacts.gz_totL_ret. exact I.
Qed.




#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).

Ltac tot_if := match goal with |- GzRunFacts.gz_totL _ (fun _ => if ?c then _ else _) _ => destruct c end.
Ltac tot_ret := apply GzRunFacts.gz_totL_ret; exact I.

 
Lemma gz_totL_noop : forall {A} garb (m : GH -> SMG A) (R : A -> Prop),
  (forall gh, exists a, m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh) /\ R a) -> GzRunFacts.gz_totL garb m R.
Proof.
  intros A garb m R H gh. destruct (H gh) as (a & E & HR). exists a, gh, [].
  split; [exact E|]. split; [reflexivity|]. split; [constructor | exact HR].
Qed.

Lemma path_ok_eq : forall g g', gz_path g' = gz_path g -> GzPathS.gz_path_ok g -> GzPathS.gz_path_ok g'.
Proof. intros g g' E H. unfold GzPathS.gz_path_ok in *. rewrite E. exact H. Qed.

 
Lemma init2_totL : forall garb zc wb,
  GzRunFacts.gz_totL garb (fun hk => Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z hk) zc wb)
    (fun _ => True).
Proof.
  intros garb zc wb. unfold Inflate.inflateInit2_m. cbv zeta.
  apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True).
  - apply GzRunFacts.gz_totL_zalloc; [| exact I | intros t; exact I].
    intros b. apply GzReadRunPf.req_ok_le. unfold ZHooksD.req_zc, InflateState.SIZEOF_inflate_state.
    vm_compute. split; discriminate.
  - intros [[b gf]|] _; cbv beta iota; [| tot_ret].
    apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True).
    + apply gz_totL_noop. intros gh. cbv beta.
      match goal with |- exists a, Inflate.inflateReset2 ?iv ?h ?s ?z ?w ?st = _ /\ _ =>
        destruct (GzReadRunPf.reset2_nowin iv h s z w st eq_refl) as (r & E & _) end.
      exists r. split; [exact E | exact I].
    + intros [[s1 z1] ret] _. cbv beta iota.
      destruct (negb (ret =? ZIface.Z_OK)); [| tot_ret].
      apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [apply GzRunFacts.gz_totL_zfree; exact I |].
      intros ? _. tot_ret.
Qed.

 
Lemma resetH_totL : forall garb st z,
  GzRunFacts.gz_totL garb (fun hk => InflateSync.inflateResetH_m (ZHooksS.gh_z hk) st z) (fun _ => True).
Proof.
  intros garb st z. unfold InflateSync.inflateResetH_m, InflateSync.inflateResetH.
  destruct (Inflate.inflateStateCheck st); [tot_ret |].
  apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True).
  - destruct (negb (InflateState.is_wbits st =? InflateState.is_reqbits st)); [| tot_ret].
    apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True).
    + destruct (InflateState.is_window_blk st) as [b|]; [| tot_ret].
      apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [apply GzRunFacts.gz_totL_zfree; exact I |].
      intros ? _. tot_ret.
    + intros ? _. tot_ret.
  - intros ? _. cbv zeta. tot_ret.
Qed.

Lemma inf_reset_totL : forall garb g, GzRunFacts.gz_totL garb (fun hk => GzReadM.gz_inf_reset hk g) (fun _ => True).
Proof.
  intros garb g. unfold GzReadM.gz_inf_reset.
  destruct (gz_strm g); try tot_ret.
  apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [apply resetH_totL |].
  intros [[st' z'] rc] _. cbv beta iota. tot_ret.
Qed.

Lemma free_opt_totL : forall garb b, GzRunFacts.gz_totL garb (fun hk => GzReadM.gz_free_opt hk b) (fun _ => True).
Proof. intros garb [b|]; unfold GzReadM.gz_free_opt; [apply GzRunFacts.gz_totL_free; exact I | tot_ret]. Qed.

 
Lemma load_loop_totL : forall garb fuel fd len acc,
  GzRunFacts.gz_totL garb (fun hk => GzReadM.gz_load_loop hk fuel fd len acc) (fun _ => True).
Proof.
  intros garb fuel. induction fuel as [|f IH]; intros fd len acc; cbn [GzReadM.gz_load_loop]; [tot_ret |].
  cbv zeta. apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [apply GzRunFacts.gz_totL_read; intros _; exact I |].
  intros [ret bytes] _. cbv beta iota. tot_if; [tot_ret |]. tot_if; [apply IH | tot_ret].
Qed.

 
Lemma err_strerror_totL : forall garb h err e, GzPathS.gz_path_ok h ->
  GzRunFacts.gz_totL garb (fun hk => GzErrorS.gz_error_h hk h err (Some (StrError.strerror_m e)))
    (fun h2 => GzPathS.gz_path_ok h2).
Proof.
  intros garb h err e HP. eapply GzRunFacts.gz_totL_weaken; [| apply GzPutRunPf.gz_error_totL].
  - intros h2 (alloc & ->). apply (path_ok_eq h); [apply GzPutRunPf.errm_path | exact HP].
  - intros s E b. injection E as <-. apply GzReadRunPf.req_ok_msg; [exact HP | apply GzReadRunPf.strerror_short].
Qed.

Lemma load_m_totL : forall garb g len, GzPathS.gz_path_ok g ->
  GzRunFacts.gz_totL garb (fun hk => GzReadM.gz_load_m strerr gzerr hk g len) (fun _ => True).
Proof.
  intros garb g len HP. unfold GzReadM.gz_load_m. cbv zeta.
  apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [apply GzRunFacts.gz_totL_set_errno; exact I |].
  intros ? _. apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [apply load_loop_totL |].
  intros [ret bytes] _. cbv beta iota. tot_if; [| tot_if; tot_ret].
  apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [apply GzRunFacts.gz_totL_errno; intros _; exact I |].
  intros e _. tot_if; [tot_if; [tot_ret |] |];
    (apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True);
     [eapply GzRunFacts.gz_totL_weaken; [intros ? _; exact I | apply err_strerror_totL; apply (path_ok_eq g); [reflexivity | exact HP]]
     | intros ? _; tot_ret]).
Qed.

Lemma avail_m_totL : forall garb g, GzPathS.gz_path_ok g ->
  GzRunFacts.gz_totL garb (fun hk => GzReadM.gz_avail_m strerr gzerr hk g) (fun _ => True).
Proof.
  intros garb g HP. unfold GzReadM.gz_avail_m.
  tot_if; [tot_ret |]. tot_if; [tot_ret |].
  destruct (gz_in g) as [[bi ii]|]; [| tot_ret]. cbv zeta.
  apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True).
  - apply load_m_totL. apply (path_ok_eq g); [reflexivity | exact HP].
  - intros [[rc bytes] g1] _. cbv beta iota zeta. tot_if; tot_ret.
Qed.

 
Lemma look_alloc_totL : forall garb g, 8 <= gz_want g <= 65536 -> GzPathS.gz_path_ok g ->
  GzRunFacts.gz_totL garb (fun hk => GzReadM.gz_look_alloc gzerr hk g) (fun r => GzPathS.gz_path_ok (snd r)).
Proof.
  intros garb g W HP. unfold GzReadM.gz_look_alloc.
  tot_if; [apply GzRunFacts.gz_totL_ret; exact HP |]. cbv zeta.
  assert (W2 : (2 * gz_want g) mod 4294967296 = 2 * gz_want g) by (apply Z.mod_small; lia).
   
  assert (FAIL : forall h s, gz_path h = gz_path g -> (length s <= 40)%nat ->
            GzRunFacts.gz_totL garb (fun hk =>
              ZIface.sbind (GzErrorS.gz_error_h hk h Z_MEM_ERROR (Some s)) (fun g2 => ZIface.sret (false, g2)))
              (fun r => GzPathS.gz_path_ok (snd r))).
  { intros h s Ph Ls. apply GzRunFacts.gz_totL_bind with (R1 := fun h2 => GzPathS.gz_path_ok h2).
    - eapply GzRunFacts.gz_totL_weaken; [| apply GzPutRunPf.gz_error_totL].
      + intros h2 (alloc & ->). apply (path_ok_eq g); [rewrite GzPutRunPf.errm_path; exact Ph | exact HP].
      + intros s' E b. injection E as <-. apply GzReadRunPf.req_ok_msg;
          [apply (path_ok_eq g); [exact Ph | exact HP] | exact Ls].
    - intros h2 P2. apply GzRunFacts.gz_totL_ret. exact P2. }
  apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True).
  { apply GzRunFacts.gz_totL_malloc; [| exact I | intros t; exact I].
    intros b. apply GzReadRunPf.req_ok_le. lia. }
  intros ri _. apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True).
  { apply GzRunFacts.gz_totL_malloc; [| exact I | intros t; exact I].
    intros b. apply GzReadRunPf.req_ok_le. rewrite W2. lia. }
  intros ro _.
  destruct ri as [[bi fi]|]; destruct ro as [[bo fo]|]; cbv beta iota zeta.
  1: { apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [apply init2_totL |].
       intros [ost zr] _. cbv beta iota. destruct ost as [st|].
       - apply GzRunFacts.gz_totL_ret. cbn [snd]. apply (path_ok_eq g); [reflexivity | exact HP].
       - apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [apply GzRunFacts.gz_totL_free; exact I |].
         intros ? _. apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [apply GzRunFacts.gz_totL_free; exact I |].
         intros ? _. apply FAIL; [reflexivity | apply Nat.leb_le; reflexivity]. }
  all: apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [apply free_opt_totL |].
  all: intros ? _; apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [apply free_opt_totL |].
  all: intros ? _; apply FAIL; [reflexivity | apply Nat.leb_le; reflexivity].
Qed.

Lemma look_m_totL : forall garb g, 8 <= gz_want g <= 65536 -> GzPathS.gz_path_ok g ->
  GzRunFacts.gz_totL garb (fun hk => GzReadM.gz_look_m strerr gzerr hk g) (fun _ => True).
Proof.
  intros garb g W HP. unfold GzReadM.gz_look_m.
  apply GzRunFacts.gz_totL_bind with (R1 := fun r => GzPathS.gz_path_ok (snd r)); [apply look_alloc_totL; assumption |].
  intros [ok g1] P1. cbn [snd] in P1. cbv beta iota zeta.
  tot_if; [tot_ret |]. tot_if.
  - tot_if.
    + apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [apply avail_m_totL; exact P1 |].
      intros [rc g2] _. cbv beta iota. tot_if; [tot_ret |]. tot_if; [tot_ret |].
      apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [apply inf_reset_totL | intros ? _; tot_ret].
    + apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [apply inf_reset_totL | intros ? _; tot_ret].
  - apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [apply avail_m_totL; exact P1 |].
    intros [rc g2] _. cbv beta iota zeta. tot_if; [tot_ret |]. tot_if; [tot_ret |]. tot_if; [| tot_ret].
    apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [apply inf_reset_totL | intros ? _; tot_ret].
Qed.

Theorem gzdirect_totL : forall garb g, (GzqS.gzdirect_looks g = true -> GzReadM.gz_rhinv g) ->
  GzRunFacts.gz_totL garb (fun hk => GzqM.gzdirect_hm hk g) (fun _ => True).
Proof.
  intros garb g HL. unfold GzqM.gzdirect_hm.
  apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [| intros ? _; tot_ret].
  destruct (GzqS.gzdirect_looks g) eqn:E; [| tot_ret].
  pose proof (HL eq_refl) as RH. pose proof (GzReadM.gz_rhinv_path g RH) as HP.
  destruct RH as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & _).
  apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [| intros ? _; tot_ret].
  unfold GzReadFuel.rd_look. cbv beta. apply look_m_totL; [exact W | exact HP].
Qed.
