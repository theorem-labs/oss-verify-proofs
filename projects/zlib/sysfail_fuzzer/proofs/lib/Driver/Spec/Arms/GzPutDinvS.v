(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzRunS SysState GzWriteRun GzWrite_m GzPut_m GzPutRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepS DinvKeepZ DinvKeepH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

Lemma wok_of_ok : forall g, GzCloseRunS.gzclose_ok g -> GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g.
Proof.
  intros g (_ & [[MR _]|[_ W]] & _) MW; [| exact W].
  rewrite MW in MR. unfold GzStateS.GZ_WRITE, GzStateS.GZ_READ in MR. discriminate MR.
Qed.

Lemma stage_len_J : forall cap kind, JAt 0 (@stageD PState bptr cap kind)
  (fun bs => Forall (fun b => 0 <= b < 256) bs /\ (length bs <= N.to_nat cap)%nat).
Proof.
  intros cap kind. unfold stageD, DslPrimD.ret. eapply JAt_bind0; [exact (choice_J 3)|]. intros pick _.
  eapply JAt_bind0 with (V := fun r => forall bs, r = Some bs -> Forall (fun b => 0 <= b < 256) bs /\ (length bs <= N.to_nat cap)%nat).
  - destruct (_ && _)%bool.
    + eapply JAt_bind0; [exact (hget_J kind)|]. intros g Hg. destruct g as [[s e]|]; [| apply JAt_ret; discriminate].
      destruct (h_p e) as [o|] eqn:Ep; [| apply JAt_ret; discriminate]. cbv zeta. apply JAt_ret.
      intros bs E. injection E as <-. unfold zfirstn. split; [apply bytes_ok_firstn; exact (proj2 (Hg s e eq_refl) o Ep)|].
      rewrite length_firstn. destruct (Z.ltb_spec (Z.of_N cap) (h_n e)); cbv beta iota; lia.
    + apply JAt_ret. discriminate.
  - intros r Hr. destruct r as [bs|]; [apply JAt_ret; exact (Hr bs eq_refl)|].
    destruct (pick =? 1)%N; [exact (take_J cap)|].
    eapply JAt_bind0; [exact (bounded_J cap)|]. intros n Hn. cbv beta in Hn. destruct (n =? 0)%N; [apply JAt_ret; split; [constructor| cbn; lia]|].
    eapply JAt_conseq; [exact (fill_J n)| lia| intros a [Ha Hl]; split; [exact Ha| lia]].
Qed.

Lemma cstr_bytes_J : forall cap, JAt 0 (dsl_cstr (T:=zt) (H:=zobj) raw_malloc Lz cap)
  (fun so => forall cs, so = Some cs -> Forall (fun b => 0 <= b < 256) cs).
Proof.
  intros cap. unfold dsl_cstr. eapply JAt_bind0; [exact (take_J cap)|]. intros p _.
  eapply JAt_conseq; [exact (dup_J p 1)| lia|]. intros q Hq cs E. rewrite (Hq cs E).
  apply Forall_app. split.
  - apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (b & <- & _). unfold byte_of.
    change 255 with (Z.ones 8). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound b (2^8) ltac:(lia)). lia.
  - assert (R : repeatN 1 0 = [0]) by reflexivity. rewrite R. constructor; [lia| constructor].
Qed.

Lemma cstr_bytes : forall s, Forall (fun b => 0 <= b < 256) s -> Forall (fun b => 0 <= b < 256) (GzPutArmsS.cstr_before_nul s).
Proof.
  induction s as [|b t IH]; intros H; cbn [GzPutArmsS.cstr_before_nul]; [constructor|].
  inversion H as [|b' t' Hb Ht]; subst. destruct (b =? 0); [constructor| constructor; [exact Hb| exact (IH Ht)]].
Qed.

Lemma ad_step_46 : GzPutRun.gzputc_run_stmt ->
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d)
    (@GzPutArmsS.op_gz_putc PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros HRUN d0 s (D0 & R0 & HPRE).
  pose proof (proj1 (proj2 HPRE)) as O0. pose proof (DPRE_sys d0 HPRE) as SW0.
  enough (H : dT (fun d => d = d0) (@GzPutArmsS.op_gz_putc PState bptr raw_malloc raw_free ps_so set_so_ps) (fun _ d => dinv d))
    by exact (H d0 s eq_refl).
  pose proof (WK_start d0 D0 O0 R0) as WK0.
  unfold GzPutArmsS.op_gz_putc, DslPrimD.ret, znote, GzPutArmsS.gz_of.
  eapply (stepWK _ _ 0 0 d0 d0 _ _ WK0 ltac:(lia) (hgetok_J K_GZ) (KB_hget K_GZ)). intros w d1 Hw WK1.
  eapply (stepWK _ _ 0 (0 + 0) d0 d1 _ _ WK1 ltac:(lia) u16_J KB_u16). intros c d2 _ WK2.
  destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact (proj1 (proj1 (proj1 WK2)))].
  destruct (Hw slot e eq_refl) as (HN & _ & HOK).
  destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:HP; cbv beta iota;
    try (apply dT_ret; intros d ->; exact (proj1 (proj1 (proj1 WK2)))).
  pose proof (HRUN g GzPutArmsS.GZ_ADDR_ANY c (wok_of_ok g (HOK g eq_refl))) as RUN.
  assert (LOG : gzlogD 16 ZHooksD.G0 (fun hk => GzPut_m.gzputc_m hk g GzPutArmsS.GZ_ADDR_ANY c))
    by exact (gzlogD_of_events 16 ZHooksD.G0 _ _ _ ltac:(lia) (gzrunE_of_runS _ _ _ _ _ _ RUN)).
  eapply (zliftSW 16 ZHooksD.G0); [exact (proj1 WK2)| exact (WK_sys _ _ _ WK2 SW0)| lia| unfold ARM_TICKS_MAX; lia| exact LOG|].
  intros [r g'] d3 W3. cbv beta iota. apply TJ_of_W in W3.
  change (@GzPutArmsS.gz_hstore PState bptr slot K_GZ (ZO_gz g') (h_n e)) with (@hstore PState bptr slot K_GZ (ZO_gz g') (h_n e)).
  eapply hstoreT; [exact W3| unfold K_GZ; lia| exact HN| unfold hbytes_ok; cbn [h_p]; intros bs0 [E0|E0]; discriminate E0|].
  intros d4 T4. cbv beta.
  eapply noteT; [exact T4| unfold ARM_TICKS_MAX; lia|]. intros d5 T5. cbv beta.
  exact (retT _ _ _ _ T5).
Qed.

Lemma ad_step_47 : GzPutRun.gzputs_run_stmt ->
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d)
    (@GzPutArmsS.op_gz_puts PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros HRUN d0 s (D0 & R0 & HPRE).
  pose proof (proj1 (proj2 HPRE)) as O0. pose proof (DPRE_sys d0 HPRE) as SW0.
  enough (H : dT (fun d => d = d0) (@GzPutArmsS.op_gz_puts PState bptr raw_malloc raw_free ps_so set_so_ps) (fun _ d => dinv d))
    by exact (H d0 s eq_refl).
  pose proof (WK_start d0 D0 O0 R0) as WK0.
  unfold GzPutArmsS.op_gz_puts, DslPrimD.ret, znote, GzPutArmsS.gz_of.
  eapply (stepWK _ _ 0 0 d0 d0 _ _ WK0 ltac:(lia) (hgetok_J K_GZ) (KB_hget K_GZ)). intros w d1 Hw WK1.
  eapply (stepWK _ _ 0 (0 + 0) d0 d1 _ _ WK1 ltac:(lia) (cstr_bytes_J 4096) (KB_cstr 4096)). intros so d2 Hso WK2.
  destruct w as [[slot e]|]; cbv beta iota; [| destruct so; apply dT_ret; intros d ->; exact (proj1 (proj1 (proj1 WK2)))].
  destruct (Hw slot e eq_refl) as (HN & _ & HOK).
  destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:HP; cbv beta iota;
    try (destruct so; apply dT_ret; intros d ->; exact (proj1 (proj1 (proj1 WK2)))).
  destruct so as [cs|]; cbv beta iota; [| apply dT_ret; intros d ->; exact (proj1 (proj1 (proj1 WK2)))].
  pose proof (HRUN g GzPutArmsS.GZ_ADDR_ANY (GzPutArmsS.cstr_before_nul cs) (wok_of_ok g (HOK g eq_refl))
                (cstr_bytes cs (Hso cs eq_refl))) as RUN.
  assert (LOG : gzlogD 8 ZHooksD.G0 (fun hk => GzPut_m.gzputs_m hk g GzPutArmsS.GZ_ADDR_ANY (GzPutArmsS.cstr_before_nul cs)))
    by exact (gzlogD_of_events 8 ZHooksD.G0 _ _ _ ltac:(lia) (gzrunE_of_runS _ _ _ _ _ _ RUN)).
  eapply (zliftSW 8 ZHooksD.G0); [exact (proj1 WK2)| exact (WK_sys _ _ _ WK2 SW0)| lia| unfold ARM_TICKS_MAX; lia| exact LOG|].
  intros [r g'] d3 W3. cbv beta iota. apply TJ_of_W in W3.
  change (@GzPutArmsS.gz_hstore PState bptr slot K_GZ (ZO_gz g') (h_n e)) with (@hstore PState bptr slot K_GZ (ZO_gz g') (h_n e)).
  eapply hstoreT; [exact W3| unfold K_GZ; lia| exact HN| unfold hbytes_ok; cbn [h_p]; intros bs0 [E0|E0]; discriminate E0|].
  intros d4 T4. cbv beta.
  eapply noteT; [exact T4| unfold ARM_TICKS_MAX; lia|]. intros d5 T5. cbv beta.
  exact (retT _ _ _ _ T5).
Qed.

Lemma ad_step_45 : GzPutRun.gzfwrite_run_stmt -> forall sc_io_addr : Z,
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d)
    (@GzPutArmsS.op_gz_fwrite PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc_io_addr).
Proof.
  intros HRUN sc_io_addr d0 s (D0 & R0 & HPRE).
  pose proof (proj1 (proj2 HPRE)) as O0. pose proof (DPRE_sys d0 HPRE) as SW0.
  enough (H : dT (fun d => d = d0)
                (@GzPutArmsS.op_gz_fwrite PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc_io_addr)
                (fun _ d => dinv d))
    by exact (H d0 s eq_refl).
  pose proof (WK_start d0 D0 O0 R0) as WK0.
  unfold GzPutArmsS.op_gz_fwrite, DslPrimD.ret, znote, GzPutArmsS.gz_of.
  eapply (stepWK _ _ 0 0 d0 d0 _ _ WK0 ltac:(lia) (hgetok_J K_GZ) (KB_hget K_GZ)). intros w d1 Hw WK1.
  eapply (stepWK _ _ 0 (0 + 0) d0 d1 _ _ WK1 ltac:(lia) (stage_len_J SC_IO K_RAW) (KB_stage SC_IO K_RAW)).
  intros bs d2 [Hbs Hlen] WK2.
  eapply (stepWK _ _ 0 (0 + 0 + 0) d0 d2 _ _ WK2 ltac:(lia) (choice_J 17) (KB_choice 17)). intros size0 d3 Hsz WK3. cbv beta in Hsz.
  eapply (stepWK _ _ 0 (0 + 0 + 0 + 0) d0 d3 _ _ WK3 ltac:(lia) flag_J KB_flag). intros ov d4 _ WK4.
  cbv zeta.
  destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact (proj1 (proj1 (proj1 WK4)))].
  destruct (Hw slot e eq_refl) as (HN & _ & HOK).
  destruct (h_p e) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:HP; cbv beta iota;
    try (apply dT_ret; intros d ->; exact (proj1 (proj1 (proj1 WK4)))).
  pose proof (wok_of_ok g (HOK g eq_refl)) as WOK.
  assert (HL : 0 <= Z.of_nat (length bs) <= 32768) by (unfold SC_IO in Hlen; lia).
  assert (HS : (size0 < 17)%N) by (apply Hsz; discriminate).
  assert (LOG : gzlogD 8 ZHooksD.G0 (fun hk => GzPut_m.gzfwrite_m hk g sc_io_addr bs
                  (if ov then 4294967297 else Z.of_N size0)
                  (if ov then 4294967296 else if Z.of_N size0 =? 0 then Z.of_nat (length bs) else Z.of_nat (length bs) / Z.of_N size0))).
  { apply (gzlogD_of_events 8 ZHooksD.G0 _ (GzStateS.gz_blks g) [] ltac:(lia)). eapply gzrunE_of_runS. apply HRUN; [exact WOK| | | |].
    - destruct ov; lia.
    - destruct ov; [lia|]. destruct (Z.eqb_spec (Z.of_N size0) 0) as [S0|S0]; [lia|].
      pose proof (Z.div_pos (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia) ltac:(lia)).
      pose proof (Z.mul_div_le (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia)). nia.
    - destruct ov; [right; left; lia|]. destruct (Z.eqb_spec (Z.of_N size0) 0) as [S0|S0]; [left; exact S0|].
      right; right. pose proof (Z.mul_div_le (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia)). lia.
    - destruct ov; [lia|]. destruct (Z.eqb_spec (Z.of_N size0) 0) as [S0|S0]; [lia|].
      intros _. pose proof (Z.mul_div_le (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia)).
      split; [unfold GzWrite_m.zlen; lia| exact Hbs]. }
  eapply (zliftSW 8 ZHooksD.G0); [exact (proj1 WK4)| exact (WK_sys _ _ _ WK4 SW0)| lia| unfold ARM_TICKS_MAX; lia| exact LOG|].
  intros [r g'] d5 W5. cbv beta iota. apply TJ_of_W in W5.
  change (@GzPutArmsS.gz_hstore PState bptr slot K_GZ (ZO_gz g') (h_n e)) with (@hstore PState bptr slot K_GZ (ZO_gz g') (h_n e)).
  eapply hstoreT; [exact W5| unfold K_GZ; lia| exact HN| unfold hbytes_ok; cbn [h_p]; intros bs0 [E0|E0]; discriminate E0|].
  intros d6 T6. cbv beta.
  eapply noteT; [exact T6| unfold ARM_TICKS_MAX; lia|]. intros d7 T7. cbv beta.
  exact (retT _ _ _ _ T7).
Qed.
