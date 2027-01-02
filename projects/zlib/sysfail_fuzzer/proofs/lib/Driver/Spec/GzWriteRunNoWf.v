(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState RefDeflateRel Deflate DeflateGz GzHeader DeflateHdrpDef Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzDinvFacts GzRunFacts GzErrorRun GzErrorS StrError
  GzWriteRunPf GzCompRunPf GzPathS SysState ZHooksS GzRunS GzBoundS GzWritePf GzRunNoWf GzCompRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

Module GW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.
Module GzWdir_q2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWdir_q2.
Module GzWdir_q3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWdir_q3.
Module GzWbuf_p2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWbuf_p2.
Module GzWbuf_p3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWbuf_p3.
Module GzWdir_p4 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWdir_p4.
Module GzWrun_q1 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWrun_q1.
Module P2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWdir_q2.
Module W3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWbuf_p3.
Module Q1 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWrun_q1.

Ltac s32c := unfold gz_s32; split; [apply Z.leb_le | apply Z.ltb_lt]; reflexivity.

 
 

Definition gz_write_run_stmt_nowf : Prop :=
  forall g a src len, GzWriteRun.gz_wokw g -> 0 < len < 2^31 -> len <= zlen src -> byte_list src ->
    GzRunNoWf.gz_runS_nowf 8 8 ZHooksD.G0
      (fun hk => gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len) (gz_blks g)
      (fun r kept => GzWriteRun.wrel g r kept /\ 0 <= fst r <= len).

Definition gzwrite_run_stmt_nowf : Prop :=
  forall g a src len, (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) -> 0 <= len < 2^32 ->
    (len < 2^31 -> len <= zlen src /\ byte_list src) ->
    GzRunNoWf.gz_runS_nowf 8 8 ZHooksD.G0
      (fun hk => gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len) (gz_blks g)
      (fun r kept => (gz_mode g = GZ_WRITE -> GzWriteRun.wrel g r kept)
                     /\ (gz_mode g <> GZ_WRITE -> r = (0, g) /\ Permutation (gz_blks g) kept)
                     /\ 0 <= fst r <= len).

 
 

 
Lemma gz_error_none_runL_nowf : forall garb g err own,
  (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg) ->
  Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => GzErrorS.gz_error_h hk g err None) own
    (fun g1 kept => Permutation (gz_blks g1) kept /\ g1 = gz_error_m g err None None).
Proof.
  intros garb g err own HA P. unfold GzErrorS.gz_error_h.
  eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 0) (0 + 0) 0 0); [lia | lia | intros a k H; exact H |].
  apply (GzRunNoWf.gz_runL_bind_nowf 0 0 0 0) with (R1 := fun _ kept => Permutation (GzErrorRun.gz_blks_nomsg g) kept); [lia | |].
  - unfold GzErrorS.gz_msg_free_h, gz_msg_freed. pose proof (GzErrorRun.gz_blks_msg g) as PM.
    destruct (gz_msg g) as [|b s] eqn:EM; cbv beta iota.
    + cbn [GzErrorRun.msgblk app] in PM. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
      eapply perm_trans; [apply Permutation_sym; exact PM | exact P].
    + destruct (gz_err g =? Z_MEM_ERROR) eqn:EE.
      * apply Z.eqb_eq in EE. pose proof (HA EE) as X. discriminate X.
      * cbn [GzErrorRun.msgblk app] in PM.
        assert (P2 : Permutation own (b :: GzErrorRun.gz_blks_nomsg g)) by (eapply perm_trans; [apply Permutation_sym; exact P | exact PM]).
        apply GzRunNoWf.gz_runL_free_nowf.
        -- eapply Permutation_in; [apply Permutation_sym; exact P2 | left; reflexivity].
        -- pose proof (GzRunFacts.gz_rem1_perm_cong b _ _ P2) as P3. cbn [GzRunS.gz_rem1] in P3. rewrite N.eqb_refl in P3.
           apply Permutation_sym. exact P3.
  - intros [] kept PK. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split.
    + cbn [gz_error_m]. eapply perm_trans; [apply GzErrorRun.blks_errmsg | exact PK].
    + reflexivity.
Qed.

 
Lemma runL_ext_nowf : forall {A} n j garb (m1 m2 : GH -> SMG A) own R, (forall hk, m1 hk = m2 hk) ->
  GzRunNoWf.gz_runL_nowf n j garb m2 own R -> GzRunNoWf.gz_runL_nowf n j garb m1 own R.
Proof. intros A n j garb m1 m2 own R E H gh. rewrite (E (ZHooksS.hooksS garb)). exact (H gh). Qed.

 
Lemma wbuf_runLd_nowf : forall fuel g src len put own,
  GzWriteRun.gz_wokw g -> gz_size g <> 0 -> Permutation (gz_blks g) own ->
  0 < len <= put -> len <= zlen src -> byte_list src ->
  GzRunNoWf.gz_runLd_nowf (GzWbuf_p2.wbt put) 1 ZHooksD.G0
    (fun hk => wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel g src len put) own (GzWbuf_p2.wb_rel g own put).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g src len put own WW NZ P L SL BS.
  { cbn [wbuf_loop]. apply GzCompRunNoWf.runLd_ret_nowf; [unfold GzWbuf_p2.wbt; cbn [fst]; rewrite Z.ltb_irrefl; lia | lia |].
    split; [exact WW|]. split; [exact P|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (fun H => H)|]. split; [cbn [fst]; clear - L; lia|]. left. split; reflexivity. }
  cbn [wbuf_loop]. cbv zeta.
  set (g1 := if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g).
  set (have := ptr_off (gz_next_in g1) + gz_avail_in g1).
  set (copy := Z.min ((gz_size g1 - have) mod (UINT_MAX + 1)) len).
  set (g2 := gz_set_in (buf_set (gz_in g1) (splice (buf_bytes (gz_in g1)) have (zfirst copy src))) g1).
  set (g3 := gz_set_pos (SysState.s64 (gz_pos g2 + copy)) (gz_set_avail_in (gz_avail_in g2 + copy) g2)).
  destruct (GzWbuf_p2.wbuf_step g src len g1 have copy g2 g3 WW NZ (proj1 L) SL BS eq_refl eq_refl eq_refl eq_refl eq_refl)
    as (W3 & B3 & S3 & Z3 & C0 & R3).
  clearbody g3. clearbody g2. clearbody copy. clearbody have. clearbody g1.
  destruct (len - copy =? 0) eqn:L0.
  - cbv iota. apply GzCompRunNoWf.runLd_ret_nowf; [unfold GzWbuf_p2.wbt; cbn [fst]; rewrite Z.ltb_irrefl; lia | lia |].
    split; [exact W3|]. split; [rewrite B3; exact P|]. split; [exact S3|]. split; [exact Z3|].
    split; [cbn [snd]; rewrite R3; exact (fun H => H)|].
    split; [cbn [fst]; clear - L; lia|]. left. split; reflexivity.
  - apply Z.eqb_neq in L0. cbv iota.
    eapply (GzCompRunNoWf.runLd_bind_gen_nowf GzCompRunPf.ntz 1 (fun a b => GzWbuf_p2.wbt put b - GzCompRunPf.ntz a)
              (fun a => if fst a =? -1 then 0 else 1) (fun a => if fst a =? -1 then 1 else 0) (GzWbuf_p2.wbt put) 1);
      [intros; cbv beta; lia | lia | intros a; cbv beta; destruct (fst a =? -1); lia
      | apply GzCompRunNoWf.comp_m_nz_nowf; [exact W3 | unfold ZW_NO_FLUSH; lia | rewrite Z3; exact NZ | rewrite B3; exact P] |].
    intros [r g4] kept (W4 & P4 & C4 & D4). cbn [fst snd] in W4, P4, C4, D4.
    destruct C4 as (Es & Ez & _ & _ & _ & _ & _ & _ & Er & _).
    destruct D4 as [(R0 & ->)|(R0 & L4)]; subst r.
    + split; [cbv beta; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
      cbv beta iota. cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
      eapply GzCompRunNoWf.runLd_weaken_rel_nowf; [apply Z.le_refl | |
        apply IH; [exact W4 | rewrite Ez, Z3; exact NZ | exact P4 | clear - L C0 L0; lia
                  | rewrite GzWbuf_p2.zlen_zskip; [clear - C0 SL; lia | clear - C0; lia | clear - C0 SL; lia]
                  | unfold byte_list, zskip in *; apply GzWbuf_p2.Forall_skipn_w; exact BS]].
      intros r k' (Wr & Pr & Sr & Zr & Ror & Fr & Dr).
      split; [unfold GzCompRunPf.ntz; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
      split; [exact Wr|]. split; [exact Pr|]. split; [rewrite Sr, Es, S3; reflexivity|].
      split; [rewrite Zr, Ez, Z3; reflexivity|].
      split; [intros H; apply Ror, Er; rewrite R3; exact H|]. split; [exact Fr | exact Dr].
    + split; [cbv beta; cbn [fst]; rewrite Z.eqb_refl; lia|].
      cbv beta iota. cbn [fst]. rewrite Z.eqb_refl. cbv iota.
      assert (FR : 0 <= (if gz_again g4 =? 0 then 0 else put - (len - copy)) < put)
        by (destruct (gz_again g4 =? 0); clear - L C0 L0; lia).
      apply GzCompRunNoWf.runLd_ret_nowf; [| lia |].
      * unfold GzWbuf_p2.wbt, GzCompRunPf.ntz. cbn [fst]. rewrite Z.eqb_refl.
        replace ((if gz_again g4 =? 0 then 0 else put - (len - copy)) <? put) with true
          by (symmetry; apply Z.ltb_lt; exact (proj2 FR)). lia.
      * split; [exact W4|]. split; [exact P4|]. split; [rewrite Es, S3; reflexivity|].
        split; [rewrite Ez, Z3; reflexivity|]. split; [cbn [snd]; intros H; apply Er; rewrite R3; exact H|].
        cbn [fst]. split; [clear - FR; lia|].
        right. split; [exact (proj2 FR) | exact L4].
Qed.

 
Lemma ret_err_d_nowf : forall g0 ext0 own (ext : list Z) g1 kept,
  GzWdir_q2.dwok g1 ext /\ Permutation (gz_blks g1) kept /\ GzCompRunPf.cr g0 g1 /\ ext = zskip (gz_avail_in g0 - gz_avail_in g1) ext0
  /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1 ->
  GzRunNoWf.gz_runL_nowf 0 0 ZHooksD.G0 (fun _ => ZIface.sret (-1, g1, ext)) kept (GzWdir_q2.err_rel_d g0 ext0 own).
Proof.
  intros g0 ext0 own ext g1 kept (W & P & C & E & L). apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
  unfold GzWdir_q2.err_rel_d. cbn [fst snd].
  split; [exact W|]. split; [exact P|]. split; [exact C|]. split; [exact E|]. split; [reflexivity | exact L].
Qed.

 
Lemma dloop_runL_d_nowf : forall fuel g ext flush ret own, GzWdir_q2.dwok g ext -> 0 <= flush <= 5 ->
  GzRunNoWf.gz_runL_nowf 0 0 ZHooksD.G0 (fun hk => dloop hk fuel g ext flush ret) own
    (fun r kept => kept = own /\ GzWdir_q2.ddr g ext (snd (fst r)) (snd r)).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g ext flush ret own DW FL.
  - cbn [dloop]. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity | apply GzWdir_q2.ddr_refl; exact DW].
  - cbn [dloop].
    eapply GzCompRunNoWf.bind00_nowf with (R1 := fun og kept => kept = own /\ GzCompRunPf.wo_rel g (snd og)).
    { destruct (_ || _).
      - apply GzCompRunNoWf.wr_out_runL_nowf.
        pose proof (proj1 DW) as (_ & _ & _ & DR & _ & _ & _ & _ & Z0 & ZN).
        destruct (Z.eq_dec (gz_size g) 0) as [E|E].
        + destruct (Z0 E) as (_ & O0 & _). rewrite O0. apply Forall_nil.
        + destruct (ZN E) as (_ & _ & D1 & D0). destruct DR as [DZ|DZ].
          * destruct (D0 DZ) as (bo & os & _ & _ & _ & EO & _ & BO & _). rewrite EO. exact BO.
          * destruct (D1 DZ) as (O0 & _). rewrite O0. apply Forall_nil.
      - apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity | left; reflexivity]. }
    intros [ok g1] kept (-> & WR). cbn [snd] in WR. cbv beta iota.
    pose proof (GzWdir_q2.wo_keep_d g g1 ext DW WR) as D1.
    destruct ok; cbn [negb].
    2: { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity | exact D1]. }
    change (if gz_avail_out g1 =? 0 then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g1) g1))
            else g1) with (GzCompRunPf.ao_fix g1).
    pose proof (GzWdir_q2.ddr_trans _ _ _ _ _ _ D1 (GzWdir_q2.ao_keep_d g1 ext (proj1 D1))) as D2.
    destruct (defl_step (GzCompRunPf.ao_fix g1) ext flush) as [[[g3 ext3] rc] made] eqn:ED.
    pose proof (GzWdir_q2.ds_keep_d (GzCompRunPf.ao_fix g1) ext flush g3 ext3 rc made (proj1 D2) FL ED) as D3.
    pose proof (GzWdir_q2.ddr_trans _ _ _ _ _ _ D2 D3) as D4.
    destruct (rc =? ZW_STREAM_ERROR).
    { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity | exact D4]. }
    destruct (made =? 0).
    { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity | exact D4]. }
    eapply GzRunNoWf.gz_runL_weaken_nowf; [apply Z.le_refl | apply Z.le_refl | | apply (IH g3 ext3 flush rc own (proj1 D4) FL)].
    intros a k (E1 & D5). split; [exact E1 | exact (GzWdir_q2.ddr_trans _ _ _ _ _ _ D4 D5)].
Qed.

 
Lemma gzerr_runL_d_nowf : forall g0 ext0 g ext err s own, GzWdir_q2.ddr g0 ext0 g ext -> Permutation (gz_blks g0) own ->
  (length s <= 40)%nat -> gz_s32 err ->
  GzRunNoWf.gz_runL_nowf 1 1 ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g err (Some s)) own
    (fun g1 kept => GzWdir_q2.dwok g1 ext /\ Permutation (gz_blks g1) kept /\ GzCompRunPf.cr g0 g1
                    /\ ext = zskip (gz_avail_in g0 - gz_avail_in g1) ext0
                    /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1).
Proof.
  intros g0 ext0 g ext err s own (DW & BL & C0 & EE) P LS SE.
  pose proof DW as (_ & (XA & _ & XC) & _ & (A0 & _) & _).
  assert (P' : Permutation (gz_blks g) own) by (rewrite BL; exact P).
  eapply GzRunNoWf.gz_runL_weaken_nowf; [apply Z.le_refl | apply Z.le_refl | | apply GzCompRunNoWf.gz_error_runL_nowf].
  - intros g1 kept (P1 & alloc & E1). subst g1.
    pose proof (GzWdir_q2.dwok_err g ext err (Some s) alloc DW) as W1.
    pose proof (GzCompRunPf.gz_error_m_err g err (Some s) alloc) as EE2.
    destruct (GzErrorRun.gz_error_m_errmsg g err (Some s) alloc) as (e & m & EQ & _ & _).
    rewrite EQ in W1, P1, EE2 |- *.
    assert (Se : gz_s32 e)
      by (change (gz_err (gz_set_errmsg e m g)) with e in EE2; destruct EE2 as [-> | ->]; [exact SE | exact GzCompRunPf.s32_mem]).
    split; [exact W1|]. split; [exact P1|].
    split.
    { eapply GzCompRunPf.cr_trans; [exact C0|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [change (0 <= gz_avail_in g <= gz_avail_in g); lia|].
      split; [intros _; reflexivity | split; [intros _; exact Se | split; reflexivity]]. }
    split; [change (ext = zskip (gz_avail_in g0 - gz_avail_in g) ext0); exact EE|].
    rewrite <- (Permutation_length P1), <- (Permutation_length P'). pose proof (GzCompRunPf.len_errmsg g e m). lia.
  - exact XA.
  - exact P'.
  - intros s' E b. injection E as <-. apply GzCompRunPf.msg_req_ok; [exact XC | exact LS].
Qed.

 
Lemma err_ret_runL_d_nowf : forall g0 ext0 g ext err s own, GzWdir_q2.ddr g0 ext0 g ext -> Permutation (gz_blks g0) own ->
  (length s <= 40)%nat -> gz_s32 err ->
  GzRunNoWf.gz_runL_nowf 1 1 ZHooksD.G0
    (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err (Some s)) (fun g1 => ZIface.sret (-1, g1, ext))) own
    (GzWdir_q2.err_rel_d g0 ext0 own).
Proof.
  intros g0 ext0 g ext err s own D P LS SE.
  eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 0 0); [lia | lia | lia | apply (gzerr_runL_d_nowf g0 ext0 g ext err s own D P LS SE) |].
  intros g1 kept H. apply ret_err_d_nowf. exact H.
Qed.

 
Lemma tail_runLd_d_nowf : forall g ext flush own, GzWdir_q2.dwok g ext -> 0 <= flush <= 5 -> Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runLd_nowf GzCompRunPf.ntk 1 ZHooksD.G0
    (fun hk => gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush) own (GzWdir_q2.rc_rel_d g ext own).
Proof.
  intros g ext flush own DW FL P. unfold gz_comp_tail.
  destruct (negb (gz_reset g =? 0) && (gz_avail_in g =? 0) && (flush =? ZW_NO_FLUSH)).
  { apply GzCompRunNoWf.runLd_ret_nowf; [apply GzCompRunPf.ntk_nn | lia |].
    pose proof (GzWdir_q2.ddr_refl g ext DW) as (W & B & C & E).
    split; [exact DW|]. split; [exact P|]. split; [exact C|]. split; [exact E|]. left. split; reflexivity. }
  cbv zeta.
  assert (D0 : GzWdir_q2.ddr g ext (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g)) ext).
  { destruct (gz_reset g =? 0); [apply GzWdir_q2.ddr_refl; exact DW|].
    pose proof (GzWdir_q2.rs_keep_d g ext DW) as R1.
    exact (GzWdir_q2.ddr_trans _ _ _ _ _ _ R1 (GzWdir_q2.ddr_reset 0 _ _ (or_introl eq_refl) (proj1 R1))). }
  revert D0. generalize (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g)). intros g0 D0.
  eapply (GzCompRunNoWf.runLd_bind_gen_nowf (fun _ => 0) 0 (fun _ b => GzCompRunPf.ntk b) (fun _ => 1) (fun _ => 0) GzCompRunPf.ntk 1);
    [intros; cbv beta; lia | lia | intros; cbv beta; lia
    | apply GzCompRunNoWf.gz_runLd_of_runL_nowf; apply dloop_runL_d_nowf; [exact (proj1 D0) | exact FL] |].
  intros [[co g1] ext1] kept (-> & D1). cbn [snd fst] in D1.
  split; [cbv beta; lia|].
  pose proof (GzWdir_q2.ddr_trans _ _ _ _ _ _ D0 D1) as D2.
  cbv beta iota.
  destruct co as [|rt|].
  - apply GzCompRunNoWf.runLd_ret_nowf; [apply GzCompRunPf.ntk_nn | lia |].
    assert (D3 : GzWdir_q2.ddr g ext (if flush =? ZW_FINISH then gz_set_reset 1 g1 else g1) ext1).
    { destruct (flush =? ZW_FINISH); [|exact D2].
      exact (GzWdir_q2.ddr_trans _ _ _ _ _ _ D2 (GzWdir_q2.ddr_reset 1 g1 ext1 (or_intror eq_refl) (proj1 D2))). }
    destruct D3 as (W3 & B3 & C3 & E3). cbn [fst snd].
    split; [exact W3|]. split; [rewrite B3; exact P|]. split; [exact C3|]. split; [exact E3|]. left; split; reflexivity.
  - eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply GzCompRunNoWf.gz_runLd_of_runL_nowf.
         eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 1 1) with (R1 := fun _ kept => kept = own);
           [lia | lia | lia | apply GzCompRunNoWf.gz_runL_errno_nowf; intros; reflexivity |].
         intros e kept ->. cbv zeta.
         apply (err_ret_runL_d_nowf g ext); [apply GzWdir_q2.ddr_if_fin, GzWdir_q2.ddr_if_again; exact D2 | exact P | apply GzCompRunPf.strerror_len | s32c]. }
    intros r k' H. apply GzWdir_q2.err_to_rc_d. exact H.
  - eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply GzCompRunNoWf.gz_runLd_of_runL_nowf.
         apply (err_ret_runL_d_nowf g ext); [exact D2 | exact P | exact GzCompRunPf.msg_corrupt_len | s32c]. }
    intros r k' H. apply GzWdir_q2.err_to_rc_d. exact H.
Qed.

 
Lemma werr_runL_d_nowf : forall g0 ext0 g ext own, GzWdir_q2.ddr g0 ext0 g ext -> Permutation (gz_blks g0) own ->
  GzRunNoWf.gz_runL_nowf 1 1 ZHooksD.G0 (fun hk => werr hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) own
    (fun g1 kept => GzWdir_q2.dwok g1 ext /\ Permutation (gz_blks g1) kept /\ GzCompRunPf.cr g0 g1
                    /\ ext = zskip (gz_avail_in g0 - gz_avail_in g1) ext0
                    /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1).
Proof.
  intros g0 ext0 g ext own D P. unfold werr.
  eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 1 1) with (R1 := fun _ kept => kept = own);
    [lia | lia | lia | apply GzCompRunNoWf.gz_runL_errno_nowf; intros; reflexivity |].
  intros e kept ->. apply gzerr_runL_d_nowf; [apply GzWdir_q2.ddr_if_again; exact D | exact P | apply GzCompRunPf.strerror_len | s32c].
Qed.

 
Lemma wr_direct_runL_d_nowf : forall fuel g ext own, GzWdir_q2.dwok g ext ->
  GzRunNoWf.gz_runL_nowf 0 0 ZHooksD.G0 (fun hk => wr_direct hk fuel g ext) own
    (fun r kept => kept = own /\ GzWdir_q2.ddr g ext (snd (fst r)) (snd r)).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g ext own DW.
  - cbn [wr_direct]. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity | apply GzWdir_q2.ddr_refl; exact DW].
  - cbn [wr_direct]. destruct (gz_avail_in g =? 0) eqn:A0.
    { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity | apply GzWdir_q2.ddr_refl; exact DW]. }
    apply Z.eqb_neq in A0. pose proof DW as (WR & WX & (a & EN) & (AN & AL) & AX & BX).
    pose proof WR as (_ & _ & _ & _ & _ & _ & R & F & _).
    set (bs1 := zfirst (Z.min (gz_avail_in g) WMAX) (in_src g ext)).
    assert (BS : Forall (fun b => 0 <= b < 256) bs1).
    { unfold bs1, in_src. rewrite EN. cbv iota beta. unfold zfirst.
      apply GzCompRunPf.Forall_firstn_c, GzCompRunPf.Forall_firstn_c. exact BX. }
    assert (LB : ZIface.zlength bs1 <= gz_avail_in g).
    { unfold bs1, zfirst, ZIface.zlength. rewrite length_firstn. lia. }
    unfold write0.
    eapply GzCompRunNoWf.bind00_nowf with (R1 := fun rg kept => kept = own /\ (fst rg = -1 \/ 0 <= fst rg <= ZIface.zlength bs1)
                                            /\ snd rg = gz_set_again 0 g).
    + eapply GzCompRunNoWf.bind00_nowf with (R1 := fun _ kept => kept = own); [apply GzCompRunNoWf.gz_runL_set_errno_nowf; reflexivity|].
      intros [] kept ->.
      eapply GzCompRunNoWf.bind00_nowf with (R1 := fun r kept => kept = own /\ (r = -1 \/ 0 <= r <= ZIface.zlength bs1)).
      * apply GzCompRunNoWf.gz_runL_write_res_nowf; [exact BS | intros r Hr; split; [reflexivity | exact Hr]].
      * intros r kept (-> & Hr). apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
        split; [reflexivity|]. split; [exact Hr | reflexivity].
    + intros [r g1] kept (-> & Hr & E1). cbn [fst snd] in Hr, E1. subst g1.
      pose proof (GzWdir_q2.ddr_again 0 g ext (or_introl eq_refl) DW) as DA.
      destruct (r <? 0) eqn:RN.
      * apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity | exact DA].
      * apply Z.ltb_ge in RN.
        assert (R0 : 0 <= r <= gz_avail_in g) by lia.
        unfold in_adv. change (gz_next_in (gz_set_again 0 g)) with (gz_next_in g). rewrite EN. cbv beta iota zeta.
        set (g2 := gz_set_avail_in (gz_avail_in (gz_set_again 0 g) - r)
                     (gz_set_next_in (ptr_add (GpAt a) r) (gz_set_again 0 g))).
        assert (D2 : GzWdir_q2.ddr (gz_set_again 0 g) ext g2 (zskip r ext)).
        { pose proof (proj1 DA) as (WA & XA' & _).
          split; [split|split; [|split]].
          - apply (GzWdir_q2.wokr_frame (gz_set_again 0 g)); try reflexivity;
              [intros q _ H; exact H | left; reflexivity | exact R | exact F | exact WA].
          - split; [apply (GzCompRunPf.wokx_frame (gz_set_again 0 g)); try reflexivity; exact XA'|].
            split; [exists (a + r); reflexivity|].
            split; [change (0 <= gz_avail_in g - r < 2 ^ 31); lia|].
            split; [change (gz_avail_in g - r <= zlen (zskip r ext)); rewrite GzWdir_q2.zlen_zskip_d by lia; lia|].
            apply GzWdir_q2.byte_list_zskip. exact BX.
          - reflexivity.
          - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
            split; [reflexivity|]. split; [reflexivity|].
            split; [change (0 <= gz_avail_in g - r <= gz_avail_in g); lia|].
            split; [intros E; exfalso; exact (A0 E) | split; [exact (fun H => H) | split; reflexivity]].
          - change (zskip r ext = zskip (gz_avail_in g - (gz_avail_in g - r)) ext). f_equal. lia. }
        eapply GzRunNoWf.gz_runL_weaken_nowf; [apply Z.le_refl | apply Z.le_refl | | apply (IH g2 (zskip r ext) own (proj1 D2))].
        intros x k (E1 & D3). split; [exact E1|]. exact (GzWdir_q2.ddr_trans _ _ _ _ _ _ (GzWdir_q2.ddr_trans _ _ _ _ _ _ DA D2) D3).
Qed.

 
Lemma comp_k_runLd_d_nowf : forall g ext flush own, GzWdir_q2.dwok g ext -> 0 <= flush <= 5 -> Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runLd_nowf GzCompRunPf.ntk 1 ZHooksD.G0
    (fun hk => GzCompRunPf.comp_k hk (GzErrorS.gz_error_h hk) StrError.strerror_m ext flush (0, g)) own (GzWdir_q2.rc_rel_d g ext own).
Proof.
  intros g ext flush own DW FL P. unfold GzCompRunPf.comp_k. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv iota.
  destruct (negb (gz_direct g =? 0)) eqn:DN.
  - eapply (GzCompRunNoWf.runLd_bind_gen_nowf (fun _ => 0) 0 (fun _ b => GzCompRunPf.ntk b) (fun _ => 1) (fun _ => 0) GzCompRunPf.ntk 1);
      [intros; cbv beta; lia | lia | intros; cbv beta; lia
      | apply GzCompRunNoWf.gz_runLd_of_runL_nowf; apply wr_direct_runL_d_nowf; exact DW |].
    intros [[ok g1] ext1] kept (-> & D1). cbn [fst snd] in D1. split; [cbv beta; lia|].
    cbv beta iota. destruct ok.
    + apply GzCompRunNoWf.runLd_ret_nowf; [apply GzCompRunPf.ntk_nn | lia |]. destruct D1 as (W1 & B1 & C1 & E1). cbn [fst snd].
      split; [exact W1|]. split; [rewrite B1; exact P|]. split; [exact C1|]. split; [exact E1|]. left; split; reflexivity.
    + eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (n := fun _ => 1) (j := 1); [lia | | ].
      2: { apply GzCompRunNoWf.gz_runLd_of_runL_nowf.
           eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 0 0); [lia | lia | lia | apply (werr_runL_d_nowf g ext g1 ext1 own D1 P) |].
           intros g2 kept2 H. apply ret_err_d_nowf. exact H. }
      intros r k' H. apply GzWdir_q2.err_to_rc_d. exact H.
  - destruct (gz_finish g =? 0).
    + apply tail_runLd_d_nowf; assumption.
    + cbv zeta.
      pose proof (GzWdir_q2.ddr_finish 0 g ext (or_introl eq_refl) DW) as (WF & BF & CF & EF).
      set (gf := gz_set_finish 0 g) in *.
      assert (PF : Permutation (gz_blks gf) own) by (rewrite BF; exact P).
      assert (AFG : gz_avail_in gf = gz_avail_in g) by reflexivity.
      destruct ((gz_avail_in gf =? 0) && (flush =? ZW_FINISH)).
      * eapply GzCompRunNoWf.runLd_weaken_rel_nowf; [apply Z.le_refl | | apply tail_runLd_d_nowf; [exact WF | exact FL | exact PF]].
        intros r k' H. split; [lia | exact (GzWdir_q2.rc_shift_d g gf ext own r k' CF AFG H)].
      * pose proof WF as (WrF & WxF & INF & (AF0 & AF1) & AFX & BXF).
        pose proof WrF as (_ & _ & _ & _ & _ & AgF & RsF & FnF & _).
        assert (DA0 : GzWdir_q2.dwok (gz_set_avail_in 0 gf) []).
        { split; [apply (GzWdir_q2.wokr_frame gf); try reflexivity; [intros q _ H; exact H | exact AgF | exact RsF | exact FnF | exact WrF]|].
          split; [apply (GzCompRunPf.wokx_frame gf); try reflexivity; exact WxF|].
          split; [exact INF|]. split; [change (0 <= 0 < 2 ^ 31); lia|].
          split; [change (0 <= zlen (@nil Z)); unfold zlen; cbn; lia | apply Forall_nil]. }
        eapply (GzCompRunNoWf.runLd_bind_gen_nowf GzCompRunPf.ntk 1 (fun a b => GzCompRunPf.ntk b - GzCompRunPf.ntk a) (fun a => if fst (fst a) =? -1 then 0 else 1)
                  (fun a => if fst (fst a) =? -1 then 1 else 0) GzCompRunPf.ntk 1);
          [intros; cbv beta; lia | lia | intros a; cbv beta; destruct (fst (fst a) =? -1); lia
          | apply tail_runLd_d_nowf; [exact DA0 | unfold ZW_FINISH; lia | exact PF] |].
        intros [[r1 g1] ext1] kept (W1 & P1 & C1 & E1 & RR). cbn [fst snd] in W1, P1, C1, E1, RR.
        assert (WR : GzWdir_q2.dwok (gz_set_avail_in (gz_avail_in gf) g1) ext /\ GzCompRunPf.cr gf (gz_set_avail_in (gz_avail_in gf) g1)).
        { destruct C1 as (Es & Ez & Ew & Ei & Ek & Ed & Av & Nx & Er & Ep & Eh).
          pose proof W1 as (Wr1 & Wx1 & IN1 & _).
          pose proof Wr1 as (_ & _ & _ & _ & _ & Ag1 & Rs1 & Fn1 & _).
          split; [split|].
          - apply (GzWdir_q2.wokr_frame g1); try reflexivity; [intros q _ H; exact H | exact Ag1 | exact Rs1 | exact Fn1 | exact Wr1].
          - split; [apply (GzCompRunPf.wokx_frame g1); try reflexivity; exact Wx1|].
            split; [exact IN1|]. split; [change (0 <= gz_avail_in gf < 2 ^ 31); lia|].
            split; [change (gz_avail_in gf <= zlen ext); exact AFX | exact BXF].
          - split; [exact Es|]. split; [exact Ez|]. split; [exact Ew|]. split; [exact Ei|]. split; [exact Ek|].
            split; [exact Ed|].
            split; [change (0 <= gz_avail_in gf <= gz_avail_in gf); lia|].
            split; [intros _; exact (Nx eq_refl) | split; [exact Er | split; [exact Ep | exact Eh]]]. }
        destruct WR as (WR & CR).
        destruct RR as [(R0 & ->)|(R0 & L1)]; subst r1.
        -- split; [cbv beta; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
           cbv beta iota zeta. cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
           eapply GzCompRunNoWf.runLd_weaken_rel_nowf; [apply Z.le_refl | | apply tail_runLd_d_nowf; [exact WR | exact FL | exact P1]].
           intros r k' H. split.
           ++ assert (N0 : GzCompRunPf.ntk ((0, g1), ext1) = 0) by reflexivity. rewrite N0. lia.
           ++ exact (GzWdir_q2.rc_shift_d g _ ext own r k' (GzCompRunPf.cr_trans _ _ _ CF CR) AFG H).
        -- split; [cbv beta; cbn [fst]; rewrite Z.eqb_refl; lia|].
           cbv beta iota zeta. cbn [fst]. rewrite Z.eqb_refl. cbv iota.
           apply GzCompRunNoWf.runLd_ret_nowf; [unfold GzCompRunPf.ntk; cbn [fst]; rewrite Z.eqb_refl; lia | lia |].
           split; [exact WR|]. split; [exact P1|]. split; [exact (GzCompRunPf.cr_trans _ _ _ CF CR)|].
           split; [cbn [fst snd]; rewrite AFG, Z.sub_diag; reflexivity|].
           right. split; [reflexivity | exact L1].
Qed.

 
Lemma comp_x_d_nowf : forall g ext flush own, GzWdir_q2.dwok g ext -> 0 <= flush <= 5 -> gz_size g <> 0 ->
  Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runLd_nowf GzCompRunPf.ntk 1 ZHooksD.G0
    (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush) own (GzWdir_q2.rc_rel_d g ext own).
Proof.
  intros g ext flush own DW FL NZ P.
  assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; exact NZ).
  unfold gz_comp_x. rewrite E.
  exact (comp_k_runLd_d_nowf g ext flush own DW FL P).
Qed.

 
Lemma wdir_runLd_nowf : forall fuel g src len put own,
  P2.wokr g -> GW.gz_wokx g -> (exists a, gz_next_in g = GpAt a) -> 0 < len < 2 ^ 31 -> len <= put ->
  len <= zlen src -> byte_list src -> gz_size g <> 0 -> Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runLd_nowf (fun _ => 1) 1 ZHooksD.G0
    (fun hk => wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel g src len put) own (GzWdir_q3.wd_rel g put).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g src len put own WR WX IN LN LP LS BX NZ P.
  - cbn [wdir_loop]. apply GzCompRunNoWf.runLd_ret_nowf; [lia | lia |].
    split; [split; [apply P2.reset_of_wokr; exact WR |]|].
    + exact WX.
    + split; [exact P|]. split; [reflexivity|]. split; [exact (fun H => H) | cbn [fst]; lia].
  - cbn [wdir_loop].
    assert (NL : Z.min UINT_MAX len = len) by (unfold UINT_MAX; lia).
    rewrite NL.
    set (g1 := gz_set_avail_in len g).
    assert (D1 : P2.dwok g1 src).
    { split; [apply GzWdir_q3.wokr_avail; exact WR|].
      split; [exact WX|]. split; [exact IN|]. split; [change (0 <= len < 2 ^ 31); lia|].
      split; [change (len <= zlen src); exact LS | exact BX]. }
    eapply (GzCompRunNoWf.runLd_bind_gen_nowf GzCompRunPf.ntk 1 (fun a _ => if fst (fst a) =? -1 then 0 else 1)
              (fun a => if fst (fst a) =? -1 then 0 else 1) (fun a => if fst (fst a) =? -1 then 1 else 0) (fun _ => 1) 1);
      [intros a b; unfold GzCompRunPf.ntk; destruct (fst (fst a) =? -1); lia | lia
      | intros a; destruct (fst (fst a) =? -1); lia
      | apply comp_x_d_nowf; [exact D1 | unfold ZW_NO_FLUSH; lia | exact NZ | exact P] |].
    intros [[r g2] src2] kept (W2 & P2' & C2 & E2 & RR). cbn [fst snd] in W2, P2', C2, E2, RR.
    pose proof C2 as (Es & Ez & Ew & Ei & Ek & Ed & Av & Nx & Er & _ & _).
    change (0 <= gz_avail_in g2 <= len) in Av.
    assert (Eg1 : gz_avail_in g1 = len) by reflexivity. rewrite Eg1 in E2.
    pose proof W2 as (WR2 & WX2 & IN2 & _ & AX2 & BX2).
    cbv zeta.
    destruct RR as [(R0 & ->)|(R0 & L1)]; subst r.
    +
      split; [cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
      cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
      set (k := len - gz_avail_in g2).
      set (g3 := gz_set_pos (SysState.s64 (gz_pos g2 + k)) g2).
      destruct (len - k =? 0) eqn:LZ.
      *
        apply GzCompRunNoWf.runLd_ret_nowf; [lia | lia |].
        apply Z.eqb_eq in LZ. assert (A0 : gz_avail_in g2 = 0) by (unfold k in LZ; lia).
        split; [split|].
        -- apply P2.wok_of_wokr0; [apply GzWdir_q3.wokr_pos; exact WR2 | exact A0 | reflexivity].
        -- exact WX2.
        -- split; [exact P2'|]. split; [change (gz_self g2 = gz_self g); exact Es|].
           split; [exact Er | cbn [fst]; lia].
      * apply Z.eqb_neq in LZ.
        assert (LK : 0 <= k <= len) by (unfold k; lia).
        eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (n := fun _ => 1) (j := 1); [lia | |].
        2: { apply (IH g3 src2 (len - k) put own).
             - apply GzWdir_q3.wokr_pos. exact WR2.
             - exact WX2.
             - exact IN2.
             - unfold k; lia.
             - lia.
             - rewrite E2, P2.zlen_zskip_d by lia. unfold k. lia.
             - exact BX2.
             - change (gz_size g2 <> 0). rewrite Ez. exact NZ.
             - exact P2'. }
        intros r k' (W4 & P4 & S4 & R4 & F4). split; [lia|].
        split; [exact W4|]. split; [exact P4|]. split; [rewrite S4; exact Es|].
        split; [intros H; exact (R4 (Er H)) | exact F4].
    +
      split; [cbn [fst]; rewrite Z.eqb_refl; lia|].
      cbn [fst]. rewrite Z.eqb_refl. cbv iota.
      apply GzCompRunNoWf.runLd_ret_nowf; [lia | lia |].
      split; [split|].
      * apply P2.reset_of_wokr. apply GzWdir_q3.wokr_pos. exact WR2.
      * exact WX2.
      * split; [exact P2'|]. split; [change (gz_self g2 = gz_self g); exact Es|].
        split; [exact Er|]. cbn [fst].
        destruct (gz_again _ =? 0); lia.
Qed.

 
Lemma write_k_runL_nowf : forall g a src len own, GW.gz_wokw g -> gz_size g <> 0 -> 0 < len < 2 ^ 31 -> len <= zlen src ->
  byte_list src -> Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runL_nowf 1 1 ZHooksD.G0 (fun hk => GzWrun_q1.write_k hk (GzErrorS.gz_error_h hk) StrError.strerror_m a src len (0, g))
    own (fun r kept => GW.wrel g r kept /\ 0 <= fst r <= len).
Proof.
  intros g a src len own WW NZ LN LS BS P.
  apply (GzCompRunNoWf.gz_runL_of_runLd_nowf (fun _ => 1) 1); [intros; lia|].
  unfold GzWrun_q1.write_k. cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
  eapply (GzCompRunNoWf.runLd_bind_gen_nowf GzCompRunPf.ntz 1 (fun x _ => if fst x =? -1 then 0 else 1)
            (fun x => if fst x =? -1 then 0 else 1) (fun x => if fst x =? -1 then 1 else 0) (fun _ => 1) 1)
    with (R1 := GzCompRunPf.zrel g own);
    [intros x y; unfold GzCompRunPf.ntz; destruct (fst x =? -1); lia | lia | intros x; destruct (fst x =? -1); lia | |].
  { destruct (gz_skip g =? 0).
    - apply GzCompRunNoWf.runLd_ret_nowf; [unfold GzCompRunPf.ntz; cbn; lia | lia |].
      split; [exact WW|]. split; [exact P|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact (fun H => H)|].
      split; [intros B U; split; [exact B|]; split; [exact U | reflexivity]|]. left; split; reflexivity.
    - assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; exact NZ).
      unfold gz_zero_m. rewrite E. exact (GzCompRunNoWf.zero_rest_nowf g own WW NZ P). }
  intros [r1 g1] kept (W1 & P1 & S1 & Z1 & R1 & _ & D1). cbn [fst snd] in W1, P1, S1, Z1, R1, D1.
  destruct D1 as [(E1 & ->) | (E1 & L1)]; subst r1.
  - split; [cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
    cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv beta iota.
    destruct (len <? gz_size g1) eqn:LT.
    +
      eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (n := GzWbuf_p2.wbt len) (j := 1); [lia | |
        apply (wbuf_runLd_nowf _ g1 src len len own W1 ltac:(rewrite Z1; exact NZ) P1 ltac:(lia) LS BS)].
      intros r k' (Wr & Pr & Sr & Zr & Rr & Fr & _). split; [unfold GzWbuf_p2.wbt; destruct (fst r <? len); lia|].
      split; [|exact Fr]. split; [exact Wr|]. split; [exact Pr|]. split; [rewrite Sr; exact S1|].
      intros H. exact (Rr (R1 H)).
    +
      eapply (GzCompRunNoWf.runLd_bind_gen_nowf GzCompRunPf.ntz 1 (fun x _ => if fst x =? -1 then 0 else 1)
                (fun x => if fst x =? -1 then 0 else 1) (fun x => if fst x =? -1 then 1 else 0) (fun _ => 1) 1)
        with (R1 := GzCompRunPf.cm_rel g1 own);
        [intros x y; unfold GzCompRunPf.ntz; destruct (fst x =? -1); lia | lia | intros x; destruct (fst x =? -1); lia | |].
      { destruct (gz_avail_in g1 =? 0).
        - apply GzCompRunNoWf.runLd_ret_nowf; [unfold GzCompRunPf.ntz; cbn; lia | lia |].
          split; [exact W1|]. split; [exact P1|].
          split; [apply GzCompRunPf.cr_of_eq; [exact (proj1 W1) | reflexivity ..] | left; split; reflexivity].
        - apply GzCompRunNoWf.comp_m_nz_nowf; [exact W1 | unfold ZW_NO_FLUSH; lia | rewrite Z1; exact NZ | exact P1]. }
      intros [r2 g2] kept2 (W2 & P2' & C2 & D2). cbn [fst snd] in W2, P2', C2, D2.
      pose proof C2 as (Es2 & Ez2 & _ & _ & _ & _ & _ & _ & Er2 & _).
      destruct D2 as [(E2 & ->) | (E2 & L2)]; subst r2.
      * split; [cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
        cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv beta iota.
        pose proof (P2.wokr_of_wok g2 (proj1 W2)) as WR2.
        pose proof WR2 as (_ & _ & _ & _ & _ & A2 & Rs2 & F2 & _).
        eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (n := fun _ => 1) (j := 1); [lia | |
          apply (wdir_runLd_nowf _ (gz_set_next_in (GpAt a) g2) src len len own)].
        -- intros r k' (Wr & Pr & Sr & Rr & Fr). split; [lia|].
           split; [|exact Fr]. split; [exact Wr|]. split; [exact Pr|].
           split; [rewrite Sr; change (gz_self g2 = gz_self g); rewrite Es2; exact S1|].
           intros H. apply Rr. change (gz_s32 (gz_err g2)). apply Er2. apply R1. exact H.
        -- apply (P2.wokr_frame g2); try reflexivity; [intros q _ H; exact H | exact A2 | exact Rs2 | exact F2 | exact WR2].
        -- exact (proj2 W2).
        -- exists a. reflexivity.
        -- lia.
        -- lia.
        -- exact LS.
        -- exact BS.
        -- change (gz_size g2 <> 0). rewrite Ez2, Z1. exact NZ.
        -- exact P2'.
      * split; [cbn [fst]; rewrite Z.eqb_refl; lia|].
        cbn [fst]. rewrite Z.eqb_refl. cbv iota.
        apply GzCompRunNoWf.runLd_ret_nowf; [lia | lia |].
        split; [|cbn [fst]; lia]. split; [exact W2|]. split; [exact P2'|].
        split; [rewrite Es2; exact S1 | intros H; exact (Er2 (R1 H))].
  - split; [cbn [fst]; rewrite Z.eqb_refl; lia|].
    cbn [fst]. rewrite Z.eqb_refl. cbv iota.
    apply GzCompRunNoWf.runLd_ret_nowf; [lia | lia |].
    split; [|cbn [fst]; lia]. split; [exact W1|]. split; [exact P1|]. split; [exact S1 | exact R1].
Qed.

 
Theorem gz_write_runL_nowf : forall g a src len, GW.gz_wokw g -> 0 < len < 2 ^ 31 -> len <= zlen src -> byte_list src ->
  GzRunNoWf.gz_runL_nowf 8 8 ZHooksD.G0 (fun hk => gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len)
    (gz_blks g) (fun r kept => GW.wrel g r kept /\ 0 <= fst r <= len).
Proof.
  intros g a src len WW LN LS BS.
  apply (runL_ext_nowf _ _ _ _ (fun hk => ZIface.sbind (if gz_size g =? 0 then gz_init_m hk (GzErrorS.gz_error_h hk) g
                                                   else ZIface.sret (0, g))
                                       (GzWrun_q1.write_k hk (GzErrorS.gz_error_h hk) StrError.strerror_m a src len))).
  { intros hk. apply GzWrun_q1.write_k_eq. lia. }
  destruct (gz_size g =? 0) eqn:SZ.
  - apply Z.eqb_eq in SZ.
    eapply (GzRunNoWf.gz_runL_weaken_nowf (7 + 1) (7 + 1)); [lia | lia | intros x k H; exact H |].
    apply (GzRunNoWf.gz_runL_bind_nowf 7 7 1 1) with (R1 := GzCompRunPf.irel g); [lia | apply GzCompRunNoWf.init_runL6_nowf; assumption |].
    intros [r0 g1] kept (WR1 & RS & _). cbn [fst snd] in RS.
    destruct RS as [(R0 & S0) | (R0 & S0)]; subst r0.
    + unfold GzWrun_q1.write_k. cbv beta iota. rewrite Z.eqb_refl. cbv iota.
      apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [exact WR1 | cbn [fst]; lia].
    + pose proof WR1 as (WW1 & P1 & _).
      eapply GzRunNoWf.gz_runL_weaken_nowf; [apply Z.le_refl | apply Z.le_refl | | apply (write_k_runL_nowf g1 a src len kept WW1 S0 LN LS BS P1)].
      intros r k' (W2 & F2). split; [exact (GzWriteRunPf.wrel_chain g (0, g1) kept r k' WR1 W2) | exact F2].
  - apply Z.eqb_neq in SZ.
    eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 1) (0 + 1)); [lia | lia | intros x k H; exact H |].
    apply (GzRunNoWf.gz_runL_bind_nowf 0 0 1 1) with (R1 := fun x kept => x = (0, g) /\ kept = gz_blks g);
      [lia | apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; reflexivity] |].
    intros x kept (-> & ->).
    exact (write_k_runL_nowf g a src len (gz_blks g) WW SZ LN LS BS (Permutation_refl _)).
Qed.

 
Theorem gzwrite_runL_nowf : forall g a src len, (gz_mode g = GZ_WRITE -> GW.gz_wokw g) -> 0 <= len < 2 ^ 32 ->
  (len < 2 ^ 31 -> len <= zlen src /\ byte_list src) ->
  GzRunNoWf.gz_runL_nowf 8 8 ZHooksD.G0 (fun hk => gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len)
    (gz_blks g)
    (fun r kept => (gz_mode g = GZ_WRITE -> GW.wrel g r kept)
                   /\ (gz_mode g <> GZ_WRITE -> r = (0, g) /\ Permutation (gz_blks g) kept) /\ 0 <= fst r <= len).
Proof.
  intros g a src len HW LN HL. unfold gzwrite_m.
  destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))) eqn:RF.
  - apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
    split; [intros M; split; [exact (HW M)|]; split; [apply Permutation_refl|]; split; [reflexivity | exact (fun H => H)]|].
    split; [intros _; split; [reflexivity | apply Permutation_refl] | cbn [fst]; lia].
  - apply orb_false_iff in RF as (RM & _). apply negb_false_iff, Z.eqb_eq in RM.
    pose proof (HW RM) as WW.
    eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 8) (0 + 8)); [lia | lia | intros x k H; exact H |].
    apply (GzRunNoWf.gz_runL_bind_nowf 0 0 8 8)
      with (R1 := fun g1 kept => Permutation (gz_blks g1) kept /\ g1 = gz_error_m g Z_OK None None);
      [lia | apply gz_error_none_runL_nowf; [exact (proj1 (proj2 WW)) | apply Permutation_refl] |].
    intros g1 kept (P1 & ->).
    pose proof (GzCompRunPf.gz_error_m_wokw6 g Z_OK None None WW) as W1.
    destruct (GzErrorRun.gz_error_m_errmsg g Z_OK None None) as (e1 & m1 & EQ1 & _ & _).
    pose proof (GzCompRunPf.gz_error_m_err g Z_OK None None) as EE1.
    rewrite EQ1 in W1, P1, EE1 |- *.
    assert (Se1 : gz_s32 e1)
      by (change (gz_err (gz_set_errmsg e1 m1 g)) with e1 in EE1; destruct EE1 as [-> | ->]; s32c).
    assert (WR1 : GW.wrel g (0, gz_set_errmsg e1 m1 g) kept).
    { split; [exact W1|]. split; [exact P1|]. split; [reflexivity | intros _; exact Se1]. }
    set (g1 := gz_set_errmsg e1 m1 g) in *.
    destruct (2147483648 <=? len) eqn:LB.
    +
      eapply (GzRunNoWf.gz_runL_weaken_nowf (1 + 0) (1 + 0)); [lia | lia | intros x k H; exact H |].
      apply (GzRunNoWf.gz_runL_bind_nowf 1 1 0 0)
        with (R1 := fun g2 kept2 => Permutation (gz_blks g2) kept2 /\ exists alloc, g2 = gz_error_m g1 ZW_DATA_ERROR (Some MSG_INTLEN) alloc);
        [lia | apply GzCompRunNoWf.gz_error_runL_nowf; [exact (proj1 (proj2 W1)) | exact P1 |] |].
      { intros s E b. injection E as <-. apply GzCompRunPf.msg_req_ok; [exact (proj2 (proj2 (proj2 W1))) | exact GzWrun_q1.msg_intlen_len]. }
      intros g2 kept2 (P2' & alloc & ->).
      apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
      pose proof (GzCompRunPf.gz_error_m_wokw6 g1 ZW_DATA_ERROR (Some MSG_INTLEN) alloc W1) as W2.
      pose proof (GzCompRunPf.gz_error_m_err g1 ZW_DATA_ERROR (Some MSG_INTLEN) alloc) as EE2.
      destruct (GzErrorRun.gz_error_m_errmsg g1 ZW_DATA_ERROR (Some MSG_INTLEN) alloc) as (e2 & m2 & EQ2 & _ & _).
      rewrite EQ2 in W2, P2', EE2 |- *.
      assert (Se2 : gz_s32 e2)
        by (change (gz_err (gz_set_errmsg e2 m2 g1)) with e2 in EE2; destruct EE2 as [-> | ->]; s32c).
      split; [intros _; split; [exact W2|]; split; [exact P2'|]; split; [reflexivity | intros _; exact Se2]|].
      split; [intros M; exfalso; exact (M RM) | cbn [fst]; lia].
    + apply Z.leb_gt in LB. destruct (HL ltac:(lia)) as (LS & BS).
      destruct (Z.eq_dec len 0) as [L0 | L0].
      * subst len. unfold gz_write_m. cbv beta iota. rewrite Z.eqb_refl.
        apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
        split; [intros _; exact WR1|]. split; [intros M; exfalso; exact (M RM) | cbn [fst]; lia].
      * eapply GzRunNoWf.gz_runL_perm_nowf; [exact P1 | |].
        2: { eapply GzRunNoWf.gz_runL_weaken_nowf; [apply Z.le_refl | apply Z.le_refl | |
               apply (gz_write_runL_nowf g1 a src len W1 ltac:(lia) LS BS)].
             intros r k' (W2 & F2). split; [intros _; exact (GzWriteRunPf.wrel_chain g (0, g1) kept r k' WR1 W2)|].
             split; [intros M; exfalso; exact (M RM) | exact F2]. }
        intros r k k' Pk (Wr & _ & Fr). split; [|split; [intros M; exfalso; exact (M RM) | exact Fr]].
        intros M. destruct (Wr M) as (Wa & Pa & Sa & Ra). split; [exact Wa|].
        split; [exact (Permutation_trans Pa Pk)|]. split; [exact Sa | exact Ra].
Qed.

 
 

 
Theorem gz_write_run_nowf : gz_write_run_stmt_nowf.
Proof.
  intros g a src len WW LN LS BS. apply GzRunNoWf.gz_runS_of_runL_nowf. exact (gz_write_runL_nowf g a src len WW LN LS BS).
Qed.

 
Theorem gzwrite_run_nowf : gzwrite_run_stmt_nowf.
Proof.
  intros g a src len HW LN HL. apply GzRunNoWf.gz_runS_of_runL_nowf. exact (gzwrite_runL_nowf g a src len HW LN HL).
Qed.
