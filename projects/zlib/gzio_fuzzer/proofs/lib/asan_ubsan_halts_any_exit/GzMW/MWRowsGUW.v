(* SPDX-License-Identifier: MIT *)
(** * GzMW.MWRowsGUW — the write rows with the warm heap at GzInst/GzModels' functions

    GzMW/MWUniqW's rows at the instance: GzModels' deflate functions under MWInstG's laws,
    with [dsinv := mi_dsinv], [dlive := mi_dlive], [dbud := mi_dbud], [DK = 12], [FK = 5], [HB0 = 23], [DW = 105].
    MWUniqW's own premises hold at the instance:
    - [gm_u_dinit_w]: deflateInit2 ([DInstance.gd_init2_of] over GzSt's allocator) from a warm heap with room fails
      exactly at its level / strategy check ([gm_dvalid]) and otherwise takes its five blocks from the warm heap
      (MUniqW's [u_malloc_w_all]), fresh;
    - [gm_db_len] / [ib_len_inst]: a stream holds 5 blocks (deflate) or 1 (inflate);
    - [gm_ddef_blk], [gm_dres_blk], [gm_dpar_blk]: deflate, deflateReset and deflateParams keep the five pointers
      ([DInstance.set_dx]);
    - [gm_strerr]: GzModels' strerror is the empty text.
    The node relation [ns] stays a section variable with [NS] (it inside [nstep]), for the composition to give. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Prog Malloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDP Require DP_Bridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MOwn MHandle MApiS MOkP MOkPP MUniqA MUniqW MUniqIW MUniqCW MHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require MUniqHW.
(* the rows' handle invariant takes the instance's
   inflate state invariant [gm_isinv] *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MIsInvInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzMW Require Import MWarm MWCompTop MWApi MWInst MWInstG MWUniqW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** deflateInit2's check at gz_init's arguments ([DInstance.gd_init2_of]: level -1 is 6; levels 0-9, strategies
    0 .. Z_FIXED). *)
Definition gm_dvalid (level strategy : Z) : bool :=
  let lv := if level =? Z_DEFAULT_COMPRESSION then 6 else level in
  negb ((lv <? 0) || (9 <? lv) || (strategy <? 0) || (Z_FIXED <? strategy)).

Lemma gm_db_len : forall d : GDS, (length (gm_dblocks d) <= 5)%nat.
Proof. intros d. cbn. lia. Qed.

Lemma gm_ddef_blk : forall d inb ao fl,
  dblk gm_dblocks (fst (fst (fst (gm_d_deflate d inb ao fl)))) = dblk gm_dblocks d.
Proof.
  intros d inb ao fl. unfold gm_d_deflate, GzModelsRS.gr_d_deflate, DInstance.gd_deflate_of. cbv zeta.
  lazymatch goal with |- context [match ?e with _ => _ end] => destruct e end. reflexivity.
Qed.

Lemma gm_dres_blk : forall d, dblk gm_dblocks (gm_d_reset d) = dblk gm_dblocks d.
Proof. intros d. reflexivity. Qed.

Lemma gm_dpar_blk : forall d ao l st, dblk gm_dblocks (fst (fst (gm_d_params d ao l st))) = dblk gm_dblocks d.
Proof.
  intros d ao l st. unfold gm_d_params, GzModelsRS.gr_d_params, DP_Bridge.gd_params_of. cbv zeta.
  lazymatch goal with |- context [match ?e with _ => _ end] => destruct e end. reflexivity.
Qed.

Lemma gm_strerr : forall e, zlen (gm_strerror e) < 64.
Proof. intros e. unfold gm_strerror. vm_compute. reflexivity. Qed.

Section RowsGUW.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis NS : forall n mo rsp mo' evs, ns n mo rsp mo' evs -> nstep n mo rsp mo' evs.

Lemma fresh_s : forall s1 p n, ospecP ns (fun s _ => s = s1) (g_fresh p n) (fun _ s _ => s = s1).
Proof.
  intros s1 p n. unfold g_fresh. eapply ospecP_bind with (Q1 := fun _ s _ => s = s1);
    [apply ospecP_pick; intros s mo bs E2; exact E2|].
  intros bs. apply ospecP_ret. intros s mo E2. exact E2.
Qed.

(** deflateInit2 from the warm heap: its check, then five fresh blocks. *)
Lemma gm_u_dinit_w : u_dinit_w gm_dblocks gm_d_init2 ns gm_dvalid.
Proof.
  intros lv st S s0 W0 N0 L0. unfold gm_d_init2, GzModelsRS.gr_d_init2, DInstance.gd_init2_of, gm_dvalid. cbv zeta.
  lazymatch goal with |- ospecP _ _ (if ?b then _ else _) _ => destruct b eqn:Ec end.
  { apply ospecP_ret. intros s mo ->. split; [reflexivity| exact W0]. }
  eapply ospecP_bind; [apply (u_malloc_w_all ns S s0 5968 W0); [unfold WARM_L; lia| unfold WARM_N; lia]|].
  intros r0. apply ospecP_pointwise. intros s1 mo1 (p0 & -> & N1 & W1). cbv beta iota.
  eapply ospecP_bind; [eapply ospecP_pre; [apply fresh_s| intros s mo [-> _]; reflexivity]|]. intros j0.
  eapply ospecP_bind;
    [apply (u_malloc_w_all ns _ s1 65536 W1); [cbn [length]; unfold WARM_L; lia| unfold WARM_N; lia]|].
  intros rw. apply ospecP_pointwise. intros s2 mo2 (pw & -> & N2 & W2). cbn [DInstance.ofresh].
  eapply ospecP_bind; [eapply ospecP_pre; [apply fresh_s| intros s mo [-> _]; reflexivity]|]. intros jw.
  eapply ospecP_bind;
    [apply (u_malloc_w_all ns _ s2 65536 W2); [cbn [length]; unfold WARM_L; lia| unfold WARM_N; lia]|].
  intros rp. apply ospecP_pointwise. intros s3 mo3 (pp & -> & N3 & W3). cbn [DInstance.ofresh].
  eapply ospecP_bind; [eapply ospecP_pre; [apply fresh_s| intros s mo [-> _]; reflexivity]|]. intros jp.
  eapply ospecP_bind;
    [apply (u_malloc_w_all ns _ s3 65536 W3); [cbn [length]; unfold WARM_L; lia| unfold WARM_N; lia]|].
  intros rh. apply ospecP_pointwise. intros s4 mo4 (ph & -> & N4 & W4). cbn [DInstance.ofresh].
  eapply ospecP_bind; [eapply ospecP_pre; [apply fresh_s| intros s mo [-> _]; reflexivity]|]. intros jh.
  eapply ospecP_bind;
    [apply (u_malloc_w_all ns _ s4 65536 W4); [cbn [length]; unfold WARM_L; lia| unfold WARM_N; lia]|].
  intros rb. apply ospecP_pointwise. intros s5 mo5 (pb & -> & N5 & W5). cbn [DInstance.ofresh].
  eapply ospecP_bind; [eapply ospecP_pre; [apply fresh_s| intros s mo [-> _]; reflexivity]|]. intros jb.
  cbv beta iota. apply ospecP_ret. intros s mo ->. split; [reflexivity|].
  cbn [MHandle.dblk gm_dblocks DInstance.dblocks map ablk fst DInstance.dd_s DInstance.dd_w DInstance.dd_p
       DInstance.dd_h DInstance.dd_b app].
  assert (P : Permutation (fst (fst pb) :: fst (fst ph) :: fst (fst pp) :: fst (fst pw) :: fst (fst p0) :: S)
                          (fst (fst p0) :: fst (fst pw) :: fst (fst pp) :: fst (fst ph) :: fst (fst pb) :: S)).
  { change (fst (fst p0) :: fst (fst pw) :: fst (fst pp) :: fst (fst ph) :: fst (fst pb) :: S)
      with (rev [fst (fst pb); fst (fst ph); fst (fst pp); fst (fst pw); fst (fst p0)] ++ S).
    change (fst (fst pb) :: fst (fst ph) :: fst (fst pp) :: fst (fst pw) :: fst (fst p0) :: S)
      with ([fst (fst pb); fst (fst ph); fst (fst pp); fst (fst pw); fst (fst p0)] ++ S).
    apply Permutation_app_tail. apply Permutation_rev. }
  split.
  - apply (Permutation_NoDup P).
    constructor; [exact N5|]. constructor; [exact N4|]. constructor; [exact N3|]. constructor; [exact N2|].
    constructor; [exact N1| exact N0].
  - apply (warm_members _ _ _ W5). intros x. split; apply Permutation_in; [exact P| exact (Permutation_sym P)].
Qed.

Local Ltac rows_guw := first [ exact gm_HDEF | exact gm_HQUIET | exact gm_HRESET | exact gm_DINIT | exact GFUEL
                             | exact NS | exact gm_u_dinit_w | exact gm_db_len | exact ib_len_inst
                             | exact gm_ddef_blk | exact gm_dres_blk | exact gm_dpar_blk | exact gm_strerr | lia ].

Theorem guw_putc : uw_putc_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. apply uw_putc_w_ok with (DK := 12); rows_guw. Qed.

Theorem guw_puts : uw_puts_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. apply uw_puts_w_ok with (DK := 12); rows_guw. Qed.

Theorem guw_fwrite : uw_fwrite_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. apply uw_fwrite_w_ok with (DK := 12); rows_guw. Qed.

Theorem guw_flush : uw_flush_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. apply uw_flush_w_ok with (DK := 12); rows_guw. Qed.

Theorem guw_setparams : uw_setparams_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. apply uw_setparams_w_ok with (DK := 12); rows_guw. Qed.

Theorem guw_printf : uw_printf_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. apply uw_printf_w_ok with (DK := 12); rows_guw. Qed.

End RowsGUW.

(* ------------------------------------------------------------------------- *)
(* inflateEnd / deflateEnd from the warm heap (PROG_G's UC_CLOSE_W) *)
(* ------------------------------------------------------------------------- *)

Section CloseI.
Context {CE__ : Ceiling}.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.

(** inflateEnd frees its blocks.  zlib 1.4: GzModels' inflate is IRealS's, whose state holds
    its window (when allocated) besides itself; inflateEnd frees nothing on a bad state, else the window, then the
    state (distinct: MUniqCW's [u_iend_w] at 1.4). *)
Lemma u_iend_w_gm : u_iend_w gm_iblocks gm_i_end ns.
Proof.
  intros i S s0 W Hin ND. unfold gm_i_end, GzModelsRS.gr_i_end, IRealS.gi_end_of.
  unfold gm_iblocks, GzModelsRS.gr_iblocks, iblk, IRealS.iblocks in Hin, ND |- *.
  lazymatch goal with |- ospecP _ _ (if ?b then _ else _) _ => destruct b end.
  { apply ospecP_ret. intros s mo ->. exists S. split; [exact W| intros x Hx _; exact Hx]. }
  destruct (IRealS.ii_w i) as [w|] eqn:Ew; cbn [map ablk fst In] in Hin, ND |- *.
  - (* the window, then the state *)
    apply NoDup_cons_iff in ND as [D1 _]. cbn [In] in D1.
    apply (free_bindP ns S s0 w _ _ W (Hin _ (or_intror (or_introl eq_refl)))). intros s1 W1.
    apply (free_bindP ns _ s1 (IRealS.ii_s i) _ _ W1).
    { apply in_in_remove; [intros E; apply D1; left; symmetry; exact E| apply Hin; left; reflexivity]. }
    intros s2 W2. apply ospecP_ret. intros s mo ->. eexists. split; [exact W2|].
    intros x Hx Hn. apply in_in_remove; [intros E; apply Hn; left; symmetry; exact E|].
    apply in_in_remove; [intros E; apply Hn; right; left; symmetry; exact E| exact Hx].
  - (* no window: the state *)
    eapply ospecP_bind with (Q1 := fun _ s _ => s = s0); [apply ospecP_ret; intros s mo ->; reflexivity|].
    intros u.
    apply (free_bindP ns S s0 (IRealS.ii_s i) _ _ W (Hin _ (or_introl eq_refl))). intros s1 W1.
    apply ospecP_ret. intros s mo ->. exists (remove cptr_eq_dec (fst (fst (IRealS.ii_s i))) S). split; [exact W1|].
    intros x Hx Hn. apply in_in_remove; [| exact Hx]. intros E. apply Hn. left. symmetry. exact E.
Qed.

(** deflateEnd frees its five blocks, each live once. *)
Lemma u_dend_w_gm : u_dend_w gm_dblocks gm_d_end ns.
Proof.
  intros d S s0 W Hin ND. unfold gm_d_end, GzModelsRS.gr_d_end, DInstance.gd_end_of.
  unfold gm_dblocks, GzModelsRS.gr_dblocks in Hin, ND |- *.
  cbn [DInstance.dblocks dblk map fst] in Hin, ND |- *. unfold ablk in Hin, ND. cbn [fst] in Hin, ND.
  apply NoDup_cons_iff in ND as [D1 ND]. apply NoDup_cons_iff in ND as [D2 ND].
  apply NoDup_cons_iff in ND as [D3 ND]. apply NoDup_cons_iff in ND as [D4 _].
  cbn [In] in D1, D2, D3, D4, Hin.
  apply (free_bindP ns _ s0 (DInstance.dd_b d) _ _ W); [apply Hin; tauto|]. intros s1 W1.
  apply (free_bindP ns _ s1 (DInstance.dd_h d) _ _ W1); [apply in_in_remove; [intros E; apply D4; left; symmetry; exact E| apply Hin; tauto]|].
  intros s2 W2.
  apply (free_bindP ns _ s2 (DInstance.dd_p d) _ _ W2);
    [repeat (apply in_in_remove; [intuition congruence|]); apply Hin; tauto|]. intros s3 W3.
  apply (free_bindP ns _ s3 (DInstance.dd_w d) _ _ W3);
    [repeat (apply in_in_remove; [intuition congruence|]); apply Hin; tauto|]. intros s4 W4.
  apply (free_bindP ns _ s4 (DInstance.dd_s d) _ _ W4);
    [repeat (apply in_in_remove; [intuition congruence|]); apply Hin; tauto|]. intros s5 W5.
  apply ospecP_ret. intros s mo ->. eexists. split; [exact W5|].
  intros x Hx Hn. cbn [In] in Hn. unfold ablk in Hn. cbn [fst] in Hn. repeat (apply in_in_remove; [intuition congruence|]). exact Hx.
Qed.

End CloseI.

(** MUniqHW's [uc_close_w] at the instance: gzclose from the warm heap at a handle in [hci] (at most two calls
    made) reaches only guarded nodes.  A read handle: [prog_gzclose_r_w]; a write handle: [prog_gzclose_w_w],
    its room from [hci] (the file at most OB + 2 * WMAX long, the flush's 9 * FK within the third WMAX, CAP). *)
Section CloseH.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis NS : forall n mo rsp mo' evs, ns n mo rsp mo' evs -> nstep n mo rsp mo' evs.
Variables OB WMAX : Z.
Hypothesis WC5 : MWCompTop.wcost 5 23 105 0 <= WMAX.   (* zlib 1.4: wcost takes HB0 = 23 *)
Hypothesis CAP : OB + 3 * WMAX < WFILE_MAX.

Local Ltac rows_guw := first [ exact gm_HDEF | exact gm_HQUIET | exact gm_HRESET | exact gm_DINIT | exact GFUEL
                             | exact NS | exact (gm_u_dinit_w ns NS) | exact (gm_u_dinit_w ns) | exact gm_db_len | exact ib_len_inst
                             | exact gm_ddef_blk | exact gm_dres_blk | exact gm_dpar_blk | exact gm_strerr | lia ].

Theorem guc_close_w : MUniqHW.uc_close_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end
  gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns OB WMAX.
Proof.
  intros Y i g s0 Hi Wh s mo [-> Hc]. unfold gzclose.
  destruct (g_mode g =? GZ_READ) eqn:Em.
  - apply Z.eqb_eq in Em.
    exact (prog_gzclose_r_w gm_dblocks gm_iblocks gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params
             gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end ns (u_iend_w_gm ns) g s0 Em Wh s0 mo eq_refl).
  - destruct (g_mode g =? GZ_WRITE) eqn:Ew.
    2:{ unfold gzclose_w. rewrite Ew. exact I. }
    apply Z.eqb_eq in Ew.
    destruct Hc as [[Ho Hok] (Hfd & Hon & _ & _ & Hused & Hx & Hfl)].
    pose proof Hok as Hok'. eapply h_ok_wa in Hok'; [| first [exact Ew | exact gfuel] ..]. destruct Hok' as (Hwa & H0 & _ & _).
    pose proof (Hfl Ew) as Hfl3.
    assert (HP : prog ns (fun s' mo' => (s' = s0 /\ own_g (hblk gm_dblocks gm_iblocks (Some g) ++ Y) s' mo')
                                         /\ MUniqW.hw gm_dblocks gm_iblocks (Some g) s')
                   (gzclose_w (gzops gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end
                                     gm_i_init2 gm_i_inflate gm_i_reset gm_i_end) gfuel (Some g))).
    { assert (Hiw : i * WMAX <= 2 * WMAX) by (unfold MWCompTop.wcost in WC5; nia).
      assert (Hpos : x_pos (g_x g) + skp g <= GzContracts.POS_MAX).
      { unfold GzContracts.gz_used in Hused. unfold MWCompTop.skp. cbv [GzContracts.POS_MAX] in *. unfold KMAX in Hused. nia. }
      (* zlib 1.4: gzclose_w's Z_FINISH takes the reserve 3 * HB0 (MWUniqW's prog_gzclose_w_w) *)
      assert (W69 : 3 * 23 <= WMAX) by (unfold MWCompTop.wcost in WC5; lia).
      assert (Hcap : flen s0 (g_fd g) + MWCompTop.obound mi_dbud 23 105 g + 3 * 23 < WFILE_MAX) by (rewrite Hfd; lia).
      eapply prog_gzclose_w_w with (DK := 12) (dvalid := gm_dvalid) (FK := 5) (HB0 := 23) (DW := 105);
        first [ exact (u_dend_w_gm ns) | exact Ew | exact Hwa | exact H0 | exact Hpos | exact Hcap
              | (apply gm_u_dinit_w; first [exact gfuel | exact GFUEL | exact NS | exact vsnprintf])
              | (unfold GzContracts.gz_used in Hused; unfold POS_MAX, KMAX in *; lia)
              | (rewrite Hfd; unfold CAPV in *; unfold MWCompTop.wcost in WC5; lia) | rows_guw | idtac ].
      all: try lia.
      }
    apply (HP s0 mo). split; [split; [reflexivity| exact Ho]|].
    eapply hw_of_wc; [exact (proj1 Hwa)| exact Wh].
Qed.

End CloseH.
