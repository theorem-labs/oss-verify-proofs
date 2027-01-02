(** * I6P.ItCw — on a CODES run of inflate_table every visited symbol is below 19 (s1,             , 2026-11-12)

    zlib 1.4's inflate_table leaves base / extra NULL for CODES, so the walk of the 1.4 image (I6P) needs
    [ItCwDef.it_loop_cw] for the model's loop.  It follows from the coverage proof's own invariant:
    [ItCovLoop.IS j st] says the work array holds the sorted symbols and [t_sym st = j], [ItCovLoop.LWr] says a
    sorted symbol is below [codes], and [codes <= 19] for CODES; [ItCovLoop.trip] carries the invariant along
    the loop.  A CODES run reaches the loop only with a complete code (an incomplete one is rejected), which is
    the case ItCovLoop covers.  The hypotheses are ItCovMain's Section Main's, plus the three phase tests that
    lead to the loop.  No model text is changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees ModelRel InftreesCoverage.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ItableModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ItCovBits ItCovPre ItCovMath ItCovStep ItCovLoop ItCovMain.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.I6P Require Import ItCwDef.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Cw.
  Variables (ty : codetype) (lens : arr) (lens_ofs codes : Z) (tbl : arr) (table bits : Z) (work : arr).
  Hypothesis Hcodes : 0 <= codes <= 288.
  Hypothesis Hlens : forall s, 0 <= s < codes -> 0 <= arr_get lens (lens_ofs + s) <= 15.
  Hypothesis HtyC : ty = CODES -> codes <= 19 /\ bits = 7 /\ forall s, 0 <= s < codes -> arr_get lens (lens_ofs + s) <= 7.
  Hypothesis HtyD : ty = DISTS -> codes <= 32.
  Hypothesis Hbits : 1 <= bits <= 15.
  Hypothesis Htable : 0 <= table.
  Hypothesis Hroom : table + it_room ty <= arr_len tbl.
  Hypothesis Hwork : codes <= arr_len work.

  Local Notation Nn := (N lens lens_ofs codes).
  Local Notation Wl := (W lens lens_ofs codes).
  Local Notation mx := (max lens lens_ofs codes).
  Local Notation mn := (min lens lens_ofs codes).
  Local Notation countA := (count lens lens_ofs codes).
  Local Notation offsA := (offs lens lens_ofs codes).
  Local Notation kr := (kraft lens lens_ofs codes 15).
  Local Notation root := (itm_root bits mx mn).
  Local Notation work1 := (snd (it_sort lens lens_ofs codes (offsA, work))).
  Local Notation X := (mkItCtx ty lens lens_ofs table root mx (2 ^ root - 1)).

  Hypothesis Hc : ty = CODES.
  Hypothesis Hmx : mx <> 0.
  Hypothesis Hrj : itm_reject ty mx (it_left_check countA) = false.
  Hypothesis Hne : it_not_enough ty (itm_used root) = false.

  (** a CODES run that is not rejected has a complete code *)
  Lemma cw_complete : kr = 2 ^ 15.
  Proof.
    pose proof Hrj as R. rewrite left_eq in R by eassumption. rewrite Hc in R.
    (*           kr and mx become plain variables here; otherwise the kernel unfolds kraft / max while it
       re-checks the conversions below (about 135 s at Qed). *)
    revert R. generalize kr as K. generalize mx as M. intros M K R.
    destruct (2 ^ 15 <? K) eqn:E; cbn [itm_reject codetype_eqb orb] in R; [discriminate R|].
    rewrite Bool.andb_true_r in R. apply Z.ltb_ge in R. apply Z.ltb_ge in E. lia.
  Qed.

  Lemma cw_max1 : 1 <= mx.
  Proof. pose proof cw_complete as Hk. eapply Hmax1; eassumption. Qed.

  Lemma cw_root : mn <= root <= 15.
  Proof. pose proof cw_complete as Hk. eapply Hroot; eassumption. Qed.

  Lemma cw_fits : it_not_enough ty (2 ^ root) = false.
  Proof. pose proof cw_complete as Hk. pose proof Hne as Q. rewrite used_eq in Q by eassumption. exact Q. Qed.

  Lemma cw_is0 : IS ty lens lens_ofs codes root table 0 (itm_st0 mn table root countA tbl work1).
  Proof. pose proof cw_complete as Hk. pose proof cw_fits as Hf. eapply IS0'; eassumption. Qed.

  Lemma cw_from : forall (n : nat) j st, 0 <= j < Nn -> IS ty lens lens_ofs codes root table j st -> it_loop_cw n X st.
  Proof.
    pose proof cw_complete as Hk. pose proof cw_max1 as Hm1. pose proof cw_root as HR.
    assert (H19 : ty = CODES -> codes <= 19) by (intros Hq; exact (proj1 (HtyC Hq))).
    induction n as [|n IH]; intros j st Hj HI; [exact I|].
    cbn [it_loop_cw]. split.
    - pose proof HI as HI2. unfold IS in HI2. destruct HI2 as (Es & _ & _ & _ & _ & Hw & _).
      rewrite Es, (Hw j Hj).
      assert (B : 0 <= znth 0 Wl j < codes) by (eapply LWr; eassumption).
      pose proof (H19 Hc) as C19. lia.
    - pose proof HI as T. eapply trip in T; try eassumption.
      revert T. destruct (it_step X st) as [st'|st'|st']; cbn [trip_post]; intros T; try exact I.
      destruct T as (Hlt & _ & HI' & _).
      apply (IH (j + 1) st'); [lia | exact HI'].
  Qed.

  Lemma codes_cw : forall n, it_loop_cw n (itm_ctx ty lens lens_ofs table root mx) (itm_st0 mn table root countA tbl work1).
  Proof using All.
    intros n. pose proof cw_complete as Hk. pose proof cw_fits as Hf. pose proof cw_max1 as Hm1. pose proof cw_root as HR.
    rewrite ctx_eq by eassumption.
    apply (cw_from n 0); [| exact cw_is0].
    assert (N1 : 1 <= Nn) by (eapply CN; eassumption). lia.
  Qed.
End Cw.

(** ** s1 2026-11-12 (tree p12): the READ RANGE of any run with codes <= 286: every visited symbol is below 286

    The model keeps lext[29] = 203 (as gzio's graded record does) and the 1.4 image has 71 there, so the walk claims
    lbase / lext from the image only at entries 0 .. 28; [lens_lw] says a LENS run reads no other.  Two cases, as
    inflate_table has them: a complete code (ItCovLoop's invariant, as for CODES above), and the one incomplete code
    it accepts, a single code of length 1 (ItCovMain's Section Single): there the first trip is the last
    ([it_step_break]: count[1] - 1 = 0 and len = max), and its symbol is the sorted one, below codes. *)

Lemma it_step_break : forall x st, wrap16 (arr_get (t_count st) (t_len st) - 1) = 0 -> t_len st = x_max x ->
  exists st', it_step x st = ItBreak st'.
Proof.
  intros x st Hc Hl. unfold it_step. cbv zeta.
  first [ destruct (if _ + 1 <? it_match _ then _ else _) as [hop hval]
        | match goal with |- context [match ?p with pair a b => _ end] => destruct p as [hop hval] end ].
  cbv beta iota. rewrite Hc, Hl, !Z.eqb_refl. cbn [andb]. eexists. reflexivity.
Qed.

Section Lw.
  Variables (ty : codetype) (lens : arr) (lens_ofs codes : Z) (tbl : arr) (table bits : Z) (work : arr).
  Hypothesis Hcodes : 0 <= codes <= 288.
  Hypothesis Hlens : forall s, 0 <= s < codes -> 0 <= arr_get lens (lens_ofs + s) <= 15.
  Hypothesis HtyC : ty = CODES -> codes <= 19 /\ bits = 7 /\ forall s, 0 <= s < codes -> arr_get lens (lens_ofs + s) <= 7.
  Hypothesis HtyD : ty = DISTS -> codes <= 32.
  Hypothesis Hbits : 1 <= bits <= 15.
  Hypothesis Htable : 0 <= table.
  Hypothesis Hroom : table + it_room ty <= arr_len tbl.
  Hypothesis Hwork : codes <= arr_len work.

  Local Notation Nn := (N lens lens_ofs codes).
  Local Notation Wl := (W lens lens_ofs codes).
  Local Notation mx := (max lens lens_ofs codes).
  Local Notation mn := (min lens lens_ofs codes).
  Local Notation countA := (count lens lens_ofs codes).
  Local Notation offsA := (offs lens lens_ofs codes).
  Local Notation kr := (kraft lens lens_ofs codes 15).
  Local Notation root := (itm_root bits mx mn).
  Local Notation work1 := (snd (it_sort lens lens_ofs codes (offsA, work))).
  Local Notation X := (mkItCtx ty lens lens_ofs table root mx (2 ^ root - 1)).

  Hypothesis Hl286 : codes <= 286.
  Hypothesis Hmx : mx <> 0.
  Hypothesis Hrj : itm_reject ty mx (it_left_check countA) = false.
  Hypothesis Hne : it_not_enough ty (itm_used root) = false.

  (** a run that is not rejected has a complete code, or the single code of length 1 *)
  Lemma lw_cases : kr = 2 ^ 15 \/ (kr < 2 ^ 15 /\ mx = 1 /\ ty <> CODES).
  Proof.
    pose proof Hrj as R. rewrite left_eq in R by eassumption.
    (*           kr and mx become plain variables here; otherwise the kernel unfolds kraft / max while it
       re-checks the conversions below (about 135 s at Qed). *)
    revert R. generalize kr as K. generalize mx as M. intros M K R.
    destruct (2 ^ 15 <? K) eqn:E; [cbn [itm_reject] in R; discriminate R|].
    apply Z.ltb_ge in E. cbn [itm_reject] in R.
    destruct (Z.eq_dec K (2 ^ 15)) as [K'|K']; [left; exact K' | right].
    assert (Hlt : K < 2 ^ 15) by lia. split; [exact Hlt|].
    assert (P : (0 <? 2 ^ 15 - K) = true) by (apply Z.ltb_lt; lia).
    rewrite P in R. cbn [andb] in R. apply Bool.orb_false_iff in R. destruct R as [R1 R2].
    split.
    - apply Bool.negb_false_iff in R2. apply Z.eqb_eq in R2. exact R2.
    - intros Ec. rewrite Ec in R1. vm_compute in R1. discriminate R1.
  Qed.

  Lemma lw_from : kr = 2 ^ 15 -> forall (n : nat) j st, 0 <= j < Nn ->
    IS ty lens lens_ofs codes root table j st -> it_loop_lw n X st.
  Proof.
    intros Hk.
    assert (Hm1 : 1 <= mx) by (eapply Hmax1; eassumption).
    assert (HR : mn <= root <= 15) by (eapply Hroot; eassumption).
    assert (H19 : ty = CODES -> codes <= 19) by (intros Hq; exact (proj1 (HtyC Hq))).
    induction n as [|n IH]; intros j st Hj HI; [exact I|].
    cbn [it_loop_lw]. split.
    - pose proof HI as HI2. unfold IS in HI2. destruct HI2 as (Es & _ & _ & _ & _ & Hw & _).
      rewrite Es, (Hw j Hj).
      assert (B : 0 <= znth 0 Wl j < codes) by (eapply LWr; eassumption).
      lia.
    - pose proof HI as T. eapply trip in T; try eassumption.
      revert T. destruct (it_step X st) as [st'|st'|st']; cbn [trip_post]; intros T; try exact I.
      destruct T as (Hlt & _ & HI' & _).
      apply (IH (j + 1) st'); [lia | exact HI'].
  Qed.

  Lemma lw_single : kr < 2 ^ 15 -> mx = 1 -> ty <> CODES ->
    forall n, it_loop_lw n (itm_ctx ty lens lens_ofs table root mx) (itm_st0 mn table root countA tbl work1).
  Proof.
    intros Hkr Hmx1 Hty n.
    assert (SF : cnt lens lens_ofs codes 1 = 1 /\ Nn = 1 /\ mn = 1 /\ root = 1
                 /\ 0 <= znth 0 Wl 0 < codes /\ L lens lens_ofs (znth 0 Wl 0) = 1)
      by (eapply single_facts; eassumption).
    destruct SF as (C1 & N1 & Mn1 & R1 & W0 & L0).
    assert (NR : 0 <= Nn <= codes) by (eapply N_range; eassumption).
    assert (SS : arr_len work1 = arr_len work /\ (forall i, 0 <= i < Nn -> arr_get work1 i = znth 0 Wl i)
                 /\ (forall i, Nn <= i -> arr_get work1 i = arr_get work i))
      by (pose proof (sort_spec lens lens_ofs codes) as S0; cbv zeta in S0; eapply S0; first [eassumption | lia]).
    assert (CS : arr_get countA 1 = cnt lens lens_ofs codes 1)
      by (eapply count_spec; first [eassumption | lia]).
    destruct n as [|n]; [exact I|]. cbn [it_loop_lw]. split.
    - cbn [itm_st0 t_work t_sym]. rewrite (proj1 (proj2 SS) 0 ltac:(lia)). lia.
    - assert (BK : exists st', it_step (itm_ctx ty lens lens_ofs table root mx)
                                       (itm_st0 mn table root countA tbl work1) = ItBreak st').
      { apply it_step_break.
        - cbn [itm_st0 t_count t_len]. rewrite Mn1, CS, C1. reflexivity.
        - cbn [itm_st0 t_len itm_ctx x_max]. rewrite Mn1, Hmx1. reflexivity. }
      destruct BK as (st' & E). rewrite E. exact I.
  Qed.

  Theorem lens_lw : forall n,
    it_loop_lw n (itm_ctx ty lens lens_ofs table root mx) (itm_st0 mn table root countA tbl work1).
  Proof using All.
    intros n. destruct lw_cases as [Hk | (Hkr & Hmx1 & Hty)].
    - assert (Hf : it_not_enough ty (2 ^ root) = false)
        by (pose proof Hne as Q; rewrite used_eq in Q by eassumption; exact Q).
      assert (Hm1 : 1 <= mx) by (eapply Hmax1; eassumption).
      assert (HR : mn <= root <= 15) by (eapply Hroot; eassumption).
      rewrite ctx_eq by eassumption.
      apply (lw_from Hk n 0); [| eapply IS0'; eassumption].
      assert (N1 : 1 <= Nn) by (eapply CN; eassumption). lia.
    - exact (lw_single Hkr Hmx1 Hty n).
  Qed.
End Lw.
