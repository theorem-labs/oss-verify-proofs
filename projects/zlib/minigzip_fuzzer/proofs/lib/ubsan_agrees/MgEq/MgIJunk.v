(** * MgEq.MgIJunk — IJUNK (S5's P4): the plain inflate (junk in the state block and the window) against MgRef's
      (zeros), as        's RI and its four HI_* fields (       , 2026-11-03; TL 22:18Z item 1 Route I, note
      ijunk-i4-price-2258)

    [RI_mg i1 i2] (plain first): the inflate states are E1's [InflateIeq.SEQ] twins; the plain one is UI with
    wbits >= 8 (so WCL); its stream is in range; the two streams agree but for data_type; both or neither hold a window.
    - [HI_init2_mg]: inflateInit2(31) on the plain block's junk against MgRef's zeros ([init31_seq], [init31_ui]);
    - [HI_inflate_mg]: one inflate call, at every arm of IRealS's [gi_inflate_of] (no window yet and none asked, the
      window granted with different bytes on the two sides, denied, or already there): E1's [inflate_p_cong] at
      R2/ZJunkW's oracles,        's [inflate_den_cong]; UI after by InflateCall's [inflate_p_post] / IRealSPost's
      [inflate_den_post], the bounds by their IPOST;
    - [HI_reset_mg]:        's [seq_reset] / [ui_reset] (GzI/IResetM's text, copied without its IRepS import);
    - [HI_end_mg]: the two frees.
    The wbits facts [WB8_P] / [WB8_D] are MgEq/MgIJunkWb's [inflate_p_wb8] / [inflate_den_wb8] at [ivar_ref].
    No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate HarnessKit HarnessFacts InflateInv InflateInvW InflateInvCall InflateInvApi InflateCall InflateIeq InflateIeqApi InflateIeqHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS IRealSCong IRealSPost.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzModelsRS GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.R2 Require Import ZRun ZJunkW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgPDW MgPDPaths MgPDNodes MgRef MgSound MgIJunkWb.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* ------------------------------------------------------------------------- *)
(*        's reset facts (GzI/IResetM), without IRepS                        *)
(* ------------------------------------------------------------------------- *)

Ltac rkp := unfold rk_upd; cbn [iset_back iset_sane iset_next iset_distcode iset_lencode iset_bits iset_hold iset_head iset_dmax
  iset_flags iset_havedict iset_last iset_mode iset_total
  is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
  is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
  is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk].
Ltac rwp := unfold rw_upd; cbn [iset_wnext iset_whave iset_wsize
  is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
  is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
  is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk].

Lemma seq_rk : forall s1 s2, SEQ s1 s2 -> SEQ (rk_upd s1) (rk_upd s2).
Proof.
  intros s1 s2 SQ. unfold SEQ, SEQX in *.
  destruct SQ as (E & C & LL & LO & WA & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & HWD & HVo).
  split; [unfold icoreq in *; rkp; injection E; intros; congruence|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; intros [H|H]; discriminate H|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
  split; [rkp; unfold LENLENS, HEAD; intros H; lia|].
  split; [rkp; unfold CODELENS, HEAD; intros H; lia|].
  split; [rkp; intros _ i Hi; lia|].
  split; [exact WD|].
  split; [| intros H; exfalso; revert H; rkp; vm_compute; discriminate].
  unfold WDW in *. destruct HWD as (W1 & _ & W3). split; [exact W1|]. split; [reflexivity| exact W3].
Qed.

Lemma seq_rw : forall s1 s2, SEQ s1 s2 -> SEQ (rw_upd s1) (rw_upd s2).
Proof.
  intros s1 s2 SQ. unfold SEQ, SEQX in *.
  destruct SQ as (E & C & LL & LO & WA & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & HWD & HVo).
  split; [unfold icoreq in *; unfold rw_upd; cbn [iset_wnext iset_whave iset_wsize
    is_mode is_last is_wrap is_havedict is_flags is_dmax is_total is_head is_wbits is_wsize is_whave is_wnext
    is_window_blk is_hold is_bits is_lencode is_distcode is_next is_sane is_back is_self_blk]; injection E; intros; congruence|].
  split; [exact C|]. split; [exact LL|]. split; [exact LO|]. split; [exact WA|]. split; [exact LE|]. split; [exact LB|]. split; [exact LD|].
  split; [exact LY|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
  split; [exact LN|]. split; [exact CL|]. split; [exact CD|].
  split; [intros i Hi; exfalso; change (is_whave (rw_upd s1)) with 0 in Hi; lia|].
  split; [| unfold rw_upd; cbn [iset_wnext iset_whave iset_wsize is_mode is_have]; exact HVo].
  unfold WDW in *. destruct HWD as (W1 & W2 & _ & _ & _ & W6).
  unfold rw_upd. cbn [iset_wnext iset_whave iset_wsize is_wbits is_sane is_whave is_wsize is_wnext is_window_blk is_window].
  split; [exact W1|]. split; [exact W2|]. split; [lia|]. split; [lia|]. split; [intros H; exfalso; apply H; reflexivity|].
  destruct (is_window_blk s1); [destruct W6 as (W6 & _); split; [exact W6| left; reflexivity]
                                | destruct W6 as (_ & W6); split; [reflexivity| exact W6]].
Qed.

Lemma seq_reset : forall s1 s2, SEQ s1 s2 -> SEQ (rk_upd (rw_upd s1)) (rk_upd (rw_upd s2)).
Proof. intros s1 s2 SQ. apply seq_rk, seq_rw, SQ. Qed.

Ltac conj_map2 H :=
  lazymatch type of H with
  | ?A /\ ?B => let H1 := fresh in let H2 := fresh in destruct H as [H1 H2];
      split; [first [exact H1 | lia | (vm_compute; reflexivity) | (vm_compute; split; discriminate)] | conj_map2 H2]
  | _ => first [exact H | lia | (vm_compute; reflexivity)]
  end.

Lemma ui_reset : forall iv s (z : zstrm), iv_aux iv = true -> inflateStateCheck s = false ->
  UI s -> UI (rk_upd (rw_upd s)).
Proof.
  intros iv s z AX CK (HUR & SI & _ & _).
  pose proof SI as (_ & _ & (A1 & A2 & A3) & _).
  destruct (reset_ok iv s z _ _ _ (r_model iv s z AX CK) eq_refl A1 A2 A3) as (SI' & BS' & CK').
  split; [| exact (conj SI' (conj BS' CK'))].
  unfold UR in *. destruct HUR as (SR & BH & WM).
  split; [| split].
  - unfold SRNGq in *. rkp. rwp. unfold HEAD, SYNC in *. conj_map2 SR.
  - rkp. cbn. lia.
  - rkp. rwp. destruct (is_window_blk s); destruct WM as (WL & _).
    all: split; [exact WL| first [left; reflexivity| reflexivity]].
Qed.

(* ------------------------------------------------------------------------- *)
(* inflateInit2(31) at any junk (pc-inflate's R2/ZD0 at one reset)            *)
(* ------------------------------------------------------------------------- *)

Lemma init31_eq : forall j, init31 j = (rk_upd (rw_upd (init31_pre j)), zrk (init31_pre j) iz0).
Proof. intros j. unfold init31. rewrite (r_model ivar_ref (init31_pre j) iz0 iv_aux_ref eq_refl). reflexivity. Qed.

Lemma init31_seq : forall j1 j2, SEQ (fst (init31 j1)) (fst (init31 j2)).
Proof.
  intros j1 j2. rewrite !init31_eq. cbn [fst].
  unfold SEQ, SEQX, icoreq, WDW, rk_upd, rw_upd, init31_pre, iinit_pre.
  cbn -[init_u32 init_u64 init_u16 iarr_u16_of iarr_u32_of swrap32 Z.pow Z.le Z.lt arr_len arr_get arr_make order_a].
  repeat match goal with |- _ /\ _ => split end.
  all: try reflexivity.
  all: try (intros X; discriminate X).
  all: try (unfold iarr_u16_of, iarr_u32_of; rewrite !arr_len_init; reflexivity).
  all: try (intros; exfalso; lia).
  all: try lia.
  all: try (rewrite arr_len_make; lia).
  all: try (left; reflexivity).
Qed.

Lemma init31_z : forall j, snd (init31 j) = iz0.
Proof. intros j. rewrite init31_eq. cbn [snd]. unfold zrk. cbv zeta. rewrite wrap_pre. reflexivity. Qed.

Lemma init31_wbits : forall j, is_wbits (fst (init31 j)) = 15.
Proof. intros j. rewrite init31_eq. reflexivity. Qed.

(** pc-inflate's R2/ZD0 range facts and its UR closer, copied. *)
Lemma init_u16_rng : forall g b i, 0 <= init_u16 g b i < 2 ^ 16.
Proof.
  intros. unfold init_u16. pose proof (wrap8_range (g (b + 2 * i))). pose proof (wrap8_range (g (b + 2 * i + 1))).
  change (2 ^ 8) with 256 in *. change (2 ^ 16) with 65536. lia.
Qed.

Lemma init_u32_rng : forall g b i, 0 <= init_u32 g b i < 2 ^ 32.
Proof.
  intros. unfold init_u32. pose proof (init_u16_rng g b (2 * i)). pose proof (init_u16_rng g b (2 * i + 1)).
  change (2 ^ 16) with 65536 in *. change (2 ^ 32) with 4294967296. lia.
Qed.

Lemma init_u64_rng : forall g b i, 0 <= init_u64 g b i < 2 ^ 64.
Proof.
  intros. unfold init_u64. pose proof (init_u32_rng g b (2 * i)). pose proof (init_u32_rng g b (2 * i + 1)).
  change (2 ^ 32) with 4294967296 in *. change (2 ^ 64) with 18446744073709551616. lia.
Qed.

Ltac ur_close :=
  first
    [ match goal with |- context [init_u64 ?g ?b ?i] => pose proof (init_u64_rng g b i); lia end
    | match goal with |- context [init_u32 ?g ?b ?i] => pose proof (init_u32_rng g b i); lia end
    | (intros i Hi; unfold iarr_u16_of, iarr_u32_of; rewrite arr_get_init; first [apply init_u16_rng | apply init_u32_rng])
    | (unfold iarr_u16_of, iarr_u32_of; rewrite arr_get_init;
       first [ match goal with |- context [init_u16 ?g ?b ?k] => pose proof (init_u16_rng g b k); lia end
             | match goal with |- context [init_u32 ?g ?b ?k] => pose proof (init_u32_rng g b k); lia end ])
    | (intros i Hi; rewrite arr_len_make in Hi; lia)
    | (match goal with H : context [arr_len (arr_make _ _)] |- _ => rewrite arr_len_make in H; lia end)
    | (intros H; exfalso; apply H; reflexivity)
    | (right; unfold HEAD, SYNC; lia)
    | (rewrite arr_len_make; reflexivity)
    | reflexivity
    | lia
    | (unfold HEAD, SYNC; lia)
    | (vm_compute; first [reflexivity | (intros H; discriminate H)])
    | (match goal with |- ?G => idtac "URGOAL" G end; fail) ].

(** UI right after inflateInit2(31): ZD0's UI0_ok at the first reset. *)
Theorem init31_ui : forall j, UI (fst (init31 j)).
Proof.
  intros j. unfold init31.
  destruct (inflateReset ivar_ref (init31_pre j) iz0) as [[s' z'] rc] eqn:E. cbn [fst].
  assert (Hm : is_mode (init31_pre j) = HEAD) by reflexivity.
  pose proof (ireset_head_ok ivar_ref (init31_pre j) iz0 Hm) as R. rewrite E in R. cbn [snd] in R.
  assert (A1 : arr_len (is_lens (init31_pre j)) = 320) by reflexivity.
  assert (A2 : arr_len (is_work (init31_pre j)) = 288) by reflexivity.
  assert (A3 : arr_len (is_codes (init31_pre j)) = 1444) by reflexivity.
  destruct (reset_ok ivar_ref _ _ s' z' rc E R A1 A2 A3) as (SI & BS & CK).
  assert (Es : s' = fst (fst (inflateReset ivar_ref (init31_pre j) iz0))) by (rewrite E; reflexivity).
  split; [| exact (conj SI (conj BS CK))].
  rewrite Es. clear.
  unfold UR, SRNGq, init31_pre, iinit_pre, inflateReset, inflateResetKeep, auxp.
  cbn -[init_u16 init_u32 init_u64 arr_init arr_make arr_len arr_get Z.pow iarr_u16_of iarr_u32_of].
  repeat split; ur_close.
Qed.

(* ------------------------------------------------------------------------- *)
(* The relation                                                              *)
(* ------------------------------------------------------------------------- *)

(** Two streams that agree but for data_type; a stream in range. *)
Definition zeq_dt (z1 z2 : zstrm) : Prop := z2 = zs_with_dt z1 (zs_data_type z2).
Definition zok (z : zstrm) : Prop :=
  0 <= zs_total_in z < 2 ^ 64 /\ 0 <= zs_total_out z < 2 ^ 64 /\ 0 <= zs_adler z < 2 ^ 64
  /\ - 2 ^ 31 <= zs_data_type z < 2 ^ 31.

Definition RI_mg (i1 : GISR) (i2 : MRIS) : Prop :=
  SEQ (ii_x i1) (ii_x i2) /\ UI (ii_x i1) /\ 8 <= is_wbits (ii_x i1) /\ zok (ii_z i1) /\ zeq_dt (ii_z i1) (ii_z i2)
  /\ (ii_w i1 = None <-> ii_w i2 = None).

Lemma wcl_of_wb8 : forall s, 8 <= is_wbits s -> WCL s.
Proof. intros s H E. lia. Qed.

Lemma check_seq : forall s1 s2, SEQ s1 s2 -> inflateStateCheck s2 = inflateStateCheck s1.
Proof. intros s1 s2 SQ. unfold inflateStateCheck. rewrite (SEQ_mode s1 s2 SQ). reflexivity. Qed.

Lemma izc_dt : forall {p1 p2} (i1 : istate p1) (i2 : istate p2) inb ao, zeq_dt (ii_z i1) (ii_z i2) ->
  izc i2 inb ao = zc_dt (izc i1 inb ao) (zs_data_type (ii_z i2)).
Proof. intros p1 p2 i1 i2 inb ao E. unfold izc, zc_dt. cbn [zc_input zc_avail_out zc_strm]. rewrite <- E. reflexivity. Qed.

Lemma zeq_dt_ret : forall r1 r2, zret_dteq r1 r2 -> zeq_dt (zr_strm r1) (zr_strm r2).
Proof.
  intros [c1 o1 [a1 b1 d1 t1 m1] rc1] [c2 o2 [a2 b2 d2 t2 m2] rc2] (_ & _ & _ & Ei & Eo & Ea & Em).
  cbn in *. unfold zeq_dt, zs_with_dt. cbn. subst. reflexivity.
Qed.

Lemma zok_ret : forall r, zret_ok r -> zok (zr_strm r).
Proof. intros r (_ & H1 & H2 & H3 & H4). split; [exact H1| split; [exact H2| split; [exact H3| exact H4]]]. Qed.

(** The reset on the streams. *)
Lemma zeq_dt_zrk : forall s1 s2 z1 z2, is_wrap s2 = is_wrap s1 -> zeq_dt z1 z2 -> zeq_dt (zrk s1 z1) (zrk s2 z2).
Proof.
  intros s1 s2 [a1 b1 c1 d1 m1] [a2 b2 c2 d2 m2] Ew E. unfold zeq_dt, zs_with_dt in *. cbn in E.
  injection E as -> -> -> ->. unfold zrk. cbv zeta. rewrite Ew.
  destruct (negb (is_wrap s1 =? 0)); reflexivity.
Qed.

Lemma zok_zrk : forall s z, zok z -> zok (zrk s z).
Proof.
  intros s [a b c d m] (Z1 & Z2 & Z3 & Z4). unfold zok, zrk. cbv zeta. cbn in *.
  destruct (negb (is_wrap s =? 0)); cbn; [| repeat split; lia].
  pose proof (Z.land_ones (is_wrap s) 1 ltac:(lia)) as L. change (Z.ones 1) with 1 in L. rewrite L.
  pose proof (Z.mod_pos_bound (is_wrap s) (2 ^ 1) ltac:(lia)). repeat split; lia.
Qed.

Section IJ.
Local Notation ZNF := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.ZIface.Z_NO_FLUSH.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable nameok : Fs.Fs -> Prop.
Variable ne : node -> Model -> Prop.
Hypothesis NE_NOMEM : forall n mo, ne n mo -> no_enomemG n mo.
Local Notation ops1 := (gr_opsMg vsnprintf).
Local Notation ops2 := (mrefops vsnprintf).

(** wbits >= 8 is kept (MgEq/MgIJunkWb). *)
Lemma WB8_P : forall ans s zc flush, 8 <= is_wbits s -> 8 <= is_wbits (fst (fst (inflate_p ivar_ref ans s zc flush))).
Proof. exact (inflate_p_wb8 ivar_ref). Qed.
Lemma WB8_D : forall s zc flush, 8 <= is_wbits s -> 8 <= is_wbits (fst (inflate_den ivar_ref s zc flush)).
Proof. exact (inflate_den_wb8 ivar_ref). Qed.

(** The relation an inflate call's results meet (MgNameOk's HI_inflate). *)
Definition RIZ (inb : list Z) (ao : Z) (r1 : GISR * Z * list Z * Z * option (list Z))
    (r2 : MRIS * Z * list Z * Z * option (list Z)) : Prop :=
  RI_mg (iz_st r1) (iz_st r2) /\ iz_used r1 = iz_used r2 /\ iz_out r1 = iz_out r2 /\ iz_rc r1 = iz_rc r2
  /\ iz_msg r1 = iz_msg r2 /\ 0 <= iz_used r1 <= zlen inb /\ zlen (iz_out r1) <= Z.max 0 ao.

Lemma post_p : forall ans s zc flush, UI s -> zcall_ok zc -> WCL s ->
  UI (fst (fst (inflate_p ivar_ref ans s zc flush))) /\ IPOST zc (snd (fst (inflate_p ivar_ref ans s zc flush))).
Proof.
  intros ans s zc flush U ZC WC. pose proof (inflate_p_post ivar_ref ans s zc flush U ZC WC) as H.
  destruct (inflate_p ivar_ref ans s zc flush) as [p a]. exact H.
Qed.

(** ifin on twin results, with the plain side's post. *)
Lemma ifin_RIZ : forall (i1 : GISR) (i2 : MRIS) inb ao w1 w2 p1 p2,
  RZS p1 p2 -> UI (fst p1) -> 8 <= is_wbits (fst p1) -> IPOST (izc i1 inb ao) (snd p1) ->
  (w1 = None <-> w2 = None) ->
  RIZ inb ao (ifin i1 w1 p1) (ifin i2 w2 p2).
Proof.
  intros i1 i2 inb ao w1 w2 [s1 r1] [s2 r2] [D SQ] U WB (ZO & Hc & Ho & _) Hw. cbn [fst snd] in *.
  pose proof D as (Ec & Eu & Eo & _ & _ & _ & Em).
  unfold RIZ, RI_mg, ifin, iz_st, iz_used, iz_out, iz_rc, iz_msg. cbn [fst snd ii_x ii_z ii_w].
  split; [split; [exact SQ| split; [exact U| split; [exact WB| split; [exact (zok_ret r1 ZO)|
          split; [exact (zeq_dt_ret r1 r2 D)| exact Hw]]]]]|].
  split; [symmetry; exact Eu|]. split; [symmetry; exact Eo|]. split; [symmetry; exact Ec|].
  split; [rewrite Em; reflexivity|].
  unfold izc in Hc, Ho. cbn [zc_input zc_avail_out] in Hc, Ho. unfold zlength in Hc, Ho. rewrite length_map in Hc.
  unfold zlen. split; [exact Hc| lia].
Qed.

Lemma RIZ_err : forall (i1 : GISR) (i2 : MRIS) inb ao, RI_mg i1 i2 ->
  RIZ inb ao (i1, 0, [], Z_STREAM_ERROR, None) (i2, 0, [], Z_STREAM_ERROR, None).
Proof.
  intros i1 i2 inb ao H. unfold RIZ, iz_st, iz_used, iz_out, iz_rc, iz_msg. cbn [fst snd].
  split; [exact H|]. repeat split; try reflexivity; unfold zlen; cbn [length]; lia.
Qed.

(** HI_inflate at the instances. *)
Theorem HI_inflate_mg : forall i1 i2 inb ao, RI_mg i1 i2 ->
  RMiE nameok ne
    (fun r1 r2 => RI_mg (iz_st r1) (iz_st r2) /\ iz_used r1 = iz_used r2 /\ iz_out r1 = iz_out r2 /\ iz_rc r1 = iz_rc r2
                  /\ iz_msg r1 = iz_msg r2 /\ 0 <= iz_used r1 <= zlen inb /\ zlen (iz_out r1) <= Z.max 0 ao)
    (gi_inflate ops1 i1 inb ao) (gi_inflate ops2 i2 inb ao).
Proof.
  intros i1 i2 inb ao HR. change (RMiE nameok ne (RIZ inb ao) (gi_inflate_of g_malloc g_fresh i1 inb ao)
                                    (gi_inflate_of r_malloc r_fresh i2 inb ao)).
  pose proof HR as (SQ & U & WB & ZO & ZE & Hw).
  unfold gi_inflate_of. cbv zeta.
  destruct (izc_ok inb ao) eqn:Hok; cbn [negb].
  2:{ apply RMiE_ret. apply RIZ_err. exact HR. }
  rewrite (izc_dt i1 i2 inb ao ZE).
  set (zc := izc i1 inb ao). set (d := zs_data_type (ii_z i2)).
  set (s1 := ii_x i1). set (s2 := ii_x i2).
  assert (ZC : zcall_ok zc) by (destruct ZO as (Z1 & Z2 & Z3 & Z4); apply izc_zcall_ok; assumption).
  assert (WC : WCL s1) by (apply wcl_of_wb8; exact WB).
  pose proof (inflate_p_cong hnone hnone 6 s1 s2 zc d ZNF (hq_refl _) U ZC WC SQ) as [E0 R0].
  rewrite hans_none in E0, R0.
  destruct (post_p None s1 zc ZNF U ZC WC) as [U0 I0].
  pose proof (WB8_P None s1 zc ZNF WB) as WB0.
  destruct (ii_w i1) as [w1|] eqn:Ew1; destruct (ii_w i2) as [w2|] eqn:Ew2.
  - (* a window on both sides *)
    apply RMiE_ret.
    apply (ifin_RIZ i1 i2 inb ao (Some w1) (Some w2) _ _ R0 U0 WB0 I0). split; discriminate.
  - exfalso. destruct Hw as [_ Hw]. specialize (Hw eq_refl). discriminate Hw.
  - exfalso. destruct Hw as [Hw _]. specialize (Hw eq_refl). discriminate Hw.
  - (* no window yet *)
    rewrite E0.
    destruct (snd (inflate_p ivar_ref None s1 zc ZNF)) as [n|].
    + eapply RMiE_bind; [apply RMiE_malloc; exact NE_NOMEM|].
      intros [pw1|] [pw2|] Hs; cbn in Hs; try contradiction.
      * eapply RMiE_bind; [apply RMiE_fresh|]. intros jw1 jw2 _.
        apply RMiE_ret.
        pose proof (inflate_p_cong (hwin (jorc jw1)) (hwin (jorc jw2)) 6 s1 s2 zc d ZNF
                      (fun k => eq_refl) U ZC WC SQ) as [_ R1].
        rewrite !hans_win in R1.
        destruct (post_p (Some (IB_WINDOW, jorc jw1)) s1 zc ZNF U ZC WC) as [U1 I1].
        pose proof (WB8_P (Some (IB_WINDOW, jorc jw1)) s1 zc ZNF WB) as WB1.
        apply (ifin_RIZ i1 i2 inb ao (Some pw1) (Some pw2) _ _ R1 U1 WB1 I1). split; discriminate.
      * apply RMiE_ret.
        pose proof (inflate_den_cong s1 s2 zc d ZNF U ZC WC SQ) as RD.
        pose proof (inflate_den_post ivar_ref s1 zc ZNF U ZC WC) as [UD ID].
        pose proof (WB8_D s1 zc ZNF WB) as WBD.
        apply (ifin_RIZ i1 i2 inb ao None None _ _ RD UD WBD ID). split; intros _; reflexivity.
    + apply RMiE_ret. apply (ifin_RIZ i1 i2 inb ao None None _ _ R0 U0 WB0 I0). split; intros _; reflexivity.
Qed.

(** HI_init2 at the instances: the state block's malloc, its junk against MgRef's zeros, inflateInit2(31). *)
Theorem HI_init2_mg : RMiE nameok ne (Rsum RI_mg eq) (gi_init2 ops1) (gi_init2 ops2).
Proof.
  change (RMiE nameok ne (Rsum RI_mg eq) (gi_init2_of g_malloc g_fresh) (gi_init2_of r_malloc r_fresh)).
  unfold gi_init2_of.
  eapply RMiE_bind with (Ra := Rsum (fun (_ : gptr) (_ : Z) => True) eq).
  { eapply RMiE_bind; [apply RMiE_malloc; exact NE_NOMEM|].
    intros [p1|] [p2|] Hs; cbn in Hs; try contradiction; apply RMiE_ret; cbn; first [exact I| reflexivity]. }
  intros [p1|c1] [p2|c2] Hr; cbn in Hr; try contradiction.
  - eapply RMiE_bind; [apply RMiE_fresh|]. intros j1 j2 _.
    pose proof (init31_seq j1 j2) as SQ. pose proof (init31_ui j1) as U. pose proof (init31_wbits j1) as WB.
    pose proof (init31_z j1) as Z1. pose proof (init31_z j2) as Z2.
    destruct (init31 j1) as [x1 z1]. destruct (init31 j2) as [x2 z2]. cbn [fst snd] in *. subst z1 z2.
    apply RMiE_ret. cbn [Rsum]. unfold RI_mg. cbn [ii_x ii_z ii_w].
    split; [exact SQ|]. split; [exact U|]. split; [lia|].
    split; [unfold zok; cbn; lia|]. split; [reflexivity| split; intros _; reflexivity].
  - subst c2. apply RMiE_ret. cbn. reflexivity.
Qed.

(** HI_reset at the instances. *)
Theorem HI_reset_mg : forall i1 i2, RI_mg i1 i2 -> RI_mg (gi_reset ops1 i1) (gi_reset ops2 i2).
Proof.
  intros i1 i2 HR. change (RI_mg (gi_reset_of i1) (gi_reset_of i2)).
  pose proof HR as (SQ & U & WB & ZO & ZE & Hw).
  unfold gi_reset_of.
  destruct (inflateStateCheck (ii_x i1)) eqn:CK.
  - assert (CK2 : inflateStateCheck (ii_x i2) = true) by (rewrite (check_seq _ _ SQ); exact CK).
    unfold inflateReset. rewrite CK, CK2. cbv beta iota.
    unfold RI_mg in *. cbn [ii_x ii_z ii_w]. exact HR.
  - assert (CK2 : inflateStateCheck (ii_x i2) = false) by (rewrite (check_seq _ _ SQ); exact CK).
    rewrite (r_model ivar_ref (ii_x i1) (ii_z i1) iv_aux_ref CK), (r_model ivar_ref (ii_x i2) (ii_z i2) iv_aux_ref CK2).
    cbv beta iota.
    assert (Ew : is_wrap (ii_x i2) = is_wrap (ii_x i1)).
    { destruct SQ as [E _]. unfold icoreq in E. injection E. intros. congruence. }
    unfold RI_mg. cbn [ii_x ii_z ii_w].
    split; [apply seq_reset; exact SQ|].
    split; [exact (ui_reset ivar_ref (ii_x i1) (ii_z i1) iv_aux_ref CK U)|].
    split; [rkp; rwp; exact WB|].
    split; [apply zok_zrk; exact ZO|].
    split; [apply zeq_dt_zrk; [exact Ew| exact ZE]| exact Hw].
Qed.

(** HI_end at the instances: the window (if any), then the state block. *)
Theorem HI_end_mg : forall i1 i2, RI_mg i1 i2 -> RMiE nameok ne eq (gi_end ops1 i1) (gi_end ops2 i2).
Proof.
  intros i1 i2 HR. change (RMiE nameok ne eq (gi_end_of g_free i1) (gi_end_of r_free i2)).
  pose proof HR as (SQ & _ & _ & _ & _ & Hw).
  unfold gi_end_of. rewrite (check_seq _ _ SQ).
  destruct (inflateStateCheck (ii_x i1)); [apply RMiE_ret; reflexivity|].
  eapply RMiE_bind with (Ra := fun (_ _ : unit) => True).
  { destruct (ii_w i1) as [w1|] eqn:Ew1; destruct (ii_w i2) as [w2|] eqn:Ew2.
    - apply RMiE_free; exact NE_NOMEM.
    - exfalso. destruct Hw as [_ Hw]. specialize (Hw eq_refl). discriminate Hw.
    - exfalso. destruct Hw as [Hw _]. specialize (Hw eq_refl). discriminate Hw.
    - apply RMiE_ret. exact I. }
  intros [] [] _. eapply RMiE_bind; [apply RMiE_free; exact NE_NOMEM|]. intros [] [] _. apply RMiE_ret. reflexivity.
Qed.

End IJ.
