(*         (ZD2_P, deflateSetDictionary,           ): the P twin of                  , for setdict's E1 body on the P
   image (D6P/SetDict6pD.sd_body, + 0x1ac .. + 0x48) as a walk step, on ZdRepP's srep_at. In: srep_at of the state after
   the walk's stores (ZdSetDictSrP), the input cursors naming the dictionary's tail, ZdSetDictBrP's environment. The
   E1 state is the srep twin with the call's stream (the
   driver's avail_out: avo), the gzhead pointer (gzo), and ins_h / match_start taken mod 2^32 (nm); SetDict6uM / N move
   the model back. Out: srep_at of the model's tail (sdf), memory changed only in the stream's intervals and the free
   stack. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import ZSLayout DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p Callee6p FillWin6Ap SetDict6pD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdFrameP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeflPostP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdDeflRepP.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation SL := AddrP.d_static_l_desc.
#[local] Abbreviation SD := AddrP.d_static_d_desc.
#[local] Abbreviation SB := AddrP.d_static_bl_desc.
#[local] Abbreviation sdf := SetDict6pD.sdf.

Lemma cell_eqmod : forall (m : mem) a (w : nat) v v',
  MemRel.cell DPImg.psegs m a w v -> v mod 2 ^ (8 * Z.of_nat w) = v' mod 2 ^ (8 * Z.of_nat w) ->
  MemRel.cell DPImg.psegs m a w v'.
Proof.
  intros m a w v v' C E. unfold MemRel.cell in *. rewrite (FillWinMem.Z_to_le_bytes_eqm w v' v) by (symmetry; exact E). exact C.
Qed.

(** the state with ins_h, match_start, wrap and the stream zapped: dsl_scalars reads only the rest *)
Definition cs0 : cstrm := mkCS (arr_of_list []) 0 0 [] 0 0 0 0 0 0.
Definition zapd (s : deflate_state) : deflate_state := set_strm (set_wrap (nm s 0 0) 0) cs0.

(* speed (     /     ;                     , FOR G08              ; proofs only, statements unchanged): zapd_eq by two
   setter lemmas over a VARIABLE state and rewrites (was a two-record injection: Qed 3.5 s u at zr13) *)
Lemma zapd_restore : forall X a b w s,
  set_strm (set_wrap (nm (zapd X) a b) w) s = set_strm (set_wrap (nm X a b) w) s.
Proof. intros [] a b w s. reflexivity. Qed.
Lemma zapd_self : forall B,
  B = set_strm (set_wrap (nm B (ds_ins_h B) (ds_match_start B)) (ds_wrap B)) (ds_strm B).
Proof. intros []. reflexivity. Qed.

Lemma zapd_eq : forall A B, zapd A = zapd B ->
  B = set_strm (set_wrap (nm A (ds_ins_h B) (ds_match_start B)) (ds_wrap B)) (ds_strm B).
Proof.
  intros A B E. rewrite <- (zapd_restore A), E, zapd_restore. apply zapd_self.
Qed.

(* speed (    ;                     , FOR G08): dsl_cong's 60-field update as ONE structural pass (             's
   fupd_all / fields_upd_all method,            "do-60 FIELD SPLITS"); the old `do 60 (destruct k ..; cbn in HL, HV, HV')`
   re-reduced nth_error at every depth (quadratic; 2.53 s u at load 134) *)
Fixpoint fupd3 (P : Z -> nat -> Z -> Z -> Prop) (L : list (Z * nat)) (vs vs' : list Z) : Prop :=
  match L, vs, vs' with
  | [], [], [] => True
  | (o, w) :: L', v :: r, v' :: r' => P o w v v' /\ fupd3 P L' r r'
  | _, _, _ => False
  end.
Lemma fields_upd3 : forall (m m' : mem) A L vs vs',
  MemRel.fields psegs m A L vs ->
  fupd3 (fun o w v v' => MemRel.cell psegs m (A + o) w v -> MemRel.cell psegs m' (A + o) w v') L vs vs' ->
  MemRel.fields psegs m' A L vs'.
Proof.
  intros m m' A L. induction L as [|[o w] L IH]; intros vs vs' HF HU.
  - destruct vs; destruct vs'; cbn [fupd3 MemRel.fields] in HF, HU |- *; tauto.
  - destruct vs as [|v vs]; destruct vs' as [|v' vs']; cbn [fupd3 MemRel.fields] in HF, HU |- *; try contradiction.
    destruct HF as [C HF]. destruct HU as [HU1 HU]. split; [exact (HU1 C)| exact (IH vs vs' HF HU)].
Qed.

Lemma dsl_cong : forall (m : mem) S p A B,
  dsl_scalars DPImg.psegs SL SD SB m S p A -> zapd A = zapd B ->
  C32 (ds_ins_h A) (ds_ins_h B) -> C32 (ds_match_start A) (ds_match_start B) -> C32 (ds_wrap A) (ds_wrap B) ->
  dsl_scalars DPImg.psegs SL SD SB m S p B.
Proof.
  intros m S p A B H E Ha Hb Hw. rewrite (zapd_eq A B E).
  set (a := ds_ins_h B) in *. set (b := ds_match_start B) in *. set (w := ds_wrap B) in *. clearbody a b w.
  unfold dsl_scalars in *. change DPImg.psegs with psegs in *.
  eapply fields_upd3; [exact H|].
  unfold C32 in Ha, Hb, Hw.
  cbn [fupd3 DSLayout.dsl_layout DSLayout.dsl_vals].
  repeat split.
  all: intros C; first [ exact C
                       | apply (cell_eqmod _ _ _ _ _ C); change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32);
                         first [ exact Ha | exact Hb | exact Hw ] ].
Qed.

(* ===================================================================== *)
(** ** srep_at after the E1 body (ZdDeflPostP.srep_at_after), from the body's post and the model's relations *)

(** the struct's tree arrays (S + 212 .. S + 5881) survive a write set apart from them *)
Lemma arrays_agree : forall F (m m' : mem) S A,
  DS6p.ds6p_arrays m S A -> MemRel.agree_out F m m' -> MemRel.disj_franges F (S + 212) 5669 ->
  0 <= S -> S + 5881 <= 2 ^ 64 -> DS6p.ds6p_arrays m' S A.
Proof.
  intros F m m' S A H AG D H0 H1.
  assert (SUB : forall P n, S + 212 <= P -> P + n <= S + 5881 -> MemRel.disj_franges F P n).
  { intros P n Ha Hb x Hx. apply D. lia. }
  unfold DS6p.ds6p_arrays, dsl_arrays in *.
  destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  repeat split; (eapply MemRel.cells_agree_out; [exact AG | apply SUB; lia | cbn; lia | lia | lia | eassumption]).
Qed.

(** the pending buffer survives a write set apart from it *)
Lemma pend_agree : forall F (m m' : mem) p A S,
  DS6p.ds6p_pendA m p A -> MemRel.agree_out F m m' ->
  MemRel.disj_franges F (p_pending_buf p) (arr_len (ds_pending_buf A)) ->
  ZdRepP.dsk_inv A S p -> DS6p.ds6p_pendA m' p A.
Proof.
  intros F m m' p A S H AG D IV.
  destruct IV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BR & B47 & _).
  unfold DS6p.ds6p_pendA in *.
  eapply MemRel.cells_agree_out; [exact AG | rewrite Z.mul_1_l; exact D | cbn; lia | | | exact H]; clear - BR B47; lia.
Qed.

(** srep_at of the tail's state. [Y] is the model's state after fill_window and setdict_outer (on the twin, kz-equal to
    [X1]); the E1 body ran on [Ye], its image with the driver's avail_out, the gzhead pointer and ins_h / match_start
    congruent mod 2^32. [F] is the body's write set *)
Lemma sd_post_srep : forall (m m' : mem) L HA pv z1 X1 S p gh F Y a2 b2 cap w wr (st' : cstrm) inp outp resv ma,
  ZdRepP.srep_at m L HA pv z1 X1 S p gh -> wmono psegs m m' ->
  MemRel.agree_out F m m' -> MemRel.disj_franges F (S + 212) 5669 ->
  MemRel.disj_franges F (p_pending_buf p) (arr_len (ds_pending_buf X1)) ->
  let Ye := nm (avo (gzo Y gh) cap) a2 b2 in
  dsl_scalars DPImg.psegs SL SD SB m' S p (sdf Ye wr) ->
  dsl_windowA DPImg.psegs m' p Ye -> dsl_prevA DPImg.psegs m' p Ye -> dsl_headA DPImg.psegs m' p Ye ->
  zsl_scalars DPImg.psegs m' pv (zp_of inp outp resv) S st' -> zstrm_of_cs st' = zstrm_of_cs (ds_strm Y) ->
  fw_wf (ds_w_size X1) (ds_hash_size X1) Ye -> ds_high_water Y <= 2 * ds_w_size X1 ->
  C32 a2 (ds_ins_h Y) -> C32 b2 (ds_match_start Y) -> C32 wr w -> -2 <= w <= 2 -> kz Y = kz X1 ->
  zmsgP (cs_msg (ds_strm Y)) = Some ma -> 0 <= cs_total_out (ds_strm Y) < 2^64 ->
  0 <= cs_adler (ds_strm Y) < 2^64 -> -2^31 <= cs_data_type (ds_strm Y) < 2^31 ->
  ZdRepP.srep_at m' L HA pv (zstrm_of_cs (ds_strm Y)) (set_gzhead (sdf Y w) (ds_gzhead X1)) S p gh.
Proof.
  intros m m' L HA pv z1 X1 S p gh F Y a2 b2 cap w wr st' inp outp resv ma SA WM AG DA DP Ye DSC DWA DPA DHA ZL EZ
         HWe HHe Ca Cb Cw WRg KZ EMS TOR ADR DTR.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & BL & WR & AP & DI).
  (* the facts of Ye the goals need, in Y's terms *)
  assert (Vsl : ds_strstart Y + ds_lookahead Y <= 2 * ds_w_size X1) by exact (wf_sl _ _ _ HWe).
  assert (Vins : 0 <= ds_insert Y <= ds_strstart Y) by exact (wf_ins _ _ _ HWe).
  assert (Vlook : 0 <= ds_lookahead Y) by exact (wf_look _ _ _ HWe).
  assert (Vwsr : 512 <= ds_w_size X1 <= 32768) by exact (wf_wsr _ _ _ HWe).
  assert (Vwsz : ds_window_size Y = 2 * ds_w_size X1) by exact (wf_wsz _ _ _ HWe).
  assert (Vhw : 0 <= ds_high_water Y < 2 ^ 64) by exact (wf_hw _ _ _ HWe).
  assert (Vwl : arr_len (ds_window Y) = 2 * ds_w_size X1) by exact (wf_wl _ _ _ HWe).
  assert (Vpl : arr_len (ds_prev Y) = ds_w_size X1) by exact (wf_pl _ _ _ HWe).
  assert (Vhl : arr_len (ds_head Y) = ds_hash_size X1) by exact (wf_hl _ _ _ HWe).
  assert (TI : 0 <= cs_total_in (ds_strm Y) < 2 ^ 64) by exact (wf_ti _ _ _ HWe).
  (* the fields kz keeps, Y against X1 *)
  assert (KPB : ds_pending_buf Y = ds_pending_buf X1) by exact (f_equal ds_pending_buf KZ).
  assert (KL : ds_level Y = ds_level X1) by exact (f_equal ds_level KZ).
  assert (KBV : ds_bi_valid Y = ds_bi_valid X1) by exact (f_equal ds_bi_valid KZ).
  assert (KBB : ds_bi_buf Y = ds_bi_buf X1) by exact (f_equal ds_bi_buf KZ).
  assert (KPO : ds_pending_out Y = ds_pending_out X1) by exact (f_equal ds_pending_out KZ).
  assert (KPN : ds_pending Y = ds_pending X1) by exact (f_equal ds_pending KZ).
  assert (KPS : ds_pending_buf_size Y = ds_pending_buf_size X1) by exact (f_equal ds_pending_buf_size KZ).
  assert (KST : ds_status Y = ds_status X1) by exact (f_equal ds_status KZ).
  assert (KWB : ds_w_bits Y = ds_w_bits X1) by exact (f_equal ds_w_bits KZ).
  assert (KHB : ds_hash_bits Y = ds_hash_bits X1) by exact (f_equal ds_hash_bits KZ).
  (* the run's stream *)
  assert (ZS' : zsrep m' pv S (zstrm_of_cs (ds_strm Y))).
  { assert (E1 : cs_msg st' = cs_msg (ds_strm Y)) by exact (f_equal ZIface.zs_msg EZ).
    assert (E2 : cs_total_in st' = cs_total_in (ds_strm Y)) by exact (f_equal ZIface.zs_total_in EZ).
    assert (E3 : cs_total_out st' = cs_total_out (ds_strm Y)) by exact (f_equal ZIface.zs_total_out EZ).
    assert (E4 : cs_adler st' = cs_adler (ds_strm Y)) by exact (f_equal ZIface.zs_adler EZ).
    assert (E5 : cs_data_type st' = cs_data_type (ds_strm Y)) by exact (f_equal ZIface.zs_data_type EZ).
    rewrite <- EZ.
    apply (ZdDeflPostP.zsrep_after m m' pv S z1 inp outp resv st' ma ZS WM ZL);
      [rewrite E1; exact EMS | rewrite E2; exact TI | rewrite E3; exact TOR | rewrite E4; exact ADR
      | rewrite E5; exact DTR]. }
  assert (H0 : 0 <= S) by (clear - S0; lia).
  assert (H1 : S + 5881 <= 2 ^ 64) by (clear - SH; lia).
  apply (ZdDeflPostP.srep_at_after m m' L HA pv z1 X1 S p gh _ (set_gzhead (sdf Y w) gh) SA WM ZS' eq_refl).
  - (* scalars *)
    exact (dsl_cong m' S p (sdf Ye wr) (set_gzhead (sdf Y w) gh) DSC eq_refl Ca Cb Cw).
  - (* tree arrays *)
    assert (AR' : DS6p.ds6p_arrays m' S (kz X1)) by exact (arrays_agree F m m' S X1 AR AG DA H0 H1).
    rewrite <- KZ in AR'. exact AR'.
  - assert (TL' : tree_lens (kz X1)) by exact TL. rewrite <- KZ in TL'. exact TL'.
  - exact DWA.
  - exact DPA.
  - exact DHA.
  - assert (PB' : DS6p.ds6p_pendA m' p (kz X1)) by exact (pend_agree F m m' p X1 S BA AG DP DI).
    rewrite <- KZ in PB'. exact PB'.
  - exact (f_equal ds_self_blk KZ).
  - exact (f_equal ds_window_blk KZ).
  - exact (f_equal ds_prev_blk KZ).
  - exact (f_equal ds_head_blk KZ).
  - exact (f_equal ds_pending_buf_blk KZ).
  - (* the array lengths *)
    destruct DZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LW1 & _). change (arr_len (ds_window Y) = arr_len (ds_window X1)).
    rewrite Vwl, LW1. reflexivity.
  - destruct DZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LP1 & _). change (arr_len (ds_prev Y) = arr_len (ds_prev X1)).
    rewrite Vpl, LP1. reflexivity.
  - destruct DZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LH1 & _). change (arr_len (ds_head Y) = arr_len (ds_head X1)).
    rewrite Vhl, LH1. reflexivity.
  - change (arr_len (ds_pending_buf Y) = arr_len (ds_pending_buf X1)). rewrite KPB. reflexivity.
  - (* dsk_ranges *)
    unfold ZdRepP.dsk_ranges in RG |- *. destruct RG as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
    + change (-2^31 <= ds_status Y < 2^31). rewrite KST. exact R1.
    + change (0 <= ds_pending Y < 2^64). rewrite KPN. exact R2.
    + change (-2^31 <= ds_bi_valid Y < 2^31). rewrite KBV. exact R3.
    + change (-2^31 <= w < 2^31). clear - WRg. lia.
    + change (0 <= ds_strstart Y + ds_lookahead Y < 2^31). clear - Vsl Vins Vlook Vwsr. lia.
    + change (0 <= ds_w_bits Y < 2^31). rewrite KWB. exact R6.
    + change (0 <= ds_hash_bits Y < 2^31). rewrite KHB. exact R7.
    + change (-2^31 <= ds_level Y < 2^31). rewrite KL. exact R8.
  - (* dsizesP *)
    pose proof DZ as DZ'. destruct DZ' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LB1 & _).
    apply (ZdDeflPostP.dsizes_after X1 (set_gzhead (sdf Y w) gh) DZ (f_equal ds_w_bits KZ) (f_equal ds_w_mask KZ) (f_equal ds_hash_bits KZ)
             (f_equal ds_hash_mask KZ) (f_equal ds_hash_shift KZ) (f_equal ds_window_size KZ)
             (f_equal ds_pending_buf_size KZ) (f_equal ds_w_size KZ) (f_equal ds_hash_size KZ)
             (f_equal ds_lit_bufsize KZ) Vwl Vpl Vhl).
    change (arr_len (ds_pending_buf Y) = ds_lit_bufsize X1 * 4). rewrite KPB. clear - LB1. lia.
  - (* dsk_bytes *)
    unfold ZdRepP.dsk_bytes in BY |- *. destruct BY as (_ & BP). split.
    + intros i Hi. apply (wf_wb _ _ _ HWe). change (0 <= i < arr_len (ds_window Y)) in Hi. rewrite Vwl in Hi. exact Hi.
    + intros i Hi. change (0 <= i < arr_len (ds_pending_buf Y)) in Hi. change (0 <= arr_get (ds_pending_buf Y) i < 256).
      rewrite KPB in Hi |- *. exact (BP i Hi).
  - (* dsk_inv *)
    destruct DZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LW1 & LP1 & LH1 & _).
    pose proof DI as DI'. destruct DI' as (_ & I2 & I3 & I4 & I5 & I6 & _).
    apply (ZdDeflPostP.dsk_inv_after X1 (set_gzhead (sdf Y w) gh) S p DI).
    + unfold ZdDeflPostP.dinv_m.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))).
      * change (-2 <= w <= 2). exact WRg.
      * change (0 <= ds_level Y <= 9). rewrite KL. exact I2.
      * change (0 <= ds_bi_valid Y <= 16). rewrite KBV. exact I3.
      * change (0 <= ds_bi_buf Y < 2^16). rewrite KBB. exact I4.
      * change (0 <= ds_pending_out Y). rewrite KPO. exact I5.
      * change (ds_pending_out Y + ds_pending Y <= ds_pending_buf_size Y). rewrite KPO, KPN, KPS. exact I6.
      * change (0 <= ds_strstart Y + ds_lookahead Y). clear - Vins Vlook. lia.
      * change (0 <= 0 < 2^31). lia.
      * change (ds_strstart Y + ds_lookahead Y <= ds_window_size Y). clear - Vsl Vwsz. lia.
      * change (0 <= ds_high_water Y <= ds_window_size Y). clear - Vhw HHe Vwsz. lia.
      * change (0 <= ds_lookahead Y <= ds_strstart Y + ds_lookahead Y). clear - Vins Vlook. lia.
    + change (arr_len (ds_window Y) = arr_len (ds_window X1)). rewrite Vwl, LW1. reflexivity.
    + change (arr_len (ds_prev Y) = arr_len (ds_prev X1)). rewrite Vpl, LP1. reflexivity.
    + change (arr_len (ds_head Y) = arr_len (ds_head X1)). rewrite Vhl, LH1. reflexivity.
    + change (arr_len (ds_pending_buf Y) = arr_len (ds_pending_buf X1)). rewrite KPB. reflexivity.
Qed.
