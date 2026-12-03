(*         (Part D, unit E, E15 W3,           ): the P twin of              on the dsl PLAIN image (D6P): the header
   part instantiated (Defl6x_Hp's chain over        's W1-P D6P/Defl6x_1p.gzx_hdr_blkp, mmap-port's W2-P
   D6P/Defl6x_2np.name_blkp / Defl6x_2cp.comment_blkp and my HCRC-P D6P/Defl6x_2hp.hcrc_blkp), then
   Defl6x_Mp.deflate_runxp, and the whole call (Defl6xApip.deflate_run6pg), with Defl6p_E8M outside the header case.
   The precondition is U's (D6U/Defl6x_T0.hpre); P's flush_pending call in HCRC_STATE also needs the output room below
   2^31, which the header states never grow ([av_fp] .. [av_gzx_comment]) and dsafe6x gives at X3 ([av_X3]).
   EXTRA_STATE's P walk is mmap-port's D6P/Defl6x_3p.extra_blkp ([SE_okp]); its output room by [av_gzx_extra]. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefFlushPend1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5 RefDeflateTrl1 RefDeflateHdr4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TrStored6p Memset6_runp Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p Defl6_2p Defl6_3p Defl6_4p Defl6_5p Defl6_5bp Defl6_6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Defl6p_calls TrAlign6p Defl6w_1p Defl6w_2p Defl6w_3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Defl6p_E8M Defl6x_1p Defl6x_2np Defl6x_2cp Defl6x_2hp Defl6x_Hp Defl6x_Mp
  Defl6xApip Defl6x_3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_1 Defl6x_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6x_T0.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* ===================================================================== *)
(** ** Model facts: the output room never grows in the header states; HCRC_STATE's two forms *)
(* ===================================================================== *)

Lemma strm_bi_flush_x : forall s, ds_strm (bi_flush s) = ds_strm s.
Proof. intros s. unfold bi_flush. destruct (_ =? 16); [|destruct (_ <=? _)]; reflexivity. Qed.

Lemma av_fp : forall X A, 0 <= cs_avail_out (ds_strm X) <= A -> 0 <= cs_avail_out (ds_strm (flush_pending X)) <= A.
Proof.
  intros X A HA. unfold flush_pending, tr_flush_bits. cbv zeta.
  pose proof (strm_bi_flush_x X) as E. revert E. generalize (bi_flush X). intros s E. rewrite <- E in HA. clear E.
  rewrite wrap32_mod. pose proof (Z.mod_pos_bound (ds_pending s) (2 ^ 32) ltac:(lia)) as W.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) (ds_pending s mod 2 ^ 32)) as [L|L];
    (match goal with |- context [if ?a =? 0 then _ else _] => destruct (a =? 0) end; [cbv beta iota; exact HA|]);
    (match goal with |- context [if ?a =? 0 then _ else _] => destruct (a =? 0) end);
    dsred; rewrite ?DeflateSetters.cs_avail_out_cs_emit; lia.
Qed.

Lemma av_hu : forall h s b, cs_avail_out (ds_strm (hcrc_update h s b)) = cs_avail_out (ds_strm s).
Proof.
  intros h s b. unfold hcrc_update, crc_pending.
  match goal with |- context [if ?c then _ else _] => destruct c end; [dsred|]; reflexivity.
Qed.

Lemma av_str_loopm : forall n h l s beg A, 0 <= cs_avail_out (ds_strm s) <= A ->
  0 <= cs_avail_out (ds_strm (match Defl6x_2np.str_loopm n h l s beg with inl (s1, _) => s1 | inr x => x end)) <= A.
Proof.
  induction n as [|n IH]; intros h l s beg A HA; [exact HA|].
  cbn [Defl6x_2np.str_loopm].
  destruct (ds_pending s =? ds_pending_buf_size s).
  - assert (HX : 0 <= cs_avail_out (ds_strm (flush_pending (hcrc_update h s beg))) <= A)
      by (apply av_fp; rewrite av_hu; exact HA).
    destruct (negb (ds_pending (flush_pending (hcrc_update h s beg)) =? 0)); cbv beta iota zeta; [exact HX|].
    match goal with |- context [if (buf_get ?a ?b =? 0) then _ else _] => destruct (buf_get a b =? 0) end;
      cbv beta iota; [| apply IH]; rewrite DeflateSetters.strm_put_byte, DeflateSetters.strm_set_gzindex; exact HX.
  - cbv beta iota zeta.
    match goal with |- context [if (buf_get ?a ?b =? 0) then _ else _] => destruct (buf_get a b =? 0) end;
      cbv beta iota; [| apply IH]; rewrite DeflateSetters.strm_put_byte, DeflateSetters.strm_set_gzindex; exact HA.
Qed.

Lemma av_gzx_name : forall h X A, 0 <= cs_avail_out (ds_strm X) <= A ->
  0 <= cs_avail_out (ds_strm (fst (Defl6x_2np.gzx_name h X))) <= A.
Proof.
  intros h X A HA. unfold Defl6x_2np.gzx_name. destruct (gzh_name h) as [l|].
  - pose proof (av_str_loopm (Datatypes.S (length l)) h l X (ds_pending X) A HA) as H.
    destruct (Defl6x_2np.str_loopm (Datatypes.S (length l)) h l X (ds_pending X)) as [[s1 beg1]|x];
      cbn [fst] in *; [| exact H].
    rewrite DeflateSetters.strm_set_status, DeflateSetters.strm_set_gzindex, av_hu. exact H.
  - cbn [fst]. rewrite DeflateSetters.strm_set_status. exact HA.
Qed.

Lemma av_gzx_comment : forall h X A, 0 <= cs_avail_out (ds_strm X) <= A ->
  0 <= cs_avail_out (ds_strm (fst (Defl6x_2cp.gzx_comment h X))) <= A.
Proof.
  intros h X A HA. unfold Defl6x_2cp.gzx_comment. destruct (gzh_comment h) as [l|].
  - pose proof (av_str_loopm (Datatypes.S (length l)) h l X (ds_pending X) A HA) as H.
    destruct (Defl6x_2np.str_loopm (Datatypes.S (length l)) h l X (ds_pending X)) as [[s1 beg1]|x];
      cbn [fst] in *; [| exact H].
    rewrite DeflateSetters.strm_set_status, av_hu. exact H.
  - cbn [fst]. rewrite DeflateSetters.strm_set_status. exact HA.
Qed.

Lemma av_ex_trip : forall h s beg, cs_avail_out (ds_strm (Defl6x_3p.ex_trip h s beg)) = cs_avail_out (ds_strm s).
Proof.
  intros h s beg. unfold Defl6x_3p.ex_trip, copy_extra. cbv zeta.
  rewrite DeflateSetters.strm_set_gzindex, av_hu, DeflateSetters.strm_set_pending, DeflateSetters.strm_set_pending_buf.
  reflexivity.
Qed.

Lemma av_extra_loopm : forall n h s beg lft A, 0 <= cs_avail_out (ds_strm s) <= A ->
  0 <= cs_avail_out (ds_strm (match Defl6x_3p.extra_loopm n h s beg lft with inl (s1, _, _) => s1 | inr x => x end)) <= A.
Proof.
  induction n as [|n IH]; intros h s beg lft A HA; [exact HA|].
  cbn [Defl6x_3p.extra_loopm].
  destruct (ds_pending_buf_size s <? ds_pending s + lft); [|exact HA].
  assert (HX : 0 <= cs_avail_out (ds_strm (flush_pending (Defl6x_3p.ex_trip h s beg))) <= A)
    by (apply av_fp; rewrite av_ex_trip; exact HA).
  cbv zeta.
  match goal with |- context [if negb ?c then _ else _] => destruct (negb c) end; cbv beta iota;
    [exact HX | apply IH; exact HX].
Qed.

Lemma av_gzx_extra : forall h X A, 0 <= cs_avail_out (ds_strm X) <= A ->
  0 <= cs_avail_out (ds_strm (fst (Defl6x_3p.gzx_extra h X))) <= A.
Proof.
  intros h X A HA. unfold Defl6x_3p.gzx_extra. destruct (gzh_extra h) as [l|].
  - cbv zeta.
    lazymatch goal with |- context [Defl6x_3p.extra_loopm ?n ?a ?b ?c ?d] =>
      pose proof (av_extra_loopm n a b c d A HA) as H; destruct (Defl6x_3p.extra_loopm n a b c d) as [[[s1 beg1] lft1]|x]
    end; cbn [fst] in *; [| exact H].
    rewrite DeflateSetters.strm_set_status, DeflateSetters.strm_set_gzindex, av_hu, DeflateSetters.strm_set_pending.
    unfold copy_extra. rewrite DeflateSetters.strm_set_pending_buf. exact H.
  - cbn [fst]. rewrite DeflateSetters.strm_set_status. exact HA.
Qed.

(* EXTRA_STATE hands on to NAME_STATE when it does not return (D6U/Defl6x_T.gzx_extra_st on P's copy) *)
Lemma gzx_extra_stp : forall h X, snd (Defl6x_3p.gzx_extra h X) = false ->
  ds_status (fst (Defl6x_3p.gzx_extra h X)) = NAME_STATE.
Proof.
  intros h X Hb. unfold Defl6x_3p.gzx_extra in *.
  destruct (gzh_extra h) as [l|]; [|apply status_set_status_x].
  cbv zeta in *.
  lazymatch goal with |- context [Defl6x_3p.extra_loopm ?n ?a ?b ?c ?d] =>
    destruct (Defl6x_3p.extra_loopm n a b c d) as [[[s1 beg1] lft1]|x] end;
    cbn [fst snd] in Hb |- *; [apply status_set_status_x | discriminate Hb].
Qed.

Lemma av_gzx_st : forall h X, cs_avail_out (ds_strm (Defl6x_1.gzx_st h X)) = cs_avail_out (ds_strm X).
Proof.
  intros h X. unfold Defl6x_1.gzx_st, Defl6x_1.gzx3_st, Defl6x_1.gzx2_st, Defl6x_1.gzx1_st. cbv zeta.
  rewrite DeflateSetters.strm_set_gzindex, DeflateSetters.strm_set_status.
  destruct (negb (gzh_hcrc h =? 0)); [unfold crc_pending; rewrite DeflateSetters.strm_set_strm; dsred|];
    destruct (gzh_extra h); rewrite ?DeflateSetters.strm_put_byte, DeflateSetters.strm_set_strm; dsred; reflexivity.
Qed.

(* W1-P's copy of GZIP_STATE's record bytes is W1's (proved here once, so no DI is compared across the two names) *)
Lemma gzx_st_1p : forall h X, Defl6x_1p.gzx_st h X = Defl6x_1.gzx_st h X.
Proof.
  intros h X.
  (* both sides unfolded to the same text first: a plain reflexivity compares the two names by evaluation and hangs *)
  unfold Defl6x_1p.gzx_st, Defl6x_1.gzx_st, Defl6x_1p.gzx3_st, Defl6x_1.gzx3_st, Defl6x_1p.gzx2_st, Defl6x_1.gzx2_st,
    Defl6x_1p.gzx1_st, Defl6x_1.gzx1_st, Defl6x_1p.gzx_flags, Defl6x_1.gzx_flags, Defl6w_4p.gz_xfl, Defl6w_4.gz_xfl.
  reflexivity.
Qed.

(* NAME / COMMENT's P copies hand on to the next state when they do not return *)
Lemma gzx_name_stp : forall h X, snd (Defl6x_2np.gzx_name h X) = false ->
  ds_status (fst (Defl6x_2np.gzx_name h X)) = COMMENT_STATE.
Proof.
  intros h X Hb. unfold Defl6x_2np.gzx_name in *.
  destruct (gzh_name h) as [l|]; [|apply status_set_status_x].
  lazymatch goal with |- context [Defl6x_2np.str_loopm ?n ?a ?b ?c ?d] =>
    destruct (Defl6x_2np.str_loopm n a b c d) as [[s1 beg1]|x] end;
    cbn [fst snd] in Hb |- *; [apply status_set_status_x | discriminate Hb].
Qed.

Lemma gzx_comment_stp : forall h X, snd (Defl6x_2cp.gzx_comment h X) = false ->
  ds_status (fst (Defl6x_2cp.gzx_comment h X)) = HCRC_STATE.
Proof.
  intros h X Hb. unfold Defl6x_2cp.gzx_comment in *.
  destruct (gzh_comment h) as [l|]; [|apply status_set_status_x].
  lazymatch goal with |- context [Defl6x_2np.str_loopm ?n ?a ?b ?c ?d] =>
    destruct (Defl6x_2np.str_loopm n a b c d) as [[s1 beg1]|x] end;
    cbn [fst snd] in Hb |- *; [apply status_set_status_x | discriminate Hb].
Qed.

(* HCRC_STATE:        's (state, returned) form is the one my P walk runs (Defl6x_2hp.hcf) *)
Lemma gzx_hcrc_hcf : forall h X, Defl6x_2.gzx_hcrc h X = Defl6x_2hp.hcf h X.
Proof.
  intros h X. unfold Defl6x_2.gzx_hcrc, Defl6x_2hp.hcf, Defl6x_2hp.hc_f, Defl6x_2hp.hc_y,
    Defl6x_2hp.hc_x1, Defl6x_2.hc_fin, Defl6x_2.hc_bytes, Defl6x_2hp.hc_cr. unfold Defl6x_2hp.hc_room.
  destruct (gzh_hcrc h =? 0); cbn [negb andb].
  - lazy beta iota zeta. reflexivity.
  - destruct (ds_pending_buf_size X <? ds_pending X + 2); cbn [andb].
    + destruct (ds_pending (flush_pending X) =? 0); lazy beta iota zeta delta [negb]; reflexivity.
    + lazy beta iota zeta. reflexivity.
Qed.

(* the P record's cells in a memory that agrees outside ranges apart from them (D6U/Defl6x_T.gzx_cells_agree's text) *)
Local Ltac rcin := cbn; repeat (first [left; reflexivity | right]).

(* r2: the read cells' offsets and widths lie in [0, 72) *)
Lemma rcells_bndp : forall o w, In (o, w) Defl6x_1p.gzx_rcells -> 0 <= o /\ o + w <= 72.
Proof.
  intros o w H. unfold Defl6x_1p.gzx_rcells in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [injection H as H1 H2; subst; lia|]). destruct H.
Qed.

Lemma gzx_cells_agreep : forall F m m' G E N C h,
  agree_out F m m' -> (forall o w, In (o, w) Defl6x_1p.gzx_rcells -> disj_franges F (G + o) w) -> (E <> 0 -> disj_franges F E (Z.land (gzh_extra_len h) 65535)) ->
  (forall l, gzh_name h = Some l -> disj_franges F N (Z.of_nat (Defl6x_1p.nul_len l) + 1)) ->
  (forall l, gzh_comment h = Some l -> disj_franges F C (Z.of_nat (Defl6x_1p.nul_len l) + 1)) ->
  Defl6x_1p.gzx_cells m G E N C h -> Defl6x_1p.gzx_cells m' G E N C h.
Proof.
  intros F m m' G E N C h Hag DG DE DN DC
    (G0 & G1 & G8 & Ct & Rt & Cti & Rti & Cos & Ce & Re & Cel & Rel & Cn & Rn & Cc & Rc & Chc & Rhc & Bx & Sn & Sc).
  assert (CA : forall a o (w : nat) v, In (o, Z.of_nat w) Defl6x_1p.gzx_rcells -> a = G + o ->
                 cell DPImg.psegs m a w v -> cell DPImg.psegs m' a w v).
  { intros a o w v Hin -> Hc. pose proof (rcells_bndp o (Z.of_nat w) Hin) as Hb.
    apply (cell_agree_out DPImg.psegs F m m' (G + o) w v Hag); [| lia | lia | exact Hc].
    eapply Defl6x_1p.disj_sub; [exact (DG o (Z.of_nat w) Hin) | lia | lia]. }
  unfold Defl6x_1p.gzx_cells.
  refine (conj G0 (conj G1 (conj G8 (conj (CA G 0 4%nat _ ltac:(rcin) ltac:(lia) Ct) (conj Rt
          (conj (CA (G + 8) 8 8%nat _ ltac:(rcin) ltac:(lia) Cti) (conj Rti
          (conj (CA (G + 20) 20 4%nat _ ltac:(rcin) ltac:(lia) Cos)
          (conj (CA (G + 24) 24 8%nat _ ltac:(rcin) ltac:(lia) Ce) (conj Re
          (conj (CA (G + 32) 32 4%nat _ ltac:(rcin) ltac:(lia) Cel) (conj Rel
          (conj (CA (G + 40) 40 8%nat _ ltac:(rcin) ltac:(lia) Cn) (conj Rn
          (conj (CA (G + 56) 56 8%nat _ ltac:(rcin) ltac:(lia) Cc) (conj Rc
          (conj (CA (G + 68) 68 4%nat _ ltac:(rcin) ltac:(lia) Chc) (conj Rhc
          (conj _ (conj _ _)))))))))) )))))))))).
  - unfold Defl6x_1p.gzx_buf in *. destruct (gzh_extra h) as [l|]; [|exact Bx].
    destruct Bx as (E0 & E1 & Ec & Eb). refine (conj E0 (conj E1 (conj _ Eb))).
    apply (cells_agree_out DPImg.psegs F m m' E 1 1 (Z.land (gzh_extra_len h) 65535) (buf_get l) Hag);
      [| lia | lia | lia | exact Ec].
    replace (1 * Z.land (gzh_extra_len h) 65535) with (Z.land (gzh_extra_len h) 65535) by lia. apply DE. lia.
  - unfold Defl6x_1p.gzx_str in *. destruct (gzh_name h) as [l|] eqn:El; [|exact Sn].
    destruct Sn as (N0 & N1 & Nc & Nb). refine (conj N0 (conj N1 (conj _ Nb))).
    apply (cells_agree_out DPImg.psegs F m m' N 1 1 (Z.of_nat (Defl6x_1p.nul_len l) + 1) (buf_get l) Hag);
      [| lia | lia | lia | exact Nc].
    replace (1 * (Z.of_nat (Defl6x_1p.nul_len l) + 1)) with (Z.of_nat (Defl6x_1p.nul_len l) + 1) by lia.
    exact (DN l eq_refl).
  - unfold Defl6x_1p.gzx_str in *. destruct (gzh_comment h) as [l|] eqn:El; [|exact Sc].
    destruct Sc as (C0 & C1 & Cc' & Cb). refine (conj C0 (conj C1 (conj _ Cb))).
    apply (cells_agree_out DPImg.psegs F m m' C 1 1 (Z.of_nat (Defl6x_1p.nul_len l) + 1) (buf_get l) Hag);
      [| lia | lia | lia | exact Cc'].
    replace (1 * (Z.of_nat (Defl6x_1p.nul_len l) + 1)) with (Z.of_nat (Defl6x_1p.nul_len l) + 1) by lia.
    exact (DC l eq_refl).
Qed.

(* the output room at X3: dsafe6x gives it below 2^31 *)
Lemma av_X3 : forall CS gzh ds f, dsafe6x CS gzh ds f -> 0 <= cs_avail_out (ds_strm (X3 ds f)) < 2 ^ 31.
Proof.
  intros CS gzh ds f (HL & Hf2 & _). pose proof HL as (_ & _ & Hao & _).
  unfold X3. destruct (Z.eqb_spec (ds_pending ds) 0) as [E0|N0]; cbv beta iota.
  - change (ds_strm (X1 ds f)) with (ds_strm ds). lia.
  - destruct (Hf2 N0) as (_ & Hav2 & _). exact Hav2.
Qed.

(* ===================================================================== *)
(** ** The header part of deflate() over the P walks *)
(* ===================================================================== *)

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6p DEFL_FR6p := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS S p flush sp).
Local Abbreviation REACH := (Defl6p_E8M.REACH ROM mem S p zp ds sp).
Local Abbreviation KEEP := Defl6p_E8M.KEEP.
Local Abbreviation STEPP := (Defl6x_Hp.STEPP ROM mem S p zp ds flush sp).

Hypothesis MEMCPY : memcpy_run6p.
Hypothesis TFBITS : tr_flush_bits_run6p.
Variables (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop).
Hypothesis AST : lz_arm6p ROM AddrP.f_deflate_stored deflate_stored STS.
Hypothesis AFA : lz_arm6p ROM AddrP.f_deflate_fast deflate_fast FAS.
Hypothesis ASL : lz_arm6p ROM AddrP.f_deflate_slow deflate_slow SLS.
Hypothesis AHU : lz_arm6p ROM AddrP.f_deflate_huff deflate_huff HUS.
Hypothesis ARL : lz_arm6p ROM AddrP.f_deflate_rle deflate_rle RLS.
Local Abbreviation SSAFE := (strat_safe STS FAS SLS HUS RLS).
Hypothesis MEMSET : memset_run6p.
Hypothesis TSB : tr_stored_block_run6p.
Hypothesis TALIGN : tr_align_run6p.

(* the record: its cells at the call, apart from what deflate() writes, and the pending buffer off address 0
   (Defl6xApip's premise when gzhead <> 0) *)
Variables (gzh : gz_header) (E N C : Z).
Local Abbreviation G := (ds_gzhead ds).
Hypothesis GC : Defl6x_1p.gzx_cells mem G E N C gzh.
Hypothesis GA6 : Defl6xApip.gzx_apart6p S p zp ds sp G E N C gzh.
Hypothesis UPB : 0 < PB.
(* deflate()'s precondition at a header status *)
Hypothesis HS : dsafe6x SSAFE gzh ds flush.
Hypothesis HPRE : hpre gzh ds flush.

Lemma HPL31p : PBL < 2 ^ 31.
Proof. pose proof (wf_lbs _ HWF) as W. lia. Qed.

Lemma regions_subp : forall x, in_franges (Defl6x_1p.gzx_regions S p zp ds sp) x ->
  in_franges (Defl6xApip.gzx_regions6p S p zp ds sp) x.
Proof.
  intros x Hx. unfold Defl6x_1p.gzx_regions, Defl6xApip.gzx_regions6p in *. cbn [in_franges] in Hx |- *.
  unfold DEFL_K6p, DEFL_FR6p in *. lia.
Qed.

Lemma GAap : Defl6x_1p.gzx_apart S p zp ds sp G E N C gzh.
Proof.
  destruct GA6 as (A1 & A2 & A3 & A4). unfold Defl6x_1p.gzx_apart.
  split; [intros o w Hin; exact (disj_franges_weaken _ _ _ _ (A1 o w Hin) regions_subp)|].
  split; [intros H; exact (disj_franges_weaken _ _ _ _ (A2 H) regions_subp)|].
  split; [intros l H; exact (disj_franges_weaken _ _ _ _ (A3 l H) regions_subp)|].
  intros l H; exact (disj_franges_weaken _ _ _ _ (A4 l H) regions_subp).
Qed.

(* the memory after the prologue differs from the call's only in deflate()'s 64-byte frame (zlib 1.4; 1.3.1: 80) *)
Lemma cells_framep : forall M, agree_out [(sp - 64, 64)] mem M -> Defl6x_1p.gzx_cells M G E N C gzh.
Proof.
  intros M Hag. destruct GA6 as (A1 & A2 & A3 & A4).
  assert (Hs : forall x, in_franges [(sp - 64, 64)] x -> in_franges (Defl6xApip.gzx_regions6p S p zp ds sp) x).
  { intros x Hx. unfold Defl6xApip.gzx_regions6p. cbn [in_franges] in Hx |- *. unfold DEFL_K6p. lia. }
  apply (gzx_cells_agreep [(sp - 64, 64)] mem M G E N C gzh Hag (fun o w Hin => disj_franges_weaken _ _ _ _ (A1 o w Hin) Hs)
           (fun H => disj_franges_weaken _ _ _ _ (A2 H) Hs) (fun l H => disj_franges_weaken _ _ _ _ (A3 l H) Hs)
           (fun l H => disj_franges_weaken _ _ _ _ (A4 l H) Hs) GC).
Qed.

(* ===== each P walk's precondition, over DI's reference memory: U's, plus the output room below 2^31 ===== *)
Definition RECFp (m1 : word -> option byte) (X : deflate_state) : Prop :=
  ds_gzhead X = G /\ Defl6x_1p.gzx_cells m1 G E N C gzh.
Definition PGp (m1 : word -> option byte) (X : deflate_state) : Prop :=
  RECFp m1 X /\ (0 <= ds_level X <= 9) /\ (0 <= ds_strategy X <= 4) /\ ds_pending X = 0 /\ 12 <= PBL.
Definition PEp (m1 : word -> option byte) (X : deflate_state) : Prop :=
  RECFp m1 X /\ Defl6x_2.SI ds X (ds_pending X) /\ hext_okx gzh (ds_gzindex X) /\ cs_avail_out (ds_strm X) < 2 ^ 31.
Definition PNp (m1 : word -> option byte) (X : deflate_state) : Prop :=
  RECFp m1 X /\ Defl6x_2.SI ds X (ds_pending X) /\ hstr_okx (gzh_name gzh) (ds_gzindex X)
  /\ cs_avail_out (ds_strm X) < 2 ^ 31.
Definition PCp (m1 : word -> option byte) (X : deflate_state) : Prop :=
  RECFp m1 X /\ Defl6x_2.SI ds X (ds_pending X) /\ hstr_okx (gzh_comment gzh) (ds_gzindex X)
  /\ cs_avail_out (ds_strm X) < 2 ^ 31.
Definition PHp (m1 : word -> option byte) (X : deflate_state) : Prop :=
  RECFp m1 X /\ Defl6x_2.SI ds X (ds_pending X) /\ cs_avail_out (ds_strm X) < 2 ^ 31.

(* ===== EXTRA_STATE's P walk: mmap-port's D6P/Defl6x_3p.extra_blkp in Defl6x_Hp's shape ===== *)
Lemma SE_okp : STEPP ((waddr! (AddrP.f_deflate + 0x6fc)) : word) ((waddr! (AddrP.f_deflate + 0x968)) : word)
  (Defl6x_3p.gzx_extra gzh) PEp PNp EXTRA_STATE false.
Proof.
  intros regs m1 m X HDI HRG P10 Hst ((EG & GC1) & HSI & Hgz & Hav).
  pose proof HSI as ((_ & _ & _ & Av0 & _) & _).
  destruct (Defl6x_3p.extra_blkp ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS regs m1 m X G E N C gzh
              HDI HRG P10 EG GC1 GAap HSI HPL31p UPB
              ltac:(intros Hn; unfold hext_okx in Hgz; destruct (gzh_extra gzh); [exact Hgz | exfalso; exact (Hn eq_refl)]))
    as (R & M & Hms & HDI' & HRG' & Hpo & Hfr).
  exists R, M. split; [exact Hms|]. split; [exact HDI'|]. split; [exact HRG'|]. split.
  - intros Hb. destruct (Hpo Hb) as (HSI' & EG' & Egi & B10). split; [exact B10|]. split; [intros Hf; discriminate Hf|].
    refine (conj (conj EG' GC1) (conj HSI' (conj _ _))).
    + rewrite Egi. unfold hext_okx, hstr_okx in *.
      destruct (gzh_extra gzh); [destruct (gzh_name gzh); lia | rewrite Hgz; destruct (gzh_name gzh); lia].
    + pose proof (av_gzx_extra gzh X (2 ^ 31 - 1) ltac:(lia)) as Hav'. lia.
  - intros r Hr. apply Hfr. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.

(* ===== W1-P, W2-P and HCRC-P's steps in Defl6x_Hp's shape ===== *)
Lemma SG_okp : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Tp.FXG.Walk.HREGS regs -> getr regs 13 = zw 57 -> getr regs 10 = zw strm -> PGp m1 X ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x334)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0x6fc)) : word) M s6p_rom)
    /\ DI m1 M (Defl6x_1.gzx_st gzh X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Tp.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r (1%bv :: 19%bv :: c_clob) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P13 P10 ((EG & GC1) & Hlv & Hst & Hp0 & H12).
  destruct (Defl6x_1p.gzx_hdr_blkp ROM mem S p zp ds flush ra sp HF regs m1 m X G E N C gzh HDI HRG P13 EG GC1 GAap
              Hlv Hst Hp0 H12 UPB) as (R & M & Hms & HDI' & HRG' & A10 & Hfr).
  rewrite gzx_st_1p in HDI'.
  exists R, M. split; [exact Hms|]. split; [exact HDI'|]. split; [exact HRG'|]. split; [exact A10|].
  intros r Hr. apply Hfr. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.

Lemma SN_okp : STEPP ((waddr! (AddrP.f_deflate + 0x968)) : word) ((waddr! (AddrP.f_deflate + 0xad4)) : word)
  (Defl6x_2np.gzx_name gzh) PNp PCp NAME_STATE false.
Proof.
  intros regs m1 m X HDI HRG P10 Hst ((EG & GC1) & HSI & Hgz & Hav).
  pose proof HSI as ((_ & _ & _ & Av0 & _) & _).
  destruct (Defl6x_2np.name_blkp ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS regs m1 m X G E N C gzh
              HDI HRG P10 EG GC1 GAap HSI HPL31p UPB
              ltac:(intros l El; unfold hstr_okx in Hgz; rewrite El in Hgz; exact Hgz))
    as (R & M & Hms & HDI' & HRG' & Hpo & Hfr).
  exists R, M. split; [exact Hms|]. split; [exact HDI'|]. split; [exact HRG'|]. split.
  - intros Hb. destruct (Hpo Hb) as (HSI' & EG' & Egi & B10). split; [exact B10|]. split; [intros Hf; discriminate Hf|].
    refine (conj (conj EG' GC1) (conj HSI' (conj _ _))).
    + rewrite Egi. unfold hstr_okx in *.
      destruct (gzh_name gzh); [destruct (gzh_comment gzh); lia | rewrite Hgz; destruct (gzh_comment gzh); lia].
    + pose proof (av_gzx_name gzh X (2 ^ 31 - 1) ltac:(lia)) as Hav'. lia.
  - intros r Hr. apply Hfr. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.

Lemma SC_okp : STEPP ((waddr! (AddrP.f_deflate + 0xad4)) : word) ((waddr! (AddrP.f_deflate + 0xc28)) : word)
  (Defl6x_2cp.gzx_comment gzh) PCp PHp COMMENT_STATE false.
Proof.
  intros regs m1 m X HDI HRG P10 Hst ((EG & GC1) & HSI & Hgz & Hav).
  pose proof HSI as ((_ & _ & _ & Av0 & _) & _).
  destruct (Defl6x_2cp.comment_blkp ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS regs m1 m X G E N C gzh
              HDI HRG P10 EG GC1 GAap HSI HPL31p UPB
              ltac:(intros l El; unfold hstr_okx in Hgz; rewrite El in Hgz; exact Hgz))
    as (R & M & Hms & HDI' & HRG' & Hpo & Hfr).
  exists R, M. split; [exact Hms|]. split; [exact HDI'|]. split; [exact HRG'|]. split.
  - intros Hb. destruct (Hpo Hb) as (HSI' & EG' & B10). split; [exact B10|]. split; [intros Hf; discriminate Hf|].
    refine (conj (conj EG' GC1) (conj HSI' _)).
    pose proof (av_gzx_comment gzh X (2 ^ 31 - 1) ltac:(lia)) as Hav'. lia.
  - intros r Hr. apply Hfr. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.

(* HCRC_STATE's model premises of Defl6x_2hp.hcrc_blkp, from HI, the pending bounds and the output room *)
Lemma fp6_HI : forall X, Defl6x_2.HI X -> 0 <= ds_pending X <= PBL -> cs_avail_out (ds_strm X) < 2 ^ 31 ->
  Defl6_M_free.fp_pre6 PBL X.
Proof.
  intros X (B1 & B2 & Po & Av & Tt) Hp Hav. pose proof HPL31p as HPL.
  unfold Defl6_M_free.fp_pre6. cbv zeta. rewrite (Defl6x_2.tfb_id X B1). unfold BINV. repeat split; lia.
Qed.

Lemma hcY : forall X, Defl6x_2.HI X -> 0 <= ds_pending X <= PBL -> ds_pending_buf_size X = PBL ->
  cs_avail_out (ds_strm X) < 2 ^ 31 ->
  (Defl6x_2hp.hc_room gzh X = true -> ds_pending (flush_pending X) = 0) ->
  (gzh_hcrc gzh <> 0 -> ds_pending (Defl6x_2hp.hc_x1 gzh X) + 2 <= PBL) ->
  Defl6x_2.HI (Defl6x_2hp.hc_y gzh X) /\ 0 <= ds_pending (Defl6x_2hp.hc_y gzh X) <= PBL
  /\ cs_avail_out (ds_strm (Defl6x_2hp.hc_y gzh X)) < 2 ^ 31.
Proof.
  intros X HI Hp Hs Hav Hnr Hroom. pose proof HPL31p as HPL. pose proof HI as (_ & _ & _ & Av & _).
  unfold Defl6x_2hp.hc_y. destruct (Z.eqb_spec (gzh_hcrc gzh) 0) as [H0|H0]; [split; [exact HI | lia]|].
  specialize (Hroom H0).
  assert (HZ : Defl6x_2.HI (Defl6x_2hp.hc_x1 gzh X) /\ 0 <= ds_pending (Defl6x_2hp.hc_x1 gzh X)
               /\ 0 <= cs_avail_out (ds_strm (Defl6x_2hp.hc_x1 gzh X)) <= 2 ^ 31 - 1).
  { unfold Defl6x_2hp.hc_x1 in *. destruct (Defl6x_2hp.hc_room gzh X) eqn:Er.
    - pose proof (Hnr eq_refl) as Hq.
      split; [apply Defl6x_2.HI_flush; [exact HI | lia | exact Hq]|]. split; [lia|].
      apply av_fp. lia.
    - split; [exact HI|]. split; lia. }
  destruct HZ as (HIZ & HpZ & HaZ). unfold Defl6x_2hp.hc_cr. cbv zeta.
  split; [apply Defl6x_2.HI_adler, Defl6x_2.HI_put_byte, Defl6x_2.HI_put_byte; exact HIZ|].
  rewrite DeflateSetters.pending_set_strm, !DeflateSetters.pending_put_byte, DeflateSetters.strm_set_strm.
  split; [lia|]. dsred. rewrite !DeflateSetters.strm_put_byte. lia.
Qed.

Lemma SH_okp : STEPP ((waddr! (AddrP.f_deflate + 0xc28)) : word) ((waddr! (AddrP.f_deflate + 0xcc4)) : word)
  (Defl6x_2.gzx_hcrc gzh) PHp (fun _ _ => True) HCRC_STATE true.
Proof.
  intros regs m1 m X HDI HRG P10 Hst ((EG & GC1) & HSI & Hav).
  rewrite gzx_hcrc_hcf.
  pose proof HSI as (HI & Hb & Hp & Hs & Ha & _ & _). pose proof HI as (B1 & B2 & Po & Av & Tt).
  pose proof HPL31p as HPL. pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof GC1 as (G0 & G1 & G8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Chc & Rhc & _).
  pose proof GAap as (AG & _).
  apply (Defl6x_1p.gzx_cell_m ROM mem S p zp ds sp m1 m X) in Chc;
    [| exact HDI | exact (AG 68 4 ltac:(cbn; repeat (first [left; reflexivity | right]))) | lia | cbn; lia].
  pose proof (Defl6x_2.fp_counts X HI ltac:(lia)) as ((F0 & F1) & Fa).
  assert (Hroom : gzh_hcrc gzh <> 0 -> (Defl6x_2hp.hc_room gzh X = true -> ds_pending (flush_pending X) = 0) ->
                  0 <= ds_pending (Defl6x_2hp.hc_x1 gzh X) /\ ds_pending (Defl6x_2hp.hc_x1 gzh X) + 2 <= PBL
                  /\ 0 <= cs_adler (ds_strm (Defl6x_2hp.hc_x1 gzh X)) < 2 ^ 64).
  { intros H0 Hnr. unfold Defl6x_2hp.hc_x1. destruct (Defl6x_2hp.hc_room gzh X) eqn:Er.
    - rewrite (Hnr eq_refl), Fa. split; [lia|]. split; [lia | exact Ha].
    - unfold Defl6x_2hp.hc_room in Er. rewrite (proj2 (Z.eqb_neq _ _) H0) in Er. cbn [negb andb] in Er.
      apply Z.ltb_ge in Er. split; [lia|]. split; [lia | exact Ha]. }
  assert (Hfp1 : Defl6x_2hp.hc_room gzh X = true ->
                 Defl6_M_free.fp_pre6 PBL X /\ 0 <= ds_pending (flush_pending X) < 2 ^ 63)
    by (intros _; split; [apply fp6_HI; [exact HI | lia | exact Hav] | lia]).
  assert (Hfp2 : (Defl6x_2hp.hc_room gzh X = true -> ds_pending (flush_pending X) = 0) ->
                 Defl6_M_free.fp_pre6 PBL (set_status (Defl6x_2hp.hc_y gzh X) BUSY_STATE)
                 /\ 0 <= ds_pending (Defl6x_2hp.hc_f gzh X) < 2 ^ 63).
  { intros Hnr.
    destruct (hcY X HI ltac:(lia) Hs Hav Hnr (fun H0 => proj1 (proj2 (Hroom H0 Hnr)))) as (HIY & HpY & HaY).
    split.
    - apply fp6_HI; [apply Defl6x_2.HI_status; exact HIY | rewrite DeflateSetters.pending_set_status; lia
                    | rewrite DeflateSetters.strm_set_status; lia].
    - unfold Defl6x_2hp.hc_f.
      pose proof (Defl6x_2.fp_counts _ (Defl6x_2.HI_status _ BUSY_STATE HIY)
                    ltac:(rewrite DeflateSetters.pending_set_status; lia)) as ((Q0 & Q1) & _).
      rewrite DeflateSetters.pending_set_status in Q1. lia. }
  destruct (Defl6x_2hp.hcrc_blkp ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS regs m1 m X G gzh
              HDI HRG P10 EG G0 ltac:(lia) Chc Rhc ltac:(lia) ltac:(lia) Hfp1 Hroom Hfp2)
    as (R & M & Hms & HDI' & HRG' & H1011 & Hfr).
  exists R, M. split; [exact Hms|]. split; [exact HDI'|]. split; [exact HRG'|]. split.
  - intros Hb0. destruct (H1011 Hb0) as [A10 A11]. split; [exact A10|]. split; [intros _; exact A11 | exact I].
  - intros r Hr. apply Hfr. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.

(* ===== the header part from +0x1b0 (Defl6x_Mp's HCH), over the record's facts in the memory after the prologue ===== *)
Definition RECMp (M0 : word -> option byte) : Prop :=
  G3 ds flush -> Defl6x_Hp.HOK gzh PGp PEp PNp PCp PHp M0 (X3 ds flush).

Lemma RECM_prop : forall M, agree_out [(sp - 64, 64)] mem M -> RECMp M.
Proof.
  intros M Hag HG3. destruct (HPRE HG3) as (H12 & HSI & HEx & HNm & HCm).
  pose proof (av_X3 _ _ _ _ HS) as HAV.
  assert (RF : forall Y, ds_gzhead Y = G -> RECFp M Y) by (intros Y EY; exact (conj EY (cells_framep M Hag))).
  pose proof (gzhead_X3 ds flush) as EG3.
  unfold Defl6x_Hp.HOK. split; [|split; [|split; [|split]]].
  - intros E57. pose proof HS as (HL & Hf2 & _). pose proof HL as (_ & _ & _ & _ & _ & _ & _ & Hlv & Hstg & _).
    (* finding 4: pending may be nonzero on entry; past the entry flush (G3) X3 has none *)
    pose proof (pend_X3 _ ds flush HG3 (fun Hq => proj1 (Hf2 Hq))) as Hp3.
    pose proof (X3_keeps ds flush) as (_ & _ & _ & _ & El3 & Es3 & _).
    split.
    + refine (conj (RF _ EG3) _). rewrite El3, Es3. split; [exact Hlv|]. split; [exact Hstg|]. split; [exact Hp3 | exact H12].
    + refine (conj (RF _ ltac:(rewrite gzhead_gzx_st; exact EG3)) _). split; [|split].
      * rewrite Hp3 in HSI. exact (SI_gzx_st ds gzh (X3 ds flush) HSI Hp3 ltac:(lia)).
      * rewrite gzindex_gzx_st. unfold hext_okx. destruct (gzh_extra gzh); [|reflexivity].
        split; [lia|]. apply Z.land_nonneg. right. lia.
      * rewrite av_gzx_st. lia.
  - intros Ex. refine (conj (RF _ EG3) (conj HSI (conj (HEx Ex) _))). lia.
  - intros Ex. refine (conj (RF _ EG3) (conj HSI (conj (HNm Ex) _))). lia.
  - intros Ex. refine (conj (RF _ EG3) (conj HSI (conj (HCm Ex) _))). lia.
  - intros _. refine (conj (RF _ EG3) (conj HSI _)). lia.
Qed.

Lemma HCH_okp : forall regs0 R M0 M X,
  G3 ds flush -> DI M0 M X -> X = X3 ds flush ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Tp.FXG.Walk.HREGS R -> KEEP regs0 R -> getr R 13 = zw (ds_status ds) -> getr R 10 = zw strm -> getr R 11 = zw flush ->
  rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 -> RECMp M0 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0x1a0)) : word) M M0 (Defl6x_Mp.HXR ds flush gzh).
Proof.
  intros regs0 R M0 M X HG3 HDI EX HRG HK P13 P10 P11 HR0 HRC. subst X.
  pose proof HS as (HL & _ & Hbs & _). pose proof HL as (_ & Hst & _ & _ & _ & _ & (_ & Hgz) & _).
  rewrite <- (status_X3 ds flush) in P13, Hst.
  exact (Defl6x_Hp.reach_hdrp ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS STS FAS SLS HUS RLS AST AFA ASL AHU ARL
           MEMSET TSB TALIGN gzh (Defl6x_3p.gzx_extra gzh) (Defl6x_2np.gzx_name gzh) (Defl6x_2cp.gzx_comment gzh)
           (Defl6x_2.gzx_hcrc gzh)
           (Defl6x_3p.gzx_extra_eq gzh) (Defl6x_2np.gzx_name_eq gzh) (Defl6x_2cp.gzx_comment_eq gzh) (Defl6x_2.gzx_hcrc_eq gzh)
           (fun X _ => gzx_extra_stp gzh X) (fun X _ => gzx_name_stp gzh X) (fun X _ => gzx_comment_stp gzh X)
           PGp PEp PNp PCp PHp SG_okp SE_okp SN_okp SC_okp SH_okp
           regs0 R M0 M (X3 ds flush) HDI HRG HK P13 P10 Hst
           (fun _ => ltac:(rewrite gzhead_X3; exact Hgz)) (HRC HG3) Hbs HR0).
Qed.

(* ===== deflate() at a gzip header in progress, entry to return ===== *)
Theorem deflate_run_hdrp : forall regs,
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate) : word) mem s6p_rom) (mkst R ra m' s6p_rom)
    /\ ZR6p m' S p zp (fst (deflate_core_g gzh ds flush))
    /\ getr R 10 = zw (snd (deflate_core_g gzh ds flush))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DEFL_K6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core_g gzh ds flush))))))) mem m'
    /\ rod6p m' /\ ROM m'
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ lzk ds (fst (deflate_core_g gzh ds flush))
    /\ getr R 1 = ra.
Proof.
  intros regs P10 P11 P2 P1.
  exact (Defl6x_Mp.deflate_runxp ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS STS FAS SLS HUS RLS gzh
           RECMp RECM_prop HCH_okp regs HS P10 P11 P2 P1).
Qed.

End Walk.

(* ===================================================================== *)
(** ** The whole call: Defl6xApip.deflate_run6pg *)
(* ===================================================================== *)

(* deflate()'s precondition for deflate_run6pg: U's (D6U/Defl6x_T.SAFEGx) with Defl6p_E8M's dsafe6ph outside the
   header case *)
Definition SAFEGxp (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop) (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop :=
  DWF ds
  /\ (hcase ds -> dsafe6x (strat_safe STS FAS SLS HUS RLS) gzh ds f /\ hpre gzh ds f)
  /\ (~ hcase ds -> Defl6p_E8M.dsafe6ph (strat_safe STS FAS SLS HUS RLS) ds f).

Section Top.
(* deflate_core_g = deflate_core with no record outside the header states (            's ZdDeflGzU.deflate_core_g_null) *)
Hypothesis NULLG : CORE_NULL.

Theorem deflate_run6p_okgx :
  forall (ROM : (word -> option byte) -> Prop) (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop),
    memcpy_run6p -> tr_flush_bits_run6p ->
    lz_arm6p ROM AddrP.f_deflate_stored deflate_stored STS ->
    lz_arm6p ROM AddrP.f_deflate_fast deflate_fast FAS ->
    lz_arm6p ROM AddrP.f_deflate_slow deflate_slow SLS ->
    lz_arm6p ROM AddrP.f_deflate_huff deflate_huff HUS ->
    lz_arm6p ROM AddrP.f_deflate_rle deflate_rle RLS ->
    rom_local6p ROM ->
    memset_run6p -> tr_stored_block_run6p -> tr_align_run6p ->
    Defl6xApip.deflate_run6pg ROM (SAFEGxp STS FAS SLS HUS RLS).
Proof.
  intros ROM STS FAS SLS HUS RLS MEMCPY TFBITS AST AFA ASL AHU ARL HRL MEMSET TSB TALIGN.
  unfold Defl6xApip.deflate_run6pg.
  intros mem S p zp ds flush ra sp regs gzh E N C HL HROMC HP HI Hret HZR HROM HREC [HWF [HH HN]] P10 P11 P2 P1.
  destruct (hcase_dec ds) as [Hc|Hc].
  - destruct (HH Hc) as [HS HPRE].
    pose proof HS as (HLv & _). pose proof HLv as (_ & _ & _ & _ & _ & _ & (_ & Hgz) & _).
    destruct (HREC Hgz) as (GC & GA & UPB).
    assert (Hfl : 0 <= flush <= 5) by (destruct HS as ((Hf & _) & _); lia).
    assert (HK6 : 0 <= DEFL_FR6p <= DEFL_K6p) by (unfold DEFL_K6p, DEFL_FR6p; lia).
    pose (HF := {| dfh_K := {| dsh_L := HL; dsh_ret := Hret; dsh_zr := HZR; dsh_flush := Hfl; dsh_wf := HWF;
                               dsh_rom := HROM; dsh_roml := HRL; dsh_K := HK6 |};
                   dfh_P := HP; dfh_I := HI; dfh_img := HROMC |}).
    destruct (deflate_run_hdrp ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS STS FAS SLS HUS RLS AST AFA ASL AHU ARL
                MEMSET TSB TALIGN gzh E N C GC GA UPB HS HPRE regs P10 P11 P2 P1)
      as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk & Hra).
    exists R, m'. unfold A6P_DEFLATE.
    replace (zw AddrP.f_deflate) with ((waddr! AddrP.f_deflate) : word) by (apply bv_eq; reflexivity).
    split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
    split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|]. split; [exact Hk | exact Hra].
  - rewrite (core_g_nohdr NULLG gzh ds flush Hc).
    exact (Defl6p_E8M.deflate_run6p_okh ROM STS FAS SLS HUS RLS MEMCPY TFBITS AST AFA ASL AHU ARL HRL MEMSET TSB
             TALIGN mem S p zp ds flush ra sp regs HL HROMC HP HI Hret HZR HROM (conj HWF (HN Hc)) P10 P11 P2 P1).
Qed.

End Top.
End FXG.
