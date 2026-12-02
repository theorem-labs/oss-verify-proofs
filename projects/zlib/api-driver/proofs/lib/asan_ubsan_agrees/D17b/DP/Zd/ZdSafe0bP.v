(*              (Part D, ZD2_P,           ): F0b on P: the block function's SAFE at a covered call from the five P arm
   bridges, all at FB6 (stored: DeflStored6p_C; fast:           's DeflFast6p_B; slow:        's DeflSlow6_Bridgep;
   huff / rle: ZdSafeHuffP / ZdSafeRleP), and        's Defl6x_Tp.SAFEGxp at the run state (safe0_ofP). The model
   stages are U's: ZdSafe0bU.dsafe6h_Y takes the block function's SAFE as a parameter. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel DeflateLz
  DeflateBlk Deflate RefFlushPend1 RefDeflateEnd1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr4 RefDeflateHdr5
  RefDeflateTrl1 RefDeflMidOk RefDeflateRel DeflateInv DeflInvCore FB6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require DeflSlow6_1p DeflStored6p_B DeflStored6p_C DeflFast6p_S DeflFast6p_B
  DeflSlow6_Mp DeflSlow6_Bridgep DeflHuff6p_M DeflRle6p_M Defl6p_E8M Defl6x_Tp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSafeHuffP ZdSafeRleP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdSafe0aU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSafe0bU.
Import ListNotations.
Local Open Scope Z_scope.

Unset Lia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma DWF_of_dcfgP : forall s, dcfg s -> 0 <= cs_avail_out (ds_strm s) < 2 ^ 32 -> DeflSlow6_1p.DWF s.
Proof.
  intros s C AO. pose proof (dcfg_sizes s C) as (Sw & Sh & Sl & Shl).
  constructor; [exact (cf_wl _ C) | exact (cf_pl _ C) | exact (cf_hl _ C) | exact (cf_bl _ C) | lia | lia | lia | exact AO].
Qed.

(** the five block functions' SAFE on P, at FB6 (the bridges' form) *)
Definition STS6pB (ds : deflate_state) (f : Z) : Prop := DeflSlow6_1p.DWF ds /\ DeflStored6p_B.stored_safe6p ds f.
Definition FAS6pB (ds : deflate_state) (f : Z) : Prop := DeflSlow6_1p.DWF ds /\ DeflFast6p_S.fast_safe6p FB6 ds f.
Definition SLS6pB (ds : deflate_state) (f : Z) : Prop := DeflSlow6_1p.DWF ds /\ DeflSlow6_Mp.slow_safe6p FB6 ds f.
Definition HUS6pB (ds : deflate_state) (f : Z) : Prop := DeflSlow6_1p.DWF ds /\ DeflHuff6p_M.huff_safe6p FB6 ds f.
Definition RLS6pB (ds : deflate_state) (f : Z) : Prop := DeflSlow6_1p.DWF ds /\ DeflRle6p_M.rle_safe6p FB6 ds f.
Definition SAFEG6pB := Defl6x_Tp.SAFEGxp STS6pB FAS6pB SLS6pB HUS6pB RLS6pB.

Set Default Proof Using "All".
Section S.
Variables (ws hs PBL ILEN OCAP tot0 : Z).
Hypothesis HPBL : 512 <= PBL.
Hypothesis HOCAP : OCAP < 2 ^ 31.
Variable f : Z.
Hypothesis Hf : 0 <= f <= 5.

(** the block function's SAFE, by strategy, from the run invariant *)
Lemma csafe_ofP : forall X, ZB ws hs PBL ILEN OCAP tot0 X -> ds_status X = BUSY_STATE ->
  strat_safe STS6pB FAS6pB SLS6pB HUS6pB RLS6pB X f.
Proof.
  intros X (D & P0 & PO0) SB.
  pose proof D as [C I CL Ews Ehs Epbl].
  pose proof (dcore_basics _ _ _ _ _ _ HPBL X D) as BB.
  assert (DW : DeflSlow6_1p.DWF X) by (apply DWF_of_dcfgP; [exact C | lia]).
  assert (W0 : 0 <= ds_wrap X).
  { destruct (Z_lt_le_dec (ds_wrap X) 0) as [L|L]; [| exact L].
    exfalso. pose proof (proj1 (di_negwrap _ _ _ _ I L)) as E. rewrite SB in E. discriminate E. }
  assert (RW : RbWrap6u.rb_wrap (ds_wrap X)) by (unfold RbWrap6u.rb_wrap; lia).
  unfold strat_safe.
  destruct (Z.eqb_spec (ds_level X) 0) as [L0|L0]; cbv beta iota.
  - split; [exact DW|].
    exact (DeflStored6p_C.stored_safe6p_of_dsr0 _ _ _ _ _ _ X f (dcore_dsr0 _ _ _ _ _ _ X D P0 PO0 SB L0) Hf
             ltac:(lia)).
  - pose proof (dcore_drun _ _ _ _ _ _ X D P0 PO0 SB L0) as DR.
    destruct (Z.eqb_spec (ds_strategy X) Z_HUFFMAN_ONLY) as [SH|SH]; cbv beta iota.
    + split; [exact DW|]. exact (ZdSafeHuffP.huff_safe6p_of_drun _ _ _ _ _ _ HPBL f X DR SH Ews Ehs).
    + destruct (Z.eqb_spec (ds_strategy X) Z_RLE) as [SR|SR]; cbv beta iota.
      * split; [exact DW|]. exact (ZdSafeRleP.rle_safe6p_of_drun _ _ _ _ _ _ HPBL f Hf X DR SR Ews Ehs).
      * assert (LZ : lz_strat X) by (split; assumption).
        destruct (Z.leb_spec (ds_level X) 3) as [L3|L3]; cbv beta iota.
        -- split; [exact DW|].
           exact (DeflFast6p_B.fast_safe6p_of_drun _ _ _ _ _ _ HPBL f Hf X DR ltac:(lia) LZ RW Ews Ehs).
        -- split; [exact DW|].
           exact (DeflSlow6_Bridgep.slow_safe6p_of_drun _ _ _ _ _ _ HPBL f Hf X DR ltac:(lia) LZ RW Ews Ehs).
Qed.

End S.

Section BP.
Variables (ws hs PBL ILEN OCAP tot0 : Z).
Hypothesis HPBL : 512 <= PBL.
Hypothesis HOCAP : OCAP < 2 ^ 31.
Variable f : Z.
Hypothesis Hf : 0 <= f <= 5.
Variable Y : deflate_state.
Hypothesis DY : dcore ws hs PBL ILEN OCAP tot0 Y.
Hypothesis AO : 0 < cs_avail_out (ds_strm Y).
Hypothesis AI : cs_avail_in (ds_strm Y) < 2 ^ 31.
Hypothesis NI : cs_next_in (ds_strm Y) = 0.
Hypothesis F666 : ds_status Y = FINISH_STATE -> f = Z_FINISH /\ cs_avail_in (ds_strm Y) = 0.
Hypothesis RK : rank_err Y f = false.

(**        's SAFEGxp at the run state, with the P blocks' SAFE at FB6 *)
Theorem safeg_YP : forall gzh, SAFEG6pB gzh Y f.
Proof.
  intros gzh. pose proof DY as [CY IY CLY WsY HsY PbY].
  pose proof (ZdSafe0bU.dsafe6h_Y ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666
                (strat_safe STS6pB FAS6pB SLS6pB HUS6pB RLS6pB)
                (csafe_ofP ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf)) as DS.
  pose proof (dcore_basics _ _ _ _ _ _ HPBL Y DY) as BB.
  unfold SAFEG6pB, Defl6x_Tp.SAFEGxp.
  split; [apply DWF_of_dcfgP; [exact CY | lia]|].
  split.
  - intros HC. exfalso. exact (ZdSafe0bU.no_hcase0 _ _ _ _ _ _ Y DY HC).
  - intros _. unfold Defl6p_E8M.dsafe6ph. split; [exact DS|]. split; [lia | exact RK].
Qed.

End BP.

(** F0b's SAFE on P at the call: the run state of a DI state at gzhead 0 and a covered call *)
Theorem safe0_ofP : forall (s0 : deflate_state) (zc : ZCall) (f : Z) (gzh : GzHeader.gz_header),
  DI s0 -> zcall_ok zc -> DeflInvCore.DADLER2 (ds_wrap s0) (zs_adler (zc_strm zc)) -> 512 <= ds_lit_bufsize s0 * 4 ->
  0 <= f <= 5 -> 0 < zc_avail_out zc < 2 ^ 31 -> zlength (zc_input zc) < 2 ^ 31 ->
  (ds_status s0 = FINISH_STATE -> f = Z_FINISH /\ zc_input zc = []) ->
  rank_err (set_strm s0 (cstrm_of_call zc)) f = false ->
  SAFEG6pB gzh (set_strm s0 (cstrm_of_call zc)) f.
Proof.
  intros s0 zc f gzh DI0 ZC AD HP Hf AOc ILc F6 RK.
  pose proof (dcore_entry (ds_w_size s0) (ds_hash_size s0) (ds_lit_bufsize s0 * 4) (zlength (zc_input zc))
                (zc_avail_out zc) (zs_total_out (zc_strm zc)) s0 zc DI0 ZC AD eq_refl eq_refl eq_refl eq_refl eq_refl
                eq_refl) as D.
  apply (safeg_YP _ _ _ _ _ _ HP (proj2 AOc) f Hf _ D); unfold cstrm_of_call;
    cbn [ds_strm ds_status ds_pending set_strm cs_avail_out cs_avail_in cs_next_in].
  - lia.
  - exact ILc.
  - reflexivity.
  - intros E. destruct (F6 E) as [F4 EI]. split; [exact F4|]. rewrite EI. reflexivity.
  - exact RK.
Qed.
