(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               9 border Require(s) re-pointed at the twin's D17b/ texts, 12 line(s) changed; nothing else differs *)
(*                    the BOTH edition of                   (the      tree's bytes): the path twin, and by hand
   the HOMES of two names: `CSAFEA` is Both.D6A.DeflSafeDefsA's (            's        of         re-homed out of
   DeflInstA; written by its whole path), `DSTORED_SAFEA` is Both.D6A.DStA6a_YW's (            's split by name).
   Every laid both statement it cites is the template's words. The template's header follows. *)
(*              (W4b part a,           ): unit-d's ASan deflate() precondition DeflOblA.SAFEGA CSAFEA at a live call's
   run state, gzhead 0: ZdSafe0bU's safeg_Y with CSAFEA (DeflInstA) in place of U's strat_safe over FB6.
   - csafeA_of: CSAFEA at a drained BUSY state (DeflInvCore.ZB), by strategy. huff / rle / fast from the FBSAFE6u copies
     (ZdSafeHuffAU / ZdSafeRleAU / ZdSafeFastAU); slow from ZdSafeBridgeAU.slow_safe6_of_drun plus U's FB-free rest of
     slow_safe6u (DeflInst6u.slow_safe6u_of_drun); stored (level 0) from the Section hypothesis STA.
   - safegA_Y: SAFEGA CSAFEA from ZdSafe0bU.dsafe6h_Y (generic in CSAFE), as safeg_Y does SAFEG6x.
   A live call: flush 0..5, 0 < avail_out < 2^31, FINISH only at Z_FINISH with no input, and no RANK error.
   Model level, image free. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateInv DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_1_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require RbWrap6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflSlow6u_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflInst6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflOblA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflSafeDefsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_YW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DHuA6a_Y. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DRlA6a_Y. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_Y. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DSlA6a_Y.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdSafe0aU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSafe0bU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSafeBridgeAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSafeHuffAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSafeRleAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSafeFastAU.

Import ListNotations.
Local Open Scope Z_scope.

Unset Lia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section CS.
Variables (ws hs PBL ILEN OCAP tot0 : Z).
Hypothesis HPBL : 512 <= PBL.
Hypothesis HOCAP : OCAP < 2 ^ 31.
Variable f : Z.
Hypothesis Hf : 0 <= f <= 5.
(** stored's ASan SAFE at a level-0 drained BUSY state (ZdSafeStoredAU) *)
Hypothesis STA : forall X, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflInvCore.ZB ws hs PBL ILEN OCAP tot0 X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status X = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.BUSY_STATE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_level X = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_YW.DSTORED_SAFEA X f.

Lemma csafeA_of : forall X, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflInvCore.ZB ws hs PBL ILEN OCAP tot0 X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status X = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.BUSY_STATE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA X f.
Proof using HPBL Hf STA.
  intros X Z SB. pose proof Z as (D & P0 & PO0).
  pose proof D as [C I CL Ews Ehs Epbl].
  pose proof (dcore_basics _ _ _ _ _ _ HPBL X D) as BB.
  assert (W0 : 0 <= ds_wrap X).
  { destruct (Z_lt_le_dec (ds_wrap X) 0) as [L|L]; [| exact L].
    exfalso. pose proof (proj1 (di_negwrap _ _ _ _ I L)) as E. rewrite SB in E. discriminate E. }
  assert (RW : RbWrap6u.rb_wrap (ds_wrap X)) by (unfold RbWrap6u.rb_wrap; lia).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA, DflA6a_F.strat_safeA.
  destruct (Z.eqb_spec (ds_level X) 0) as [L0|L0]; cbv beta iota; [exact (STA X Z SB L0) |].
  pose proof (dcore_drun _ _ _ _ _ _ X D P0 PO0 SB L0) as DR.
  destruct (Z.eqb_spec (ds_strategy X) 2) as [SH|SH]; cbv beta iota.
  { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdSafeHuffAU.huff_safe6u_of_drun _ _ _ _ _ _ HPBL f X DR SH Ews Ehs). }
  destruct (Z.eqb_spec (ds_strategy X) 3) as [SR|SR]; cbv beta iota.
  { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdSafeRleAU.rle_safe6u_of_drun _ _ _ _ _ _ HPBL f Hf X DR SR Ews Ehs). }
  assert (LZ : lz_strat X) by (split; unfold Z_HUFFMAN_ONLY, Z_RLE; assumption).
  destruct (Z.leb_spec (ds_level X) 3) as [L3|L3]; cbv beta iota.
  { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdSafeFastAU.fast_safe6u_of_drun _ _ _ _ _ _ HPBL f Hf X DR ltac:(lia) LZ RW Ews Ehs). }
  unfold DSlA6a_Y.DSLOW_SAFEA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflSlow6u_9.slow_safe6u.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflInst6u.slow_safe6u_of_drun _ _ _ _ _ _ HPBL f Hf X DR ltac:(lia) LZ RW Ews Ehs) as (_ & RS).
  split; [| exact RS].
  exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdSafeBridgeAU.slow_safe6_of_drun _ _ _ _ _ _ HPBL f Hf X DR ltac:(lia) LZ RW Ews Ehs).
Qed.

Variable Y : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state.
Hypothesis DY : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflInvCore.dcore ws hs PBL ILEN OCAP tot0 Y.
Hypothesis AO : 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y).
Hypothesis AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) < 2 ^ 31.
Hypothesis NI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) = 0.
Hypothesis F666 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status Y = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.FINISH_STATE -> f = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_FINISH /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) = 0.
Hypothesis RK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U.Defl6h_M.rank_err Y f = false.

(** SAFEGA CSAFEA at the run state (ZdSafe0bU.safeg_Y's form) *)
Theorem safegA_Y : forall gzh, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflOblA.SAFEGA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA gzh Y f.
Proof using AI AO DY F666 HOCAP HPBL Hf NI RK STA.
  intros gzh. pose proof DY as [CY IY CLY WsY HsY PbY].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdSafe0bU.dsafe6h_Y ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA
                csafeA_of) as DS.
  pose proof (dcore_basics _ _ _ _ _ _ HPBL Y DY) as BB.
  unfold DeflOblA.SAFEGA.
  split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdSafe0bU.DWF_of_dcfg; [exact CY | lia]|].
  split.
  - intros Hc. exfalso. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdSafe0bU.no_hcase0 ws hs PBL ILEN OCAP tot0 Y DY Hc).
  - intros _. split; [exact DS|]. split; [lia | exact RK].
Qed.
End CS.
