(*                     (                          ): r2 port of         D17b/DU/Zd/ZdSafeA0U.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; otherwise statements and proofs as 11-15. *)
(*              (W4b part a,           ): unit-d's ASan deflate() precondition DeflOblA.SAFEGA CSAFEA at a live call's
   run state, gzhead 0: ZdSafe0bU's safeg_Y with CSAFEA (DeflInstA) in place of U's strat_safe over FB6.
   - csafeA_of: CSAFEA at a drained BUSY state (DeflInvCore.ZB), by strategy. huff / rle / fast from the FBSAFE6u copies
     (ZdSafeHuffAU / ZdSafeRleAU / ZdSafeFastAU); slow from ZdSafeBridgeAU.slow_safe6_of_drun plus U's FB-free rest of
     slow_safe6u (DeflInst6u.slow_safe6u_of_drun); stored (level 0) from the Section hypothesis STA.
   - safegA_Y: SAFEGA CSAFEA from ZdSafe0bU.dsafe6h_Y (generic in CSAFE), as safeg_Y does SAFEG6x.
   A live call: flush 0..5, 0 < avail_out < 2^31, FINISH only at Z_FINISH with no input, and no RANK error.
   Model level, image free. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInv DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflSlow6_1_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Defl6x_T0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require RbWrap6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require TFB6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require DeflSlow6u_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require DeflInst6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflOblA DeflInstA DflA6a_F DStA6a_Y DHuA6a_Y DRlA6a_Y DFsA6a_Y DSlA6a_Y.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdSafe0aU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdSafe0bU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdSafeBridgeAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdSafeHuffAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdSafeRleAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdSafeFastAU.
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
Hypothesis STA : forall X, ZB ws hs PBL ILEN OCAP tot0 X -> ds_status X = BUSY_STATE -> ds_level X = 0 ->
  DStA6a_Y.DSTORED_SAFEA X f.

Lemma csafeA_of : forall X, ZB ws hs PBL ILEN OCAP tot0 X -> ds_status X = BUSY_STATE -> DeflInstA.CSAFEA X f.
Proof.
  intros X Z SB. pose proof Z as (D & P0 & PO0).
  pose proof D as [C I CL Ews Ehs Epbl].
  pose proof (dcore_basics _ _ _ _ _ _ HPBL X D) as BB.
  assert (W0 : 0 <= ds_wrap X).
  { destruct (Z_lt_le_dec (ds_wrap X) 0) as [L|L]; [| exact L].
    exfalso. pose proof (proj1 (di_negwrap _ _ _ _ I L)) as E. rewrite SB in E. discriminate E. }
  assert (RW : RbWrap6u.rb_wrap (ds_wrap X)) by (unfold RbWrap6u.rb_wrap; lia).
  unfold DeflInstA.CSAFEA, DflA6a_F.strat_safeA.
  destruct (Z.eqb_spec (ds_level X) 0) as [L0|L0]; cbv beta iota; [exact (STA X Z SB L0) |].
  pose proof (dcore_drun _ _ _ _ _ _ X D P0 PO0 SB L0) as DR.
  destruct (Z.eqb_spec (ds_strategy X) 2) as [SH|SH]; cbv beta iota.
  { exact (ZdSafeHuffAU.huff_safe6u_of_drun _ _ _ _ _ _ HPBL f X DR SH Ews Ehs). }
  destruct (Z.eqb_spec (ds_strategy X) 3) as [SR|SR]; cbv beta iota.
  { exact (ZdSafeRleAU.rle_safe6u_of_drun _ _ _ _ _ _ HPBL f Hf X DR SR Ews Ehs). }
  assert (LZ : lz_strat X) by (split; unfold Z_HUFFMAN_ONLY, Z_RLE; assumption).
  destruct (Z.leb_spec (ds_level X) 3) as [L3|L3]; cbv beta iota.
  { exact (ZdSafeFastAU.fast_safe6u_of_drun _ _ _ _ _ _ HPBL f Hf X DR ltac:(lia) LZ RW Ews Ehs). }
  unfold DSlA6a_Y.DSLOW_SAFEA, DeflSlow6u_9.slow_safe6u.
  pose proof (DeflInst6u.slow_safe6u_of_drun _ _ _ _ _ _ HPBL f Hf X DR ltac:(lia) LZ RW Ews Ehs) as (_ & RS).
  split; [| exact RS].
  exact (ZdSafeBridgeAU.slow_safe6_of_drun _ _ _ _ _ _ HPBL f Hf X DR ltac:(lia) LZ RW Ews Ehs).
Qed.

Variable Y : deflate_state.
Hypothesis DY : dcore ws hs PBL ILEN OCAP tot0 Y.
Hypothesis AO : 0 < cs_avail_out (ds_strm Y).
Hypothesis AI : cs_avail_in (ds_strm Y) < 2 ^ 31.
Hypothesis NI : cs_next_in (ds_strm Y) = 0.
Hypothesis F666 : ds_status Y = FINISH_STATE -> f = Z_FINISH /\ cs_avail_in (ds_strm Y) = 0.
Hypothesis RK : rank_err Y f = false.

(** SAFEGA CSAFEA at the run state (ZdSafe0bU.safeg_Y's form) *)
Theorem safegA_Y : forall gzh, DeflOblA.SAFEGA DeflInstA.CSAFEA gzh Y f.
Proof.
  intros gzh. pose proof DY as [CY IY CLY WsY HsY PbY].
  pose proof (ZdSafe0bU.dsafe6h_Y ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666 DeflInstA.CSAFEA
                csafeA_of) as DS.
  pose proof (dcore_basics _ _ _ _ _ _ HPBL Y DY) as BB.
  unfold DeflOblA.SAFEGA.
  split; [apply ZdSafe0bU.DWF_of_dcfg; [exact CY | lia]|].
  split.
  - intros Hc. exfalso. exact (ZdSafe0bU.no_hcase0 ws hs PBL ILEN OCAP tot0 Y DY Hc).
  - intros _. split; [exact DS|]. split; [lia | exact RK].
Qed.
End CS.
