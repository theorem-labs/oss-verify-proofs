(* SPDX-License-Identifier: MIT *)
(** * GzDA.E_Params: piece E3 at deflateParams: the call's output plus the budget it leaves is at most the budget
    it found

    gzsetparams calls deflateParams with no input ([DA_ParamsBr.dp_x0]).  Its deflate(Z_BLOCK) is
    [E_E1.deflate_core_E1] with no input used and no marker charge ([E_Core.echarge Z_BLOCK = 0]); the level and
    strategy change after it touches none of the fields [E_Pot.ebud] reads ([ebud_dp_switch]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz Deflate DeflateSafe RefDeflateRel
  RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_pat Br_qzd DA_ParamsBr Br_dpq E_Pot E_Core E_E1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP Require Import DP_Model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the level / strategy change keeps the budget *)
Lemma ebud_dp_switch : forall X lv strategy,
  ebud (set_strategy (if negb (ds_level X =? lv) then dparams_set_level X lv else X) strategy) = ebud X.
Proof.
  intros X lv strategy. destruct (negb (ds_level X =? lv)); [| reflexivity].
  unfold dparams_set_level. cbv zeta. destruct (configuration_table lv) as [[[g l] n] c].
  destruct ((ds_level X =? 0) && negb (ds_matches X =? 0)); [destruct (ds_matches X =? 1)|]; reflexivity.
Qed.

Section ParamsE.
  Variables (x : deflate_state) (level strategy ao : Z).
  Hypothesis HINV : dinvq x.
  Hypothesis HAO : 0 <= ao < 2 ^ 31.

  (** E3, params: [zlen outb + dbud x' <= dbud x], uncharged *)
  Theorem dparams_E :
    let x' := fst (deflateParams_core (dp_x0 x ao) level strategy) in
    Z.of_nat (length (cs_out_rev (ds_strm x'))) + ebud x' <= ebud x /\ 0 <= ebud x'.
  Proof using HINV HAO.
    cbv zeta.
    pose proof (dparams_dinvq x level strategy ao HINV HAO) as Q'.
    split; [| exact (ebud_nonneg _ (proj1 (proj1 Q')))]. clear Q'.
    pose proof (dpq_x0 x ao HINV) as Q0. pose proof Q0 as ((DD0 & _) & _). pose proof DD0 as [D0 X0].
    assert (E0 : Z.of_nat (length (cs_out_rev (ds_strm (dp_x0 x ao)))) + ebud (dp_x0 x ao) = ebud x) by reflexivity.
    destruct (dp_valid_dec level strategy) as [[HL HS4]|HV].
    2:{ rewrite (deflateParams_core_bad _ level strategy (df_status _ D0) HV). cbn [fst]. lia. }
    rewrite (dp_core_level (dp_x0 x ao) level strategy).
    rewrite (deflateParams_core_eq (dp_x0 x ao) (dp_level level) strategy (df_status _ D0) HL HS4).
    destruct (dparams_flushes (dp_x0 x ao) (dp_level level) strategy).
    - pose proof (deflate_core_E1 x (mkZCall [] ao (zstrm_of_cs (ds_strm x))) Z_BLOCK HINV (dpq_zc x ao HINV HAO)
                    ltac:(unfold Z_BLOCK; lia) eq_refl (proj2 HAO)) as [E1 _].
      pose proof (dinvq_core x (mkZCall [] ao (zstrm_of_cs (ds_strm x))) Z_BLOCK HINV (dpq_zc x ao HINV HAO)
                    ltac:(unfold Z_BLOCK; lia) eq_refl (proj2 HAO)) as C.
      cbv zeta in C. destruct C as (_ & N1 & _).
      change (DeflateState.set_strm x (cstrm_of_call (mkZCall [] ao (zstrm_of_cs (ds_strm x))))) with (dp_x0 x ao)
        in E1, N1.
      change (zlength (zc_input (mkZCall [] ao (zstrm_of_cs (ds_strm x))))) with 0 in N1.
      replace (echarge Z_BLOCK) with 0 in E1 by reflexivity.
      revert E1 N1. generalize (deflate_core (dp_x0 x ao) Z_BLOCK). intros [s1 err]. cbn [fst snd]. intros E1 N1.
      destruct (err =? Z_STREAM_ERROR); cbn [fst]; [lia|].
      destruct (_ || _); cbn [fst]; [lia|].
      rewrite strm_dp_switch, ebud_dp_switch. lia.
    - cbn [fst]. rewrite strm_dp_switch, ebud_dp_switch. lia.
  Qed.
End ParamsE.
