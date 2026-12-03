(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateLz DeflateInv DeflInvCore RefDeflateRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DeflMuDefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvDef.
Local Open Scope Z_scope.

Lemma call_bounds : forall z ds inp ao, GzDinvDef.gz_dinv z ds -> RefDeflateRel.zcall_ok (mkZCall inp ao z) ->
  ds_lit_bufsize ds = 16384 ->
  let s := DeflateState.set_strm ds (DeflateState.cstrm_of_call (mkZCall inp ao z)) in
  (0 <= ds_pending s <= 65536) /\ (0 <= ds_bi_valid s <= 16) /\ (0 <= ds_lookahead s <= 65536)
  /\ (0 <= ds_match_available s <= 1) /\ (0 <= ds_sym_next s <= 3 * 16383)
  /\ (ds_level s = 0 -> 0 <= ds_strstart s - ds_block_start s <= 65536)
  /\ ds_lit_bufsize s = 16384 /\ (0 <= cs_avail_in (ds_strm s) < 2 ^ 32)
  /\ 0 <= mu_beta s /\ 0 <= ds_pending s /\ 0 <= ds_bi_valid s.
Proof.
  intros z ds inp ao (DI0 & LB4 & AD & TB & _) ZC LB. cbv zeta.
  pose proof (dcore_entry (ds_w_size ds) (ds_hash_size ds) 65536 (zlength inp) ao (zs_total_out z) ds (mkZCall inp ao z)
                DI0 ZC AD eq_refl eq_refl ltac:(rewrite LB; reflexivity) eq_refl eq_refl eq_refl) as D.
  set (s := set_strm ds (cstrm_of_call (mkZCall inp ao z))) in *.
  pose proof (dcore_basics (ds_w_size ds) (ds_hash_size ds) 65536 (zlength inp) ao (zs_total_out z) ltac:(lia) s D)
    as (Bws & Bpbl & Bpbs & Bbl & P0 & PO0 & POP & BV & BB & AI0 & NI0 & NIA & IL & AO0 & AOE & OC & OL & TI & ADs & WR & LF
        & STR & LK & LV & SG).
  destruct D as [C I CL Ews Ehs Epbl].
  assert (LBs : ds_lit_bufsize s = 16384) by (subst s; DeflateInv.dsr; exact LB).
  pose proof (di_ma _ _ _ _ I) as MA.
  pose proof (di_room _ _ _ _ I) as RM. rewrite (cf_symend _ C), LBs in RM.
  destruct (di_syms _ _ _ _ I) as (syms & Dy & _). pose proof (sy_next _ _ Dy) as SN.
  pose proof (di_bs _ _ _ _ I) as BS. pose proof (di_bs0 _ _ _ _ I) as BS0.
  assert (P32 : 2 ^ 32 = 4294967296) by reflexivity. rewrite P32 in *.
  assert (MB : 0 <= mu_beta s).
  { unfold mu_beta. destruct (Z.eqb_spec (ds_level s) 0) as [E|E]; Z.div_mod_to_equations; lia. }
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [intros E; specialize (BS0 E); lia|].
  split; [exact LBs|]. split; [lia|]. split; [exact MB|]. split; lia.
Qed.
