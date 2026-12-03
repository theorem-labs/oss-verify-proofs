(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateParamsLiveAU DriverAstrDeflateParamsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BoundedRunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A04_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz DeflateApi2.
Import ListNotations. Local Open Scope Z_scope.
Module Live:=DriverAstrDeflateParamsLiveAU.
Module Gen:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.

Definition tail (zr:ZRet) : MD PStateA aptrA zt zobj Z :=
  bindD (match zr_output zr with
         | []=>retD tt
         | out=>zreport psa_so set_so_psa (DslBytes.s "  out"%string) (zr_rc zr) out
         end) (fun _=>bindD (Gen.note_msg psa_so set_so_psa (zr_strm zr)) (fun _=>retD (ZArmsD.rc_okZ (zr_rc zr)))).
Definition report lv st (v:Live.values) : MD PStateA aptrA zt zobj Z :=
  let '(_,_,zr,pend,bits):=v in
  bindD (znote psa_so set_so_psa (SU_A04_H.dparams_line4U (lv mod 11-1) (st mod 5) (zr_rc zr) pend bits)) (fun _=>tail zr).

Lemma split_run slot hn z ds lv st (d:DS) s:
  0<=lv -> 0<=st ->
  DriverAstrDeflateParamsAU.change_params slot hn z ds lv st (d_t d) d s =
  bindD (Live.run slot hn z ds lv st) (report lv st) d s.
Proof.
  intros lv0 st0.
  assert (level: -1 + Z.of_N (Z.to_N lv mod 11) = lv mod 11-1) by (rewrite N2Z.inj_mod,Z2N.id by lia;lia).
  assert (strat: Z.of_N (Z.to_N st mod 5)=st mod 5) by (rewrite N2Z.inj_mod,Z2N.id by lia;reflexivity).
  unfold DriverAstrDeflateParamsAU.change_params. rewrite level,strat.
  set (mark:=Live.HS.def_slot_setHS d slot z ds (Z.lor hn 256)).
  assert (bind_pure:forall (A B:Type) (x:MD PStateA aptrA zt zobj A) (k:A->MD PStateA aptrA zt zobj B)
    da sa v db, x da sa=mret (v,db) sa -> bindD x k da sa=k v db sa).
  { intros A B x k da sa v db E. unfold bindD,mbind. rewrite E. reflexivity. }
  rewrite (bind_pure _ _ _ _ d s tt mark eq_refl).
  destruct (BoundedRunA.boundedDA DslZlib.SC_OUT mark) as [cap next] eqn:read.
  pose proof (BoundedRunA.dsl_bounded_evalSA DslZlib.SC_OUT mark s) as bound. rewrite read in bound.
  rewrite (bind_pure _ _ _ _ mark s cap next bound).
  rewrite (bind_pure _ _ _ _ next s (hd_lookup (zt_heads (d_t next)) (ds_gzhead ds)) next eq_refl).
  subst mark. unfold Live.run.
  pose proof (bind_pure _ _ _ (Live.public_result slot (Z.lor hn 256) z ds lv st) _ s cap next bound) as eval.
  unfold Live.public_result in eval.
  destruct (DeflateGz.deflateParams_pm _ ds _ _ _) as [after zr] eqn:par.
  destruct (DeflateApi2.deflatePending14_m after) as [[prc pend] bits] eqn:query.
  rewrite (bind_pure _ _ _ _ next s tt (DeflateParamsSlotAU.hsd04 slot (zr_strm zr) after (Z.lor hn 256) next) eq_refl).
  rewrite (bind_pure _ _ (fun d=>bindD _ (Live.public_result slot (Z.lor hn 256) z ds lv st)
      (Live.HS.def_slot_setHS d slot z ds (Z.lor hn 256))) (report lv st) d s (cap,after,zr,pend,bits)
    (DeflateParamsSlotAU.hsd04 slot (zr_strm zr) after (Z.lor hn 256) next) eval).
  reflexivity.
Qed.
