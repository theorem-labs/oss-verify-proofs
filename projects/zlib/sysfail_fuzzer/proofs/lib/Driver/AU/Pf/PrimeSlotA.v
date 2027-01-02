(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflatePrimeBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA ArmHsetSA A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateApi2 DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Q := DeflatePrimeBodyA.

Lemma replace_nth {T} (l:list T) i (a:T) : KitFacts.set_nth i l (nth i l a)=l.
Proof. revert i;induction l as [|x l ih];intros [|i];cbn;try reflexivity;now rewrite ih. Qed.

Lemma refile d i z ds n :
  nthN i (d_h d) h_empty = {| h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=n |} ->
  Q.hs09 d i z ds n = d.
Proof.
  intro at_slot. unfold Q.hs09. rewrite <-at_slot,KitFacts.set_nthN_set_nth,KitFacts.nthN_nth,replace_nth.
  destruct d;reflexivity.
Qed.

Lemma overwrite d i z ds n z' ds' n' : Q.hs09 (Q.hs09 d i z ds n) i z' ds' n' = Q.hs09 d i z' ds' n'.
Proof.
  unfold Q.hs09. rewrite A_hinsPfA.d_h_sd_hA,A_hinsPfA.sd_h_sd_hA,A_hinsPfA.set_nthN_twiceA. reflexivity.
Qed.

Lemma member d i z ds n :
  (i < 16)%N -> dinv (Q.hs09 d i z ds n) ->
  nthN i (d_h (Q.hs09 d i z ds n)) h_empty = {| h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=n |}.
Proof.
  intros small di. pose proof (vw_h_len _ (di_wf _ di)) as len.
  unfold Q.hs09 in *. rewrite A_hinsPfA.d_h_sd_hA,KitFacts.length_set_nthN in len.
  rewrite A_hinsPfA.d_h_sd_hA. apply ArmHsetSA.nthN_setHS_same;lia.
Qed.

Lemma pending {rc:runConstT} F R d s m c i z ds n pr pend bits :
  MemInvAc LR HP AI F R d s m c -> (i < 16)%N ->
  nthN i (d_h d) h_empty = {| h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=n |} ->
  deflatePending14_m ds = (pr,pend,bits) -> pr=Z_OK /\ 0<=pend<2^31 /\ 0<=bits<2^31.
Proof.
  intros inv small at_slot out. destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI F R d s m c) inv)
     as (la & lbl & er & _ & _ & _ & _ & _ & heap & (HA & table) & _).
  pose proof table as (_ & (_ & slots) & _). pose proof (slots (N.to_nat i) ltac:(lia)) as src.
  rewrite <- !KitFacts.nthN_nth,at_slot in src.
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_repA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.kind_ofA h_p h_n h_kind] in src.
  destruct src as (_ & _ & _ & ds' & twin & (zs & p & gh & rep) & _ & (checked & _) & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_at_hz in rep.
  assert (ranges:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_rangesA ds') by tauto.
  assert (sizes:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsizesA ds') by tauto.
  assert (fields:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_invA ds' zs p) by tauto.
  destruct ranges as (_ & pending_bound & _). destruct fields as (_ & _ & bb & _ & po & cap & _).
  destruct sizes as (_ & hb & _ & _ & _ & _ & _ & lit & _ & _ & _ & _ & _ & sz).
  assert (ep:ds_pending ds'=ds_pending ds) by ZdTwinU.deq_eq twin.
  assert (eb:ds_bi_valid ds'=ds_bi_valid ds) by ZdTwinU.deq_eq twin.
  assert (le:2^(ds_hash_bits ds'-1)<=2^15) by (apply Z.pow_le_mono_r;lia).
  assert (pp:0<=ds_pending ds<2^31) by lia.
  unfold deflatePending14_m in out. rewrite checked,wrap32_mod,(Z.mod_small (ds_pending ds)) in out by lia.
  rewrite Z.eqb_refl in out; cbn in out. inversion out;lia.
Qed.
