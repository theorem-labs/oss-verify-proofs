(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog Inflate InflateHead HarnessFacts
  InflateCarDef InflateCarrier InflateInvCall InflateHmBridge InflatePHead InflateResFacts InflateTot.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsInf6S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsInf2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
Import ListNotations.
Open Scope Z_scope.

Section Inflate.
Context {St : Type}.
Variables (hooks : zhooks St) (st : inflate_state) (input : list Z) (cap : Z) (z : zstrm) (flush : Z)
  (hd : gz_header) (g : St) (st' : inflate_state) (zr : ZRet) (hd' : gz_header) (g' : St).
Local Notation call := (mkZCall input cap z).
Hypotheses (carrier : InflateCarDef.CAR st) (valid : InflateInvCall.zcall_ok call)
  (staged : zlength input <= 8192)
  (returned : InflateHead.inflate_hm ivar_16 hooks st call flush hd g = Prog.MRet (((st',zr),hd'),g')).

Local Lemma plain_result answer :
  InflateResFacts.res_facts (zlength input) cap (snd (fst (HarnessFacts.inflate_p ivar_16 answer st call flush))).
Proof.
  destruct (proj1 (InflateCarrier.CAR_UIc st) carrier) as (ui & window & _).
  pose proof (InflateResFacts.infl_res_facts ivar_16 answer (iset_head st 0) call flush ui valid
    ltac:(change (zlength input+4<2^32);lia) window) as res.
  rewrite InflatePHead.inflate_p_head in res.
  destruct (HarnessFacts.inflate_p ivar_16 answer st call flush) as [[s r] a];exact res.
Qed.

Lemma result : InflateResFacts.res_facts (zlength input) cap zr.
Proof.
  destruct (Inflate.inflateStateCheck st) eqn:checked.
  - pose proof (plain_result None) as facts. unfold HarnessFacts.inflate_p in facts. rewrite checked in facts.
    pose proof returned as run. unfold InflateHead.inflate_hm in run. rewrite checked in run.
    unfold sret in run. injection run as _ value _ _. rewrite <-value. exact facts.
  - destruct (proj1 (InflateCarrier.CAR_UIc st) carrier) as (ui & window & _).
    assert (size : zlength (zc_input call)+4<2^32) by (change (zlength input+4<2^32);lia).
    destruct (InflateHmBridge.inflate_hm_bridge ivar_16 hooks st call flush hd g _ g' ui valid size window returned)
      as [answer [(_ & _ & _ & same) | (wh & wp & stopped & related & _ & denied & _)]].
    + cbn [fst snd] in same. rewrite same. exact (plain_result answer).
    + cbn [fst] in denied. injection denied as _ value. rewrite value.
      pose proof (InflateHmBridge.rg_exit ivar_16 flush st call ui valid size window) as exit_range.
      rewrite stopped in exit_range. cbn [snd] in exit_range.
      set (grant:=Some (0%N,fun _:Z=>0)).
      assert (ok : InflateHmBridge.lv_so flush wp grant<>None).
      { unfold InflateHmBridge.lv_so. destruct (InflateHmBridge.lv_need flush wp);[|discriminate].
        destruct (is_window_blk (fst (InflateHmBridge.lv_pre wp)));discriminate. }
      pose proof (plain_result grant) as facts.
      rewrite (InflateHmBridge.inflate_p_went ivar_16 _ st call flush checked),stopped in facts.
      cbv beta iota in facts. rewrite <- (InflateHmBridge.leave_same flush wp _ exit_range ok) in facts.
      assert (call_eq : snd (InflateHmBridge.lv_pre wh)=snd (InflateHmBridge.lv_pre wp)).
      { destruct related as [-> | (l & -> & _)];[reflexivity|rewrite InflateHmBridge.lv_pre_len;reflexivity]. }
      rewrite call_eq. destruct (InflateHmBridge.lv_so flush wp grant) as [s'|];[|contradiction].
      cbn [InflateHmBridge.lv_fin snd] in facts. unfold InflateResFacts.res_facts,zret_of_icall in facts |- *.
      cbn [zr_strm zr_rc zr_consumed zr_output] in facts |- *.
      destruct facts as (a & b & c & d & _ & e & f & h).
      assert (code : -2^31<=Z_MEM_ERROR<2^31) by (unfold Z_MEM_ERROR;lia).
      exact (conj a (conj b (conj c (conj d (conj code (conj e (conj f h))))))).
Qed.

Theorem counters_and_volume :
  let produced := zlength (zr_output zr) in let left := zlength input-zr_consumed zr in
  0<=left<=zlength input+4 /\ 0<=cap-produced<=cap /\
  cap-(cap-produced)=produced /\ Forall (fun b=>0<=b<256) (zr_output zr) /\
  zs_total_out (zr_strm zr)=wrap64 (zs_total_out z+produced) /\ is_head st'=is_head st.
Proof.
  cbv zeta. destruct result as (_ & _ & _ & _ & _ & consumed & volume & bytes).
  pose proof (InflateTot.inflate_hm_tot ivar_16 St hooks st call flush hd g _ g' valid
    ltac:(change (zlength input+4<2^32);lia) returned carrier) as total.
  pose proof (ZtKeepI.ihm_head ivar_16 St hooks st call flush hd g st' zr hd' g' returned) as head.
  repeat split;first [exact bytes|exact total|exact head|lia].
Qed.
End Inflate.

Theorem returns_with_schedule st input cap z fl hd tick schedule cfg :
  ZArmsInf2.gmodeW st -> InflateCarDef.CAR st -> InflateInvCall.zcall_ok (mkZCall input cap z) ->
  zlength input<=8192 ->
  let hooks:=ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0 in
  let g:=ZHooksD.mkG tick schedule cfg [] in
  exists st' zr hd' g',
    InflateHead.inflate_hm ivar_16 hooks st (mkZCall input cap z) (ZArmsGen.inf_flushes fl) hd g=Prog.MRet (((st',zr),hd'),g') /\
    ZHooksD.zg_sched32 g'=schedule /\ ZHooksD.zg_cfg g'=cfg /\
    0<=zlength input-zr_consumed zr<=zlength input+4 /\
    0<=zlength (zr_output zr)<=cap /\ Forall (fun b=>0<=b<256) (zr_output zr) /\
    zs_total_out (zr_strm zr)=wrap64 (zs_total_out z+zlength (zr_output zr)) /\ is_head st'=is_head st.
Proof.
  intros mode carrier call staged hooks g.
  destruct (ZArmsInf6S.inflate_hm_runN st (mkZCall input cap z) (ZArmsGen.inf_flushes fl) hd mode tick schedule cfg)
    as ([[st' zr] hd'] & g' & run & sched & config & _).
  destruct (counters_and_volume hooks st input cap z (ZArmsGen.inf_flushes fl) hd g st' zr hd' g'
    carrier call staged run) as (left & capacity & _ & bytes & total & head).
  exists st',zr,hd',g'. split;[exact run|]. split;[exact sched|]. split;[exact config|].
  split;[exact left|]. split;[lia|exact (conj bytes (conj total head))].
Qed.

Section Filing.
Context {ptr : Type}.
Local Notation DS := (dstate ptr DslZlibS.zt DslZlibS.zobj).

Definition synchronize (d : DS) id (h : gz_header) : DS :=
  if id =? 0 then d else
    let t := d_t d in
    let t' := DslZlibS.zt_set_heads t (DslZlib.hd_update (DslZlibS.zt_heads t) id h) in
    sd_t (sd_t d t') (DslZlibS.zt_set_ibufs t'
      (DslZlib.ib_update (DslZlibS.zt_ibufs t') id (DslZlib.ib_sync (DslZlib.ib_lookup (DslZlibS.zt_ibufs t') id) h))).

Definition file (d : DS) slot hn (z : zstrm) (st : inflate_state) id hd : DS :=
  let dx := synchronize d id hd in
  sd_h dx (DslBytes.set_nthN slot (d_h dx)
    {| DslState.h_kind := DslZlib.K_INF; DslState.h_p := Some (DslZlibS.ZO_inf z st); DslState.h_n := hn |}).

Definition store_and_continue {St B : Type} id slot hn z st hd (k : MD St ptr DslZlibS.zt DslZlibS.zobj B) :=
  bindD (ZArmsGen.hd_put_sync id hd) (fun _ =>
    bindD (ZArmsGen.hstore slot DslZlib.K_INF (DslZlibS.ZO_inf z st) hn) (fun _ => k)).



Lemma store_then_continuation {St B : Type} id :
  @store_and_continue St B id =
  (fun slot hn z st hd k d => k (file d slot hn z st id hd)).
Proof. unfold store_and_continue,ZArmsGen.hd_put_sync,file,synchronize. destruct (id=?0);reflexivity. Qed.

Lemma store_then {St B : Type} (k : MD St ptr DslZlibS.zt DslZlibS.zobj B) d s slot hn z st id hd :
  bindD (ZArmsGen.hd_put_sync id hd) (fun _ =>
    bindD (ZArmsGen.hstore slot DslZlib.K_INF (DslZlibS.ZO_inf z st) hn) (fun _=>k)) d s =
  k (file d slot hn z st id hd) s.
Proof.
  change (store_and_continue id slot hn z st hd k d s = k (file d slot hn z st id hd) s).
  now rewrite store_then_continuation.
Qed.

Lemma filed_handles (d : DS) slot hn z st id hd :
  (N.to_nat slot<length (d_h d))%nat ->
  let dx:=file d slot hn z st id hd in
  DslBytes.nthN slot (d_h dx) DslState.h_empty =
    {| DslState.h_kind:=DslZlib.K_INF; DslState.h_p:=Some (DslZlibS.ZO_inf z st); DslState.h_n:=hn |} /\
  (forall j, j<>slot -> DslBytes.nthN j (d_h dx) DslState.h_empty=DslBytes.nthN j (d_h d) DslState.h_empty) /\
  d_alloc_n dx=d_alloc_n d /\ d_blocks dx=d_blocks d.
Proof.
  intros room. unfold file,synchronize. destruct (id=?0);cbn [d_h sd_h sd_t d_alloc_n d_blocks].
  all: rewrite set_nthN_set_nth, nthN_nth;split;[apply nth_set_nth_same;exact room|].
  all: split;[intros j distinct;rewrite !nthN_nth;apply nth_set_nth_other;lia|split;reflexivity].
Qed.
Local Lemma header_lookup_after headers id hd key :
  DslZlib.hd_lookup (DslZlib.hd_update headers id hd) key =
  if key=?id then hd else DslZlib.hd_lookup headers key.
Proof.
  induction headers as [|[i h] rest IH]; cbn [DslZlib.hd_lookup DslZlib.hd_update].
  - now rewrite Z.eqb_sym.
  - destruct (Z.eqb_spec i id) as [->|different];cbn [DslZlib.hd_lookup].
    + rewrite (Z.eqb_sym id key). destruct (key=?id);reflexivity.
    + destruct (Z.eqb_spec i key) as [->|other];[replace (key=?id) with false by (symmetry;now apply Z.eqb_neq);reflexivity|exact IH].
Qed.

Local Lemma buffer_lookup_after buffers id b key :
  DslZlib.ib_lookup (DslZlib.ib_update buffers id b) key =
  if key=?id then b else DslZlib.ib_lookup buffers key.
Proof.
  induction buffers as [|[i x] rest IH]; cbn [DslZlib.ib_lookup DslZlib.ib_update].
  - now rewrite Z.eqb_sym.
  - destruct (Z.eqb_spec i id) as [->|different];cbn [DslZlib.ib_lookup].
    + rewrite (Z.eqb_sym id key). destruct (key=?id);reflexivity.
    + destruct (Z.eqb_spec i key) as [->|other];[replace (key=?id) with false by (symmetry;now apply Z.eqb_neq);reflexivity|exact IH].
Qed.

Lemma filed_headers (d : DS) slot hn z st id hd key :
  let t := d_t d in let tx := d_t (file d slot hn z st id hd) in
  let updated := negb (id=?0) && (key=?id) in
  DslZlib.hd_lookup (DslZlibS.zt_heads tx) key =
    (if updated then hd else DslZlib.hd_lookup (DslZlibS.zt_heads t) key) /\
  DslZlib.ib_lookup (DslZlibS.zt_ibufs tx) key =
    (if updated then DslZlib.ib_sync (DslZlib.ib_lookup (DslZlibS.zt_ibufs t) id) hd
     else DslZlib.ib_lookup (DslZlibS.zt_ibufs t) key).
Proof.
  cbv zeta. unfold file,synchronize. destruct (id=?0);[split;reflexivity|].
  split;[apply header_lookup_after|apply buffer_lookup_after].
Qed.
End Filing.
