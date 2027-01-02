(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA ZtGzHdrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require BlkApi BudKeepC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.

Section Model.
Context {rc:runConstT}.
Variables (d:DS) (m:mem) (ps:list Z) (LA LBL:list (aptrA*Z*Z)) (HA:Z->option Z)
          (slot:N) (pv hn:Z) (z:zstrm) (ds:deflate_state).
Let g:=hd_lookup (zt_heads (d_t d)) (ds_gzhead ds).
Hypotheses (rep:LibRepFullA.librepFullAH HA m d ps LA LBL) (small:(slot<16)%N)
  (held:nthN slot (d_h d) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|})
  (pointer:nthN slot ps 0=pv).
Lemma header :
  (ds_gzhead ds<>0 -> In (ds_gzhead ds) (map fst (zt_heads (d_t d)))) /\ BudKeepC.Pdef (d_t d) z ds.
Proof.
  pose proof rep as (_ & (table & slots) & _ & _ & _ & _ & length & _ & _ & zin & _).
  set (e:=nth (N.to_nat slot) (d_h d) h_empty).
  assert (inside:In e (d_h d)) by (apply nth_In; rewrite length; lia).
  assert (stream:h_p e=Some (ZO_def z ds)) by (unfold e;rewrite <-KitFacts.nthN_nth,held;reflexivity).
  pose proof zin as (_ & _ & known & _ & _ & _ & xlen & _ & _ & _ & hdr & _).
  pose proof (known e z ds inside stream) as known_header.
  assert (member:ds_gzhead ds<>0 -> In (ds_gzhead ds) (map fst (zt_heads (d_t d)))).
  { intros nz; destruct known_header as [zero|(member & _)]; congruence || assumption. }
  split; [exact member |].
  pose proof (slots (N.to_nat slot) ltac:(lia)) as live.
  rewrite <-!KitFacts.nthN_nth,held,pointer in live.
  destruct live as (_ & _ & _ & other & _ & (st & ptrs & gh & zs & _) & r4 & legal & sym & rdi).
  destruct zs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ti & tout & _ & typ & _).
  split;[exact (conj r4 (conj legal sym))|]. split;[exact rdi|]. split;[exact ti|]. split;[exact tout|].
  split;[exact typ|]. split;[exact (proj1 (hdr e z ds inside stream))|]. split.
  - intro nz. destruct known_header as [zero|(_ & name & comment)];[contradiction|].
    exact (conj name (conj comment (xlen e z ds inside stream nz))).
  - intro nz.
    destruct (ZtGzHdrA.hd_splitA (zt_heads (d_t d)) (ds_gzhead ds) g (member nz))
      as (pre & h & post & layout & _ & found & _).
    destruct table as (_ & _ & heads & _).
    apply Forall_forall with (x:=(ds_gzhead ds,h)) in heads; [|rewrite layout;apply in_or_app;right;now left].
    destruct heads as (_ & _ & extra & _). rewrite found.
    destruct (GzHeader.gzh_extra h) as [bytes|] eqn:present;[|constructor].
    cbn [ZtRepA.obuf_cellsA] in extra.
    destruct extra as (p & _ & _ & _ & _ & _ & _ & values). exact values.
Qed.

Lemma block oc lvl strategy ds' zr :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk d -> 0<=oc<2^31 ->
  DeflateGz.deflateParams_pm g ds (mkZCall [] oc z) lvl strategy=(ds',zr) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds'.
Proof.
  intros all capacity call.
  destruct (proj2 header) as (ranges & rdi & ti & tout & typ & hdr & nul & bytes).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BlkApi.blk_params_pm g ds z oc lvl strategy ranges rdi ti tout typ capacity hdr nul bytes
    (all slot z ds ltac:(rewrite held;reflexivity))) as after.
  now rewrite call in after.
Qed.
End Model.

Lemma streams {rc:runConstT} (m:mem) (d:DS) ps la lbl :
  LR m d ps la lbl -> BudKeepC.PSd d.
Proof.
  intros [HA represented] i z ds live.
  pose proof represented as (_ & _ & _ & _ & _ & _ & size & _).
  assert (small:(i<16)%N).
  { destruct (N.lt_ge_cases i 16); [assumption|].
    rewrite KitFacts.nthN_nth,nth_overflow in live by lia. discriminate. }
  set (e:=nthN i (d_h d) h_empty).
  assert (listed:In e (d_h d)) by (unfold e;rewrite KitFacts.nthN_nth;apply nth_In;lia).
  pose proof (LibRepA.ll_kindsA _ _ (LibRepFullA.lib_lawsAH_full HA)
    m d ps la lbl e represented listed) as [def _].
  assert (kind:h_kind e=DslZlib.K_DEF) by (apply def; exists z,ds;exact live).
  change (h_p e=Some (ZO_def z ds)) in live.
  assert (held:e={|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=h_n e|})
    by (destruct e;cbn in *;congruence).
  exact (proj2 (header d m ps la lbl HA i (nthN i ps 0) (h_n e) z ds represented small held eq_refl)).
Qed.

Lemma at_memory {rc:runConstT} F R d s m :
  MemInvA LR HP AI F R d s m -> BudKeepC.PSd d.
Proof.
  intros (c & la & lbl & err & _ & _ & _ & _ & _ & _ & lib & _).
  eapply streams; exact lib.
Qed.
