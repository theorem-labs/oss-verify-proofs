(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ObjectNoteA ObjectMessagesA ObjectWordsA SnapshotModelA SA_V6_SUB6_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ObjectModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SnapshotReport.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From Stdlib Require Import Strings.String.
Local Open Scope string_scope.
Local Open Scope list_scope.
Module O := SA_V6_SUB6_walk.
Module MD := SnapshotModelA.
Module T := ObjectMessagesA.
Module N := ObjectNoteA.
Local Open Scope Z_scope.
Definition count stream := N.of_nat (List.length (MD.accepted stream)).
Definition test stream wn wh := ((Z.to_N wn =? count stream)%N && (MD.closed stream =? wh))%bool.
Definition result d i kw wn wh (val : option (list Z)) :=
  match val with
  | None => N.report d (T.unsupported i kw) false
  | Some stream => let ok := test stream wn wh in
    N.report d (T.full i kw wn wh (count stream) (MD.closed stream) (MD.truncated stream) ok) ok
  end.
Definition selected d i kw wn wh := let e := MD.object i d in result d i kw wn wh (MD.value d (h_p e) (h_n e)).
Definition compare d i kw wn wh :=
  let e := MD.object i d in
  if 16 <=? i then N.report d (T.range i) false
  else if h_kind e =? 0 then N.report d (T.dead i) false
  else if negb (DslRunD.kind_matches_u (h_kind e) kw) then N.report d (T.kind i kw (h_kind e)) false
  else selected d i kw wn wh.
Lemma small_kind k kw : 0<=k<=64 -> DslRunD.kind_matches_u k kw=(k=?kw).
Proof. intro K. unfold DslRunD.kind_matches_u;rewrite DslBytes.m32_mod. rewrite (Z.mod_small k);[reflexivity|change (0<=k<4294967296);lia]. Qed.
Lemma short {rc:runConstT} resv d st : d_fe d-d_pc d<14 ->
  DslRunD.vop_checkD psa_so set_so_psa (MD.target resv) 6 d st = N.report d T.short false st.
Proof.
  intros H. refine (eq_trans (ObjectModelAU.v_obj_check_evalSAU resv (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io)
    (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS d st) _). cbv zeta.
  rewrite (proj2 (Z.ltb_lt _ _) H). reflexivity.
Qed.
Lemma long {rc:runConstT} resv d st c : vm_wf d -> mv_pc c=d_pc d -> mv_frame_end c=d_fe d -> 14<=d_fe d-d_pc d ->
  let bs := to_bytes (d_prog d) in
  DslRunD.vop_checkD psa_so set_so_psa (MD.target resv) 6 d st =
  compare (sd_pc d (d_pc d+14)) (O.ob_SA c bs 0) (O.ob_SA c bs 1) (O.wn_SA c bs) (O.wh_SA c bs) st.
Proof.
  intros WF PC FE H bs. pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as chars.
  pose proof (ObjectModelAU.obj_nonshort_model_check resv (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io)
    (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS d st c chars ltac:(lia) PC FE H) as M.
  refine (eq_trans M _). cbv beta zeta. fold bs. unfold compare,selected,result. cbv beta zeta.
  rewrite (proj1 (proj2 (ObjectWordsA.operands c bs ltac:(lia)))).
  rewrite (proj1 (proj2 (proj2 (ObjectWordsA.operands c bs ltac:(lia))))).
  unfold O.ob_SA;rewrite PC,Z.add_0_r.
  rewrite !A_vop_libA.zbyte_at_to_bytesSA by (assumption||lia).
  unfold MD.object; cbn [d_h sd_pc].
  set (i := znth (d_prog d) (d_pc d)).
  set (kw := znth (d_prog d) (d_pc d+1)).
  set (e := nthN (Z.to_N i) (d_h d) h_empty).
  destruct (16<=?i);[reflexivity|]. destruct (h_kind e=?0);[reflexivity|].
  destruct (negb (DslRunD.kind_matches_u (h_kind e) kw));[reflexivity|].
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vop_libA.ser_valSA
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS) with MD.value.
  destruct (MD.value (sd_pc d (d_pc d+14)) (h_p e) (h_n e)) as [stream|];[|reflexivity].
  destruct (SnapshotReport.close DslZlib.Lz stream eq_refl) as (NC & HC & TC).
  cbv zeta. rewrite NC,HC,TC. unfold test,count,MD.closed,MD.truncated,MD.bit,MD.accepted.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_V2_SUB0_walk.ser_hSA.
  unfold N.report, T.full, T.prefix, DslRunD.pass_fail.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpFrame.SA_FNV_PRIME with 1099511628211.
  match goal with |- context [(?wh =? ((Z.lxor ?v ?b * 1099511628211) mod 2^64))] =>
    let hh := constr:((Z.lxor v b * 1099511628211) mod 2^64) in
    rewrite !(Z.eqb_sym wh hh) end. reflexivity.
Qed.
