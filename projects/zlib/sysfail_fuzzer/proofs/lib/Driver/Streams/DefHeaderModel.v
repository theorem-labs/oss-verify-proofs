(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A08_stages.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A08_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Tail:=SU_A08_stages.HT8.
#[local] Abbreviation DS:=(dstate AsanCtrl.aptr zt zobj).
Record ready := Ready {index:N; original:Z; stream:zstrm; state:deflate_state; did_rewind:bool}.
Definition rewound (r:ready) := Z.b2z (did_rewind r).
Lemma rewound_range r : 0<=rewound r<=1.
Proof. unfold rewound;destruct (did_rewind r);cbn;lia. Qed.
Definition rewind hn := (negb (Z.land hn DEF_USED =? 0) && (15 <? WB_OF hn))%bool.
Definition number (p:ready) :=
 if rewind (original p) then Z.land (original p) (-257) else original p.
Lemma number_ready p : Z.land (number p) DEF_USED=0 \/ WB_OF (number p)<=15.
Proof.
 unfold number. destruct (rewind (original p)) eqn:test.
 - left. exact (SU_A08_proof.land_m257_used8SU (original p)).
 - unfold rewind in test. apply andb_false_iff in test. destruct test as [unused|small].
   + left. apply negb_false_iff in unused. apply Z.eqb_eq in unused. exact unused.
   + right. apply Z.ltb_ge in small. exact small.
Qed.
Lemma rewind_bit hn : 0<=hn -> rewind hn=(negb (Z.land hn 256 =? 0) && negb (Z.land hn 240 <? 80))%bool.
Proof. apply SU_A08_proof.hn_test8SU. Qed.
Definition resolve (which:option defh)(d:DS):option ready*DS :=
 match which with
 | None=>(None,d)
 | Some (i,hn,z,st)=>
   if rewind hn then
    let '(ds,zr):=Api14.deflateReset14_m st (mkZCall [] 0 z) in
    let ok:=zr_rc zr=?0 in
    let num:=if ok then Z.land hn (-257) else hn in
    (if ok then Some(Ready i hn (zr_strm zr) ds true) else None,
     B.hs13 d i (zr_strm zr) ds num)
   else (Some(Ready i hn z st false),d)
 end.
Section Model.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Import ZArmsGen.
  Local Open Scope dmd_scope.
  #[local] Abbreviation dm := (ModelA.amallocD RESV).
  #[local] Abbreviation MDA := (MD PStateA AsanCtrl.aptr zt zobj).
  Definition after_want (w : option defh) : MDA Z :=
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, ds) =>
        pre <- (if (negb (Z.land hn DEF_USED =? 0) && (15 <? WB_OF hn))%bool then
                  let '(dsr, zr) := Api14.deflateReset14_m ds (mkZCall [] 0 z) in
                  let z' := zr_strm zr in
                  if zr_rc zr =? Z_OK then
                    let hn' := Z.land hn (Z.lnot DEF_USED) in
                    hstore slot K_DEF (ZO_def z' dsr) hn' ;;; ret (Some (dsr, z', hn', 1))
                  else hstore slot K_DEF (ZO_def z' dsr) hn ;;; ret None
                else ret (Some (ds, z, hn, 0))) ;;
        match pre with
        | None => ret DSL_SKIP
        | Some (ds1, z1, hn1, rewound) =>
            Tail.hdr_tail8 dm psa_so set_so_psa slot hn ds1 z1 hn1 rewound
        end
    end.
  Lemma split :
    op_def_header dm ModelA.afreeD psa_so set_so_psa =
    (w <- want_def dm ModelA.afreeD psa_so set_so_psa ;; after_want w).
  Proof. reflexivity. Qed.
  Definition after_prepare (r:option ready):MDA Z :=
    match r with None=>ret DSL_SKIP |Some r=>Tail.hdr_tail8 dm psa_so set_so_psa (index r) (original r) (state r) (stream r) (number r) (rewound r) end.
  Lemma resumed w d s : after_want w d s = let '(r,dx):=resolve w d in after_prepare r dx s.
  Proof.
    destruct w as [[[[i hn] z] st]|];[|reflexivity]. unfold after_want,resolve,rewind.
    destruct (negb (Z.land hn DEF_USED =? 0) && (15 <? WB_OF hn))%bool eqn:test.
    2: { cbn [after_prepare number original index state stream rewound]; unfold number,rewind; cbn [original]; rewrite test;reflexivity. }
    destruct (Api14.deflateReset14_m st (mkZCall [] 0 z)) as [ds zr]. unfold Z_OK.
    destruct (zr_rc zr=?0);[|reflexivity].
    cbn [after_prepare original index state stream rewound]. unfold number,rewind;cbn [original];rewrite test;reflexivity.
  Qed.
End Model.
