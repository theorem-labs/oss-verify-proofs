(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdOpsM GzipBufferedUngetc ZHooksS GzErrorS GzGrowS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
Local Open Scope Z_scope.

Definition positioned g :=
  gz_mode g=GZ_READ /\ gz_again g=0 /\ gz_skip g=0 /\ 0<gz_size g /\ (gz_how g<>LOOK \/ 0<gz_have g).

Definition unchanged ch g :=
  ch<0 \/ (gz_have g=2*gz_size g /\ gz_err g<>0 /\ gz_err g<>(-5)).

Lemma initialized g : GzipBufferedUngetc.initialized g -> positioned g.
Proof. unfold GzipBufferedUngetc.initialized,positioned;tauto. Qed.

Theorem reject message clear look decompress {G} (hooks:ZHooksS.gzhooks G) sf ff ch g s :
  positioned g -> unchanged ch g ->
  GzRdOpsM.gzungetc_m message clear look decompress hooks sf ff ch g s=Prog.MRet ((-1,g),s).
Proof.
  intros (mode & again & skip & size & [how|have]) failure.
  all: assert (hold:(gz_how g =? LOOK) && (gz_have g =? 0)=false)
    by first [rewrite (proj2 (Z.eqb_neq _ _) how);reflexivity|
        rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)),Bool.andb_false_r;reflexivity].
  all: unfold GzRdOpsM.gzungetc_m;rewrite mode,Z.eqb_refl,hold;
    cbn [negb ZIface.sbind ZIface.sret Prog.mbind fst snd];
    rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia)),Bool.andb_false_r;
    unfold GzRdOpsM.gz_again_clear;rewrite again,Z.eqb_refl;
    cbn [negb ZIface.sbind ZIface.sret Prog.mbind fst snd];rewrite skip,Z.eqb_refl;
    cbn [negb ZIface.sbind ZIface.sret Prog.mbind fst snd].
  all: destruct (Z.ltb_spec ch 0) as [negative|nonnegative];[reflexivity|];
    destruct failure as [negative|(full & err & buf)];[lia|];
    rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)),full,Z.eqb_refl;
    unfold GzReadM.gz_serious;change ZIface.Z_OK with 0;change ZIface.Z_BUF_ERROR with (-5);
    now rewrite (proj2 (Z.eqb_neq _ _) err),(proj2 (Z.eqb_neq _ _) buf).
Qed.

Lemma lifted {St} (alloc:Z->Monad.M St (option AsanCtrl.aptr)) free message clear look decompress sf ff ch g d (s:St) :
  positioned g -> unchanged ch g ->
  ZHooksS.zliftS alloc free ZHooksD.G0 (fun hk=>GzRdOpsM.gzungetc_m message clear look decompress hk sf ff ch g) d s=
  Monad.mret ((-1,g),d) s.
Proof.
  intros ready fails. rewrite (ZliftSKitP.zliftS_gs0 alloc free _ _ _ d),reject by assumption.
  change (Monad.mret ((-1,g),ZliftSKitP.zexit (ZHooksS.gs0 d) d) s=Monad.mret ((-1,g),d) s).
  now rewrite ZliftSKitP.zexit_gs0.
Qed.

Theorem diagnostic message clear look decompress {G} (hooks:ZHooksS.gzhooks G) sf ff ch g s :
  positioned g -> 0<=ch -> gz_have g=2*gz_size g -> (gz_err g=0 \/ gz_err g=(-5)) ->
  GzRdOpsM.gzungetc_m message clear look decompress hooks sf ff ch g s=
    ZIface.sbind (clear G hooks g ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room)) (fun h=>ZIface.sret (-1,h)) s.
Proof.
  intros (mode & again & skip & size & _) positive full prior.
  assert (have:gz_have g<>0) by lia.
  unfold GzRdOpsM.gzungetc_m. rewrite mode,Z.eqb_refl,(proj2 (Z.eqb_neq (gz_have g) 0) have),Bool.andb_false_r.
  cbn [negb ZIface.sbind ZIface.sret Prog.mbind fst snd].
  rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia)),Bool.andb_false_r.
  unfold GzRdOpsM.gz_again_clear;rewrite again,Z.eqb_refl;cbn [negb ZIface.sbind ZIface.sret Prog.mbind fst snd].
  rewrite skip,Z.eqb_refl;cbn [negb ZIface.sbind ZIface.sret Prog.mbind fst snd].
  rewrite (proj2 (Z.ltb_ge ch 0) positive),(proj2 (Z.eqb_neq (gz_have g) 0) have),full,Z.eqb_refl.
  unfold GzReadM.gz_serious;destruct prior as [zero|buffer];rewrite ?zero,?buffer;reflexivity.
Qed.

Corollary diagnostic_result message look decompress {G} (hooks:ZHooksS.gzhooks G) sf ff ch g s val g' s' :
  positioned g -> 0<=ch -> gz_have g=2*gz_size g -> (gz_err g=0 \/ gz_err g=(-5)) ->
  GzRdOpsM.gzungetc_m message (@GzErrorS.gz_error_h) look decompress hooks sf ff ch g s=Prog.MRet ((val,g'),s') ->
  val=(-1) /\ exists allocated, g'=gz_error_m g ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) allocated.
Proof.
  intros ready positive full normal trace. rewrite diagnostic in trace by assumption.
  apply GzGrowS_proof.sbind_inv in trace as (h & state & err & done).
  apply GzGrowS_proof.sret_inv in done as [result _]. injection result as -> ->. split;[reflexivity|].
  unfold GzErrorS.gz_error_h in err. apply GzGrowS_proof.sbind_inv in err as (u & st & free & alloc).
  cbn [ZIface.Z_DATA_ERROR Z_MEM_ERROR Z.eqb] in alloc.
  apply GzGrowS_proof.sbind_inv in alloc as (granted & final & malloc & answer).
  apply GzGrowS_proof.sret_inv in answer as [shape _]. eexists;exact shape.
Qed.
