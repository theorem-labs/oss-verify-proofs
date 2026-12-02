(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import ListNotations.
Local Open Scope Z_scope.

 
Definition terminal g : Prop :=
  gz_again g=0 /\ gz_skip g=0 /\ gz_have g=0 /\ gz_eof g<>0 /\ gz_avail_in g=0 /\
  (gz_how g<>GZIP \/ gz_err g<>ZIface.Z_OK).

Definition ordinary_eof g : Prop :=
  gz_have g=0 /\ gz_eof g<>0 /\ gz_avail_in g=0 /\ (gz_how g<>GZIP \/ gz_err g<>ZIface.Z_OK).

Lemma ordinary_eof_dec g : {ordinary_eof g} + {~ordinary_eof g}.
Proof.
  unfold ordinary_eof. destruct (Z.eq_dec (gz_have g) 0), (Z.eq_dec (gz_eof g) 0),
    (Z.eq_dec (gz_avail_in g) 0), (Z.eq_dec (gz_how g) GZIP), (Z.eq_dec (gz_err g) ZIface.Z_OK); tauto.
Defined.

Lemma read_without_skip message fail look decomp {G} (hk:ZHooksS.gzhooks G) f sf ff n g gs :
  0<n -> gz_skip g=0 -> ordinary_eof g ->
  GzReadM.gz_read_m message fail look decomp hk f sf ff n g gs=Prog.MRet (([],gz_set_past 1 g),gs).
Proof.
  intros positive skip (have & eof & avail & ordinary).
  assert (end_ok:((gz_how g =? GZIP) && (gz_err g =? ZIface.Z_OK))%bool=false).
  { destruct ordinary as [how|err];[now rewrite (proj2 (Z.eqb_neq _ _) how)|
      rewrite (proj2 (Z.eqb_neq _ _) err);apply Bool.andb_false_r]. }
  assert (length_test:(n =? 0)=false) by (apply Z.eqb_neq;lia).
  assert (eof_test:(gz_eof g =? 0)=false) by (apply Z.eqb_neq;exact eof).
  assert (loop_ret:GzReadM.gz_read_loop message fail look decomp hk f ff n [] g gs =
    Prog.MRet (([],g),gs)).
  { destruct f;[reflexivity|]. cbn [GzReadM.gz_read_loop].
    rewrite have,eof_test,avail,Z.eqb_refl,end_ok. reflexivity. }
  unfold GzReadM.gz_read_m. rewrite length_test,skip,Z.eqb_refl.
  cbn [ZIface.sbind ZIface.sret Prog.mbind fst snd]. change (0 =? -1) with false.
  unfold ZIface.sbind. rewrite loop_ret. cbn [Prog.mbind fst snd length Z.of_nat].
  rewrite Z.sub_0_r,length_test,eof_test. reflexivity.
Qed.

Theorem read message fail look decomp {G} (hk:ZHooksS.gzhooks G) f sf ff n g gs :
  0<n -> terminal g ->
  GzReadM.gz_read_m message fail look decomp hk f sf ff n g gs=Prog.MRet (([],gz_set_past 1 g),gs).
Proof. intros positive (_ & skip & ended). now apply read_without_skip. Qed.

 
Definition at_end g :=
  gz_again g=0 /\ gz_have g=0 /\ gz_eof g<>0 /\ gz_avail_in g=0 /\
  (gz_how g<>GZIP \/ gz_err g<>ZIface.Z_OK).

Lemma terminal_end g : terminal g -> at_end g.
Proof. unfold terminal,at_end;tauto. Qed.

Definition after_skip g := gz_set_past 1 (gz_set_skip 0 g).

Lemma after_skip_rhinv g : GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (after_skip g).
Proof.
  intros (mode & how & buffers & have & next & avail & input & _ & again & eof & _ & rest).
  do 7 (split;[assumption|]). split;[exact (Z.le_refl 0)|]. do 2 (split;[assumption|]).
  split;[now right|exact rest].
Qed.

Theorem read_at_ordinary_eof message fail look decomp {G} (hk:ZHooksS.gzhooks G) f sf ff n g gs :
  0<n -> (0<sf)%nat -> ordinary_eof g ->
  GzReadM.gz_read_m message fail look decomp hk f sf ff n g gs=Prog.MRet (([],after_skip g),gs).
Proof.
  intros positive enough (have & eof & avail & ordinary).
  destruct (Z.eq_dec (gz_skip g) 0) as [none|pending].
  - assert (same:gz_set_skip 0 g=g) by (rewrite <-none;destruct g;reflexivity).
    unfold after_skip. rewrite same. apply read_without_skip;[exact positive|exact none|unfold ordinary_eof;tauto].
  - destruct sf as [|sf];[lia|].
    assert (skip_flag:(gz_skip g =? 0)=false) by (now apply Z.eqb_neq).
    assert (eof_flag:(gz_eof g =? 0)=false) by (now apply Z.eqb_neq).
    assert (len_flag:(n =? 0)=false) by (apply Z.eqb_neq;lia).
    assert (plain:((gz_how g =? GZIP) && (gz_err g =? ZIface.Z_OK))%bool=false).
    { destruct ordinary as [how|err];[now rewrite (proj2 (Z.eqb_neq _ _) how)|
        rewrite (proj2 (Z.eqb_neq _ _) err);apply Bool.andb_false_r]. }
    assert (skipped:GzReadM.gz_skip_m message fail look decomp hk (S sf) ff g gs =
        Prog.MRet ((0,after_skip g),gs)).
    { cbn [GzReadM.gz_skip_m GzReadM.gz_skip_loop]. rewrite have,eof_flag,avail,Z.eqb_refl,plain. reflexivity. }
    assert (loop_ret:GzReadM.gz_read_loop message fail look decomp hk f ff n [] (after_skip g) gs =
        Prog.MRet (([],after_skip g),gs)).
    { destruct f;[reflexivity|]. cbn [GzReadM.gz_read_loop].
      change (gz_have (after_skip g)) with (gz_have g). change (gz_eof (after_skip g)) with (gz_eof g).
      change (gz_avail_in (after_skip g)) with (gz_avail_in g).
      change (gz_how (after_skip g)) with (gz_how g). change (gz_err (after_skip g)) with (gz_err g).
      rewrite have,eof_flag,avail,Z.eqb_refl,plain. reflexivity. }
    unfold GzReadM.gz_read_m. rewrite len_flag,skip_flag. unfold ZIface.sbind. rewrite skipped.
    cbn [Prog.mbind fst snd]. change (0 =? -1) with false. cbn [fst snd]. rewrite loop_ret.
    cbn [Prog.mbind fst snd length Z.of_nat]. change (gz_eof (after_skip g)) with (gz_eof g).
    rewrite Z.sub_0_r,len_flag,eof_flag. reflexivity.
Qed.

Theorem read_at_end message fail look decomp {G} (hk:ZHooksS.gzhooks G) f sf ff n g gs :
  0<n -> (0<sf)%nat -> at_end g ->
  GzReadM.gz_read_m message fail look decomp hk f sf ff n g gs=Prog.MRet (([],after_skip g),gs).
Proof. intros positive enough [_ ended]. now apply read_at_ordinary_eof. Qed.
