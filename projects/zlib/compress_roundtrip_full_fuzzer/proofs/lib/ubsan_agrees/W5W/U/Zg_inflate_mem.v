(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5W (                  , the UBSan bridge):        's N4 step (W5N/P/Zg_inflate_mem.v md5                                  over W5R/P/Zg_inflate_mem.v) on W5V/U/Zg_inflate_mem.v md5                                 , by declaration blocks: blocks N4 left as they were keep W5V's text (KReplay records); blocks N4 changed are W5N's, renamed to the U trees and marked [N4->U] (                 r2). *)
(* W5V (                  , the UBSan bridge): copy of                        md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* w5u-carry (       ): U/Zg_inflate_mem.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Prelim Stdio ZHarness.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.F_fwritex.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_updwin.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_inflate_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZProg ZIface InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImage.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.isep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Ltac2 kr_t_Zg_inflate_mem () := "C47Corelib7Program6Basics4flipC46Stdlib5Lists4List8nil_consC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface<arr_get_makeC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List8map_consC46Stdlib5Lists4List:firstn_nilC46Stdlib5Lists4List:firstn_mapI47Corelib4Init9Datatypes4list00C56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3ltbC47Corelib4Init9Datatypes4andbC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface8arr_makeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface7arr_inbC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface7arr_getC56Stdlib6ZArith6BinInt1Z8ltb_specC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z8leb_specK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K47Corelib7Numbers7BinNums8positive02K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega7Formula01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC47Corelib4Init9Datatypes6lengthI47Corelib4Init5Peano2le00C56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2or00K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega5Tauto8GFormula06C46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib5Lists4List<nth_overflowC47Corelib4Init5Logic6eq_symC46Stdlib4Bool4Bool<andb_false_rC56Stdlib6ZArith6BinInt1Z7sub_0_rC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface<arr_len_makeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface7arr_updC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface;arr_get_updC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface;arr_of_listC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface7zlengthC56Stdlib6ZArith6BinInt1Z3addC47Corelib5Lists7ListDef3nthK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega5Tauto8GFormula05K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib4Init9Datatypes3nat00C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith4Znat5Nat2Z6inj_leI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4bool02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview3av8C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Stdio8to_bytesC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC45stdpp9bitvector;definitions7Z_to_bvC47Corelib5Lists7ListDef3mapC46Stdlib5Lists4List:length_mapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview:av8_lengthC47Corelib4Init5Peano2ltC46Stdlib9micromega;ZifyClasses7rew_iffI47Corelib4Init9Datatypes6option00C46Stdlib5Lists4List9nth_errorK47Corelib4Init9Datatypes6option01C47Corelib4Init9Datatypes:option_mapC46Stdlib5Lists4List=nth_error_nthC35stdpp7tactics<f_equal_helpC46Stdlib5Lists4List>nth_error_NoneC47Corelib4Init5Logic9False_indC46Stdlib5Lists4List=nth_error_mapC56Stdlib6ZArith4Znat5Nat2Z2idc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U>Zg_inflate_memDarr_get_of_list_nth'C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview7av8_nthC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview<list_ext_nthC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC46Stdlib5Lists4List6nth_okI47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Arr5u8arrK47Corelib7Numbers7BinNums1Z02I47Corelib5Lists7ListDef6Forall00C47Corelib5Lists7ListDef5skipnC47Corelib4Init3Nat3minC47Corelib4Init3Nat3subC56Stdlib6ZArith6BinInt1Z3minC47Corelib4Init5Logic8iff_reflC56Stdlib6ZArith6BinInt1Z8min_specK46Stdlib9micromega7EnvRing5PExpr04C46Stdlib5Lists4List<length_skipnC47Corelib5Lists7ListDef6firstnC46Stdlib5Lists4List=length_firstnC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface6zskipnC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface7zfirstnC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Arr4u8roC47Corelib4Init3Nat3addC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview?u8arr_sub_bytesC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem8bytes_atC46Stdlib5Lists4List9skipn_mapc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U>Zg_inflate_mem;av8_of_listC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface?arr_len_of_listK47Corelib4Init5Logic3and01C46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC56Stdlib5Arith8PeanoNat3Nat3minC56Stdlib6ZArith4Znat5Nat2Z7inj_minC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4ZL2W8RtImageU9rtu_psegsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview<u8arr_split3K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells4cell05C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3ArrAu8arr_of_rw_cellsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Step8rw_cellsI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells4cell00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec6Prelim7upd_natC47Corelib4Init9Datatypes8list_indC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec6Prelim4zupdC56Stdlib6ZArith6BinInt1Z6ltb_geC46Stdlib5Lists4List9app_assocC46Stdlib5Lists4List:length_appC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec8ZHarness6zstorec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U>Zg_inflate_mem<upd_nat_app'C56Stdlib6ZArith4Znat5Nat2Z8inj_succc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U>Zg_inflate_mem=zstore_split'C46Stdlib5Lists4List<firstn_skipnC56Stdlib5Arith8PeanoNat3Nat5min_lC56Stdlib6ZArith4Znat5Z2Nat2idC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState9ic_outbufC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs:iout_bytesC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIfaceDarr_slice_nat_lengthC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses9and_morphC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defsAiout_bytes_lengthC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3ArrArw_cells_of_u8arrC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview<u8arr_join3kC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5P1P7Z_dview3av8C46Stdlib5Lists4List;firstn_all2C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U<Zg_infl_pure7av8_subC47Corelib7Classes?RelationClasses>eq_equivalenceC47Corelib7Classes?RelationClasses?Equivalence_PERC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes?RelationClasses<eq_ReflexiveC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib7Classes?RelationClasses<eq_SymmetricC47Corelib7Classes?RelationClasses8symmetryC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC47Corelib7Classes9MorphismsNtrans_sym_co_inv_impl_morphismC46Stdlib5Lists4List;skipn_skipnC46Stdlib5Lists4List7skipn_0C46Stdlib5Lists4List9skipn_appC46Stdlib5Lists4List7map_appc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U>Zg_inflate_mem:zstore_at'C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface9arr_sliceI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState5icall00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma arr_get_of_list_nth' : forall l i, 0 <= i -> arr_get (arr_of_list l) i = nth (Z.to_nat i) l 0.
Proof.
  intros l i Hi. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 i 0).
  unfold arr_inb. rewrite arr_len_make, arr_get_make. rewrite Z.sub_0_r.
  destruct (Z.ltb_spec i (0 + zlength l)).
  - destruct (Z.leb_spec 0 i); [|lia]. destruct (Z.ltb_spec i (zlength l)); [|lia]. reflexivity.
  - cbn [andb]. rewrite Bool.andb_false_r. symmetry. apply nth_overflow. unfold zlength in *. lia.
Qed.

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma av8_of_list : forall l, av8 (arr_of_list l) (zlength l) = to_bytes l.
Proof.
  intros l. apply list_ext_nth.
  - rewrite av8_length. unfold to_bytes, zlength. rewrite length_map. lia.
  - intros k Hk. rewrite av8_length in Hk. unfold to_bytes.
    replace k with (Z.to_nat (Z.of_nat k)) by lia. rewrite (av8_nth _ (zlength l) (Z.of_nat k)) by (unfold zlength in *; lia).
    rewrite Nat2Z.id. rewrite arr_get_of_list_nth' by lia. rewrite Nat2Z.id.
    rewrite nth_error_map. destruct (nth_error l k) as [v|] eqn:E.
    + cbn [option_map]. f_equal. f_equal. exact (nth_error_nth l k 0 E).
    + exfalso. apply nth_error_None in E. unfold zlength in Hk. lia.
Qed.

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma iin_of_comprG : forall m C (comprc : list Z) ti ain,
  u8arr usegs m C (to_bytes comprc) -> Forall (fun c => 0 <= c < 256) comprc -> 0 <= ti -> 0 <= ain -> ti + ain <= zlength comprc ->
  u8ro usegs m (C + ti) (av8 (arr_of_list (zfirstn ain (zskipn ti comprc))) (arr_len (arr_of_list (zfirstn ain (zskipn ti comprc)))))
  /\ zlength (zfirstn ain (zskipn ti comprc)) = ain.
Proof.
  intros m C comprc ti ain H HB Hti Hain Hle. unfold zlength in Hle.
  assert (LEN : zlength (zfirstn ain (zskipn ti comprc)) = ain).
  { unfold zlength, zfirstn, zskipn. rewrite length_firstn, length_skipn. lia. }
  split; [|exact LEN].
  pose proof (u8arr_sub_bytes m C _ (Z.to_nat ti) (Z.to_nat ain) H ltac:(unfold to_bytes; rewrite length_map; lia)) as HB'.
  replace (Z.of_nat (Z.to_nat ti)) with ti in HB' by lia.
  rewrite arr_len_of_list. rewrite av8_of_list.
  unfold u8ro, to_bytes, zfirstn, zskipn. rewrite <- firstn_map, <- skipn_map. exact HB'.
Qed.

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma uncompr_splitG : forall m U (uc : list Z) no aout,
  u8arr usegs m U (to_bytes uc) -> 0 <= no -> 0 <= aout -> no + aout <= zlength uc ->
  let bs := to_bytes uc in
  let rest0 := firstn (Z.to_nat aout) (skipn (Z.to_nat no) bs) in
  length rest0 = Z.to_nat aout
  /\ u8arr usegs m U (firstn (Z.to_nat no) bs)
  /\ u8arr usegs m (U + no) rest0
  /\ u8arr usegs m (U + no + aout) (skipn (Z.to_nat no + Z.to_nat aout) bs).
Proof.
  intros m U uc no aout H Hno Hao Hle. cbv zeta. unfold zlength in Hle.
  assert (LB : length (to_bytes uc) = length uc) by (unfold to_bytes; apply length_map).
  destruct (u8arr_split3 m U _ (Z.to_nat no) (Z.to_nat aout) H ltac:(lia)) as (H1 & H2 & H3).
  replace (Z.of_nat (Z.to_nat no)) with no in H2, H3 by lia. replace (Z.of_nat (Z.to_nat aout)) with aout in H3 by lia.
  split; [rewrite length_firstn, length_skipn; lia|]. split; [exact H1|]. split; [|exact H3].
  apply (u8arr_of_rw_cells usegs m _ (Z.to_nat aout)). exact H2.
Qed.

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma upd_nat_app' : forall (pre post : list Z) x b, upd_nat (pre ++ x :: post) (length pre) b = pre ++ b :: post.
Proof. induction pre as [|a pre IH]; intros post x b; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma zstore_split' : forall (bs pre post : list Z), (length bs <= length post)%nat ->
  zstore (pre ++ post) (Z.of_nat (length pre)) bs = pre ++ bs ++ skipn (length bs) post.
Proof.
  induction bs as [|b bs IH]; intros pre post HL; cbn; [reflexivity|].
  destruct post as [|x post]; [cbn in HL; lia|]. cbn in HL.
  unfold zupd. replace (Z.of_nat (length pre) <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  rewrite Nat2Z.id, upd_nat_app'.
  replace (pre ++ b :: post) with ((pre ++ [b]) ++ post) by (rewrite <- app_assoc; reflexivity).
  replace (Z.of_nat (length pre) + 1) with (Z.of_nat (length (pre ++ [b]))) by (rewrite length_app; cbn; lia).
  rewrite IH by lia. rewrite <- app_assoc. reflexivity.
Qed.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma zstore_at' : forall out o bs, 0 <= o -> (Z.to_nat o + length bs <= length out)%nat ->
  zstore out o bs = firstn (Z.to_nat o) out ++ bs ++ skipn (length bs) (skipn (Z.to_nat o) out).
Proof.
  intros out o bs Ho HL.
  pose proof (zstore_split' bs (firstn (Z.to_nat o) out) (skipn (Z.to_nat o) out) ltac:(rewrite length_skipn; lia)) as E.
  rewrite firstn_skipn, length_firstn, Nat.min_l, Z2Nat.id in E by lia. exact E.
Qed.

#[local] Transparent iout_bytes.

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma uncompr_joinG : forall m U (uc : list Z) no aout c put,
  0 <= no -> 0 <= put <= aout -> no + aout <= zlength uc -> put <= arr_len (ic_outbuf c) ->
  let bs := to_bytes uc in
  let rest0 := firstn (Z.to_nat aout) (skipn (Z.to_nat no) bs) in
  u8arr usegs m U (firstn (Z.to_nat no) bs) ->
  u8arr usegs m (U + no) (iout_bytes rest0 c put) ->
  u8arr usegs m (U + no + aout) (skipn (Z.to_nat no + Z.to_nat aout) bs) ->
  u8arr usegs m U (to_bytes (zstore uc no (arr_slice (ic_outbuf c) 0 put))).
Proof.
  intros m U uc no aout c put Hno Hput Hle Hob. cbv zeta. intros H1 H2 H3. unfold zlength in Hle.
  assert (LB : length (to_bytes uc) = length uc) by (unfold to_bytes; apply length_map).
  assert (L1 : length (firstn (Z.to_nat no) (to_bytes uc)) = Z.to_nat no) by (rewrite length_firstn; lia).
  assert (LR : length (firstn (Z.to_nat aout) (skipn (Z.to_nat no) (to_bytes uc))) = Z.to_nat aout) by (rewrite length_firstn, length_skipn; lia).
  assert (LSL : length (arr_slice (ic_outbuf c) 0 put) = Z.to_nat put) by (unfold arr_slice; apply arr_slice_nat_length).
  pose proof (iout_bytes_length _ c put ltac:(rewrite LR; lia)) as LO. rewrite LR in LO.
  apply rw_cells_of_u8arr in H2. rewrite LO in H2.
  pose proof (u8arr_join3k m U _ _ _ (Z.to_nat no) (Z.to_nat aout) L1 H1 ltac:(replace (Z.of_nat (Z.to_nat no)) with no by lia; exact H2)
                ltac:(replace (Z.of_nat (Z.to_nat no)) with no by lia; replace (Z.of_nat (Z.to_nat aout)) with aout by lia; exact H3)) as HJ.
  rewrite zstore_at' by (rewrite ?LSL; lia).
  unfold to_bytes at 1. rewrite !map_app, <- firstn_map, <- !skipn_map. fold (to_bytes uc). rewrite LSL.
  match type of HJ with u8arr _ _ _ ?l => replace (firstn (Z.to_nat no) (to_bytes uc) ++ map (Z_to_bv 8) (arr_slice (ic_outbuf c) 0 put) ++ skipn (Z.to_nat put) (skipn (Z.to_nat no) (to_bytes uc))) with l; [exact HJ|] end.
  f_equal. unfold iout_bytes. rewrite <- app_assoc. f_equal.
  - rewrite <- (av8_sub (ic_outbuf c) put 0 put) by lia. change (Z.to_nat 0) with 0%nat. cbn [skipn]. rewrite firstn_all2 by (rewrite av8_length; lia). reflexivity.
  - rewrite <- (firstn_skipn (Z.to_nat aout) (skipn (Z.to_nat no) (to_bytes uc))) at 2.
    rewrite skipn_app. rewrite length_firstn, length_skipn.
    replace (Z.to_nat put - Nat.min (Z.to_nat aout) (length (to_bytes uc) - Z.to_nat no))%nat with 0%nat by lia. rewrite skipn_O.
    rewrite skipn_skipn. f_equal. f_equal. lia.
Qed.
