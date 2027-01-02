(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Export PropExec MState Mem Cells Exec Step Frame Arr Image.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StepFast.
From Ltac2 Require Ltac2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Tac () := "C47Corelib7Classes9Morphisms6ProperC47Corelib7Classes?RelationClasses9ReflexiveC47Corelib7Program6Basics4flipC47Corelib7Classes9MorphismsGrewrite_relation_eq_domC47Corelib7Classes9Morphisms:forall_defC47Corelib7Classes9MorphismsKrespectful_per_obligation_1C46Stdlib5Lists4List8nil_consC47Corelib4Init5Logic6eq_indc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5ib_okc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac7chk_litC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4prod00k99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4ibnd01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4ib_lC56Stdlib6ZArith6BinInt1Z3addc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac9opt_holdsc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4ib_hc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4ib_Lc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4ib_Uc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5ib_PQC47Corelib4Init9Datatypes3orbI47Corelib4Init5Logic2or00C46Stdlib4Bool4Bool<orb_true_iffc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac7opt_lebc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac7opt_gebC56Stdlib6ZArith6BinInt1Z3lebC47Corelib4Init9Datatypes4andbK47Corelib4Init9Datatypes6option01C56Stdlib6ZArith6BinInt1Z6leb_leK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive02K46Stdlib9micromega7EnvRing5PExpr03K47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC47Corelib4Init5Logic9False_indI47Corelib4Init5Logic3and00C46Stdlib4Bool4Bool=andb_true_iffI47Corelib4Init5Logic2eq00K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula08I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib7Numbers7BinNums1Z00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01i99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4ibnd00I47Corelib4Init5Logic4True00K47Corelib4Init9Datatypes4bool02I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac6chk_sbK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega3Op201c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac<chk_sb_soundK46Stdlib9micromega7EnvRing5PExpr01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac6ibs_okc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac8chks_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame=disjoint_fromc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac=chk_lit_soundK47Corelib4Init5Logic3and01C47Corelib4Init9Datatypes8list_indK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3ivlc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac7chks_sbc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac=chks_sb_soundC56Stdlib6ZArith6BinInt1Z7add_0_rK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac9store_ctxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>rw_cells_frameI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac=chk_sb0_soundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>ro_cells_frameC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3MemDbytes_at_write_otherC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr5u8arrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr;u8arr_frameC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr6u32arrC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr<u32arr_frameC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr6u64arrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr<u64arr_frameC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr4u8roC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr:u8ro_frameC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame9stk_writeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoK47Corelib4Init5Logic2ex01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac8call_ctxc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac>chks_lit_soundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5FrameBbytes_at_transportI47Corelib4Init5Logic2ex00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac>chks_sb0_soundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5FrameBrw_cells_transportC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5FrameBro_cells_transportC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr?u8arr_transportC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr@u32arr_transportC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr@u64arr_transportC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr>u8ro_transportC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame6insideC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;munch_writeC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareI47Corelib4Init9Datatypes:comparison00K46Stdlib9micromega7EnvRing5PExpr07c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac6wds_okc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5wd_okc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac;chk_inside1c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac:chk_insidek99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5wdesc01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4wd_lc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4wd_hc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5wd_loc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5wd_hiK46Stdlib9micromega5Tauto8GFormula05K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02i99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5wdesc00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac@chk_inside_soundc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zsepc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zinsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step5zsizeC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes9Morphisms@subrelation_reflC47Corelib7Program6Basics4implC47Corelib7Classes9Morphisms5flip2C47Corelib7Classes9MorphismsFsubrelation_respectfulC47Corelib7Classes9MorphismsBsubrelation_properC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC57Corelib7BinNums6PosDef3Pos3addC56Stdlib6ZArith6BinInt1Z7pos_subC46Stdlib;setoid_ring>Algebra_syntax8equalityC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib7Classes?RelationClasses<eq_SymmetricC47Corelib7Classes?RelationClasses8symmetryC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC56Stdlib6ZArith6BinInt1ZAProper_instance_0C47Corelib7Classes>Morphisms_Prop?or_iff_morphismC47Corelib7Classes>Morphisms_PropIiff_iff_iff_impl_morphismC47Corelib7Classes9MorphismsFreflexive_proper_proxyC46Stdlib;setoid_ring6Ncring;eq_notationC46Stdlib;setoid_ring6Ncring>ring_plus_compC47Corelib4Init5Logic3iffC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3oppC46Stdlib;setoid_ring>Ncring_initial4ZopsC46Stdlib;setoid_ring>Ncring_initial2ZrC47Corelib7Classes9MorphismsIiff_flip_impl_subrelationC47Corelib7Classes?RelationClasses=iff_Reflexivec99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zdisC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes9Morphisms@reflexive_properc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac7sum_natc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac;mk_CB_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cells_wfC47Corelib5Lists7ListDef6firstnC47Corelib5Lists7ListDef5skipnC47Corelib4Init3Nat3minC56Stdlib6ZArith6BinInt1Z3minC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC47Corelib4Init3Nat3addC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z8min_specC46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib5Lists4List=length_firstnC47Corelib4Init5Logic8eq_ind_rC47Corelib4Init3Nat3subC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z8max_specK46Stdlib9micromega7EnvRing5PExpr04C46Stdlib5Lists4List<length_skipnC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelI47Corelib4Init9Datatypes3nat00C56Stdlib5Arith8PeanoNat3Nat3minC56Stdlib6ZArith4Znat5Nat2Z7inj_minC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells;cells_bytesC47Corelib4Init9Datatypes3appC46Stdlib5Lists4List<firstn_skipnC46Stdlib9micromega;ZifyClasses5mkappC56Stdlib6ZArith4Znat5Nat2Z8inj_succC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cells_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem5wr_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells<cells_wf_appK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells7cell_wfc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac>mk_CB_cells_wfC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells?cells_bytes_appc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacAmk_CB_cells_bytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells>cells_size_appc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac@mk_CB_cells_sizeI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5CellsBcells_bytes_lengthc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac>rw_cells_mergeC46Stdlib5Lists4List9app_nil_r".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Ltac is_concrete_map R ::=
  lazymatch R with
  | TNode _ _ _ => idtac
  | TEmpty => idtac
  | mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => idtac
  end.
Ltac map_cbv_get ::=
  let g := lazymatch goal with |- ?g => g end in
  let g' := eval cbv beta iota delta [tget mkR] in g in set_concl g'.
Ltac map_cbv_set ::=
  let g := lazymatch goal with |- ?g => g end in
  let g' := eval cbv beta iota delta [tset mkR] in g in set_concl g'.

Ltac solve_load_image :=
  match goal with
  | |- context [ov_read_bytes ?segs ?m ?a ?n] =>
      let E := addr_expr a in
      let Ez := zlit E in
      lazymatch goal with
      | HI : mem_inv segs m |- _ =>
          let obs := eval vm_compute in (image_bytes segs Ez n) in
          lazymatch obs with
          | Some ?bs =>
              let RO := fresh "ROimg" in
              assert (RO : ro_cells segs m Ez [CB n bs])
                by (apply (ro_cells_image segs m Ez bs HI); [vm_compute; reflexivity | lia | cbn; lia]);
              rewrite (ro_cells_read_at segs m Ez [CB n bs] 0%nat (CB n bs) n a RO)
                by (first [cells_cbv; reflexivity | reflexivity | addr_eq_tac]);
              clear RO; load_post
          | None => fail "no readable image bytes at" Ez
          end
      end
  end.
Ltac solve_load ::= first [ solve_load_base | solve_load_image ].

Ltac simpl_arr_sizes := rewrite ?u32s_length, ?u64s_length, ?upd_length in *.

Definition dfact (P : Prop) : Prop := P.

Record ibnd := IB { ib_l : option Z; ib_h : option Z; ib_L : option Z; ib_U : option Z; ib_PQ : option (Z * Z) }.

Definition opt_holds (o : option Z) (P : Z -> Prop) : Prop :=
  match o with Some z => P z | None => True end.

Definition ib_ok (X lo hi : Z) (b : ibnd) : Prop :=
  opt_holds (ib_l b) (fun l => lo = X + l)%Z /\ opt_holds (ib_h b) (fun h => hi = X + h)%Z /\
  opt_holds (ib_L b) (fun L => L <= lo)%Z /\ opt_holds (ib_U b) (fun U => hi <= U)%Z /\
  match ib_PQ b with Some (P, Q) => (hi <= P \/ Q <= lo)%Z | None => True end.

Definition opt_leb (x : Z) (o : option Z) : bool := match o with Some z => Z.leb x z | None => false end.
Definition opt_geb (x : Z) (o : option Z) : bool := match o with Some z => Z.leb z x | None => false end.

Definition chk_lit (b : ibnd) (A s : Z) : bool :=
  orb (orb (opt_leb (A + s) (ib_L b)) (opt_geb A (ib_U b)))
      (match ib_PQ b with Some (P, Q) => andb (Z.leb P A) (Z.leb (A + s) Q) | None => false end).

Definition chk_sb (b : ibnd) (c s : Z) : bool := orb (opt_leb (c + s) (ib_l b)) (opt_geb c (ib_h b)).

Lemma chk_lit_sound : forall X lo hi b A s,
  ib_ok X lo hi b -> chk_lit b A s = true -> (A + s <= lo \/ hi <= A)%Z.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) [] "p'0h02Hch11Hh21Uh31Lh44__x1h54__x2h64__x3h73HPQh81hh92HLh:2HUh;4__p1h<4__x4h=2b1h>2b2h?7__arithh@4__ffhA8__varmaphB5__withC1lhD1AhE2H1hF2H2hG4__x5hH4__x6hI1mhJ1nhK1shL1Pi001PhM2PQhN1Qi011QhO1XhP2_HhQ3_H0hR1bi021bhS1ehT2hihU2lohV1pi031pi041ii054ib_Li065ib_PQi074ib_Ui084ib_hi094ib_li0:1oi0;1xi0<1zp%0p;4p;3p;2p;1p;5p;6p;7p;8p-1R0p10000p4p710p9P0p1000Sp4p710p9P0p1001?R1p4p710p9P0P1p4p7210p9P0P1p4p73110p9P0p1001]p4p7210p9P0p1002Qp4p710p9P0p10038p4p710p9p10040p4p710g004MR0p4p710p8g004ij4[Tg006Bj3ETg007]j20Tg0089R1j1XTg008[R2j2fTg009;j54Tg00:Uj1UTg00;mj22Tg00<Jj26Tg00=gj1KTg00??j1FTg00@Wj1ATg00Aoj1?Tg00CHj2ITg00CeR3j28Tg00D?j2bTg00D_j2:Tg00F:j29Tg00GUj23Tg00H2j2>Tg00HPj2TTg00I2j2`Tg00IRj1LTg00J1j2HTg00JZj2OTg00KFj1_Tg00Kfj3NTg00LFj1^Tg00Lfj2GTg00MDj1]Tg00Mbj1\Tg00N@j1sTg00Nkj2DTg00ONj1RTg00P3j3rTg00PVj1ZTg00Q;j1YTg00Q]j2qTg00R?j2pTg00RYj2oTg00SEj3nTg00Sdj4kTP0j6hTg00TVj2VTg00U5R0j2JTg00UPj2eTg00V1j3QTg00VKj3dTg00W4j4iTg00WRj4jTg00X=j7cTg00Xaj6lTg00YEj7mTg00Yij8aTg00ZMR4f0R5g00ZmR63Qp=1f3R7f2R8'2f1R9'0/85p=;g00[MR:?Q95p=C10781095'8p=51689/J5p=71089/85p=P%A9/65p=WAd:95p=BP:P8P9P5Cip==P8g00[kR;g00\JR<P<g00\jR=P:P9g00]JP5Cjg00^1Fcp=<P9P;P<P<P=P5Elp=SP8P;P<P<P=P9P5Fmp=MP7P;P<P<P=P8P9P5Gap=@1289/05p=gg00^QR;P;f6R;f5R>f4R?P8C[AE789#1P7P8f7R@10;7S00C;[[^K:^D:P5%X:RA1f::RB#Xf?RCf>RDf=REP;P>P?P7P8D4C[P0P@P;P>P?P7D4RF#Uf@RGfARH/25RI'CXC:'6%KF1CCIX8:%FF105GX3:%AF10C5X2:P1PBp-0RI%?FP2P:P:PIP5PHP9P5fBRFC5n2001103000120100101g00_kRJn10110;00021010300373737f8RKP@P;P>P?D4?E78#1P?P7PH10G?C;[P5f9RLPKP@P;P>D4#UfCRM/25,CFXC:'6f:RNPLPKP@P;D4RO#KfDRP/25,CFX8:%FO105MX3:%AO10F5X2:P1PBPI%?OP2P:P:PIP5PPP9P5fEROC5n2001103000120100101PJn10110;00021010300373737P0f;RQPNPLPKP@D4RR#K12O5,CMX8:'6%FR105PX3:%AR10M5X2:P1PBPI%?RP2P:P:PIP5POP9P5fFRRC5n2001103000120100101PJn10110;000210103003737f<RSPQPNPLPKD4?E@;#1PKP@PO10PKC;[P5PEPSPQPNPLD4#KfGRL/25,COX8:'6PDPEPSPQPND4RK#F105LX3:%AK10R5X2:P1PBPI%?KP2P:P:PIP5fHRKP9P5fIRTC5n2001103000120100101PJn10110;000210103003737P0PCPDPEPSPQD4RU#F105KX3:'6%AU10L5X2:P1PBPI%?UP2P:P:PIP5fJRU,05RV9PT9n2001103000120100101PJn10110;0002101030037PGPCPDPEPSD4?EQN#1PSPQPT10KSC;[P5PHPGPCPDPED4#FPVX3:'6PFPHPGPCPDD4RV#A10U5X2:P1PBPI%?VP2P:P:PIP5fLRVP9P5fMRWC5n2001103000120100101PJn10110;0002101030037P0PMPFPHPGPCD4RXfKRY/05X2:'WP1PBPI%?XP2P:P:PIP5PWP9P5fNRXC5n2001103000120100101PJn10110;00021010300PPPMPFPHPGD4?ECD#1PGPCPW10VGC;[P5POPPPMPFPHD410W5X2:'WP1PBPIPRPOPPPMPFD4#?P2P:P:PIP5fPRGP9P5fQRCC5n2001103000120100101PJn10110;00021010300PLPRPOPPPMD4?EFH#1P01I95#1%18RH%19RZ'8[R[%15S01,8Z1I89#1R\[%17S02/8H\\1b95P9n2001000000120000000X>4X=4R\P[^>4^=4R[P512PM/:L19PR'IR]P1PBP4POP2P:P:P4P5139L12LR/35'>n2001103000120100101g00`GR^n10110;00021010300R_P9O3%1]%1_'8P312OP/:K19OL'I#1P1PBP4PRP2P:P:P4P5139K12KLRP/35'>n2001103000120100101P^n10110;00021010300#112ROROfSR_fRR]PRC5P51:OT19RK'I#1P\P[P51:PYRP19KUR[P9O3%1P%1['8P312TKR3/:V#119TY#112UTR[fWRPfVR\PUC5RRP51:[W#1P1P:fZR[,05ROX3:,6512WVR`/:9#112XWRaf[RbP[PXC5Rc]0]9PX1T:5Rd105bX3:'61T:9Re,:a#1P01395#11089[Rf10951389#1Rg[1078Rh\g1`95P9n2001000000120000000XI:XJ:RgPf^I:^J:RfP5fORi,2GRjP7P9O310j7g00`gRkg00aSRl#LRm#LS03,H:Rn1H:mS041H:lS05'B'Bg00b2Rl'O%_kS063NS07%^kS081G:8Rm1G:?S09%]:Ro7=77=9%\:S0:%s:Rpg00b^Rq,D:Rr%RqRs,D:5r:Rt%Zs,D:Ru5<p%Y<R<Pp%ZqRq,D:Rv9<puP<A<ptvRw1Sp;5MpC@C@1qp=R=P5P81p461o58#1dg00cC=n:9CkRxb@bAbBX4:X5:X6:X<:X;I1259Ry/0710?7P8P7P?P;C;[[^4:^5:^6:^<:^;IP5f^S0;/0]RzP>f_R{PCP]P9P?O7b?b0b1PiPXf\10biC;S0<eW0W9X3:P5O1%Y:RbfYR|,05R}X3:'612VYRY/:b#1P4P^P4PIP5g00caR~PJn0110200020000XS4g00d>P6P5EhS0=P~1Vc5b1P`P[P|PWC5eS0>W0W9n10110:00021110<00PDP5O2W0P5O119UV#1P1P:10|5X2:,6519W9#1Pc]0]:PW10[5X2:,6d19Xe#1PgPfP5P7PGP9O3107GQ07Q08A=m7o1G:7?=7o7=9Q0:PpA<purRmP<Pp%Rs,D:Rs=<puRuP<1Sp>A<psrRs5MpC@C@P=Pxb@bAbBX4:X5:X6:X;I1085108718>h[[^4:^5:^6:^;IP5Ag]C{R{P>Q0;P]P9P?O6b?b0b1Q0<eW0W:X2:P5O1fXR]/05X2:,6b19Vb#1Q0>W0W:n10110:00021110<00PNP5O2W0P5O1n200100000021100011000b0b1W0P5O1P1PBP4PLP2P:P:P4P5139T1335'>n2001103000120100101P^n10110;00021010300#1P1PBP1PBPIP5P2P:P:PIP5PPP9P5P]C5n2001103000120100101PJn10110;00021010300P1PBP4P9P2P:P:P4P5139V13Y5'>n2001103000120100101P^n10110;00021010300#1PR]0]7PKP2P:P:P2P:P:PIP5AP]9}n2001103000120100101P2P:P:P4P9139W13`5'>n2001103000120100101#1PYP|P]PVC5]0]7P5AP|9O138X13a9'>#1P01>95#11JHZ[RaQ01,JZ1>89#1RZ[Q02/JH\Z1e95P9n2001000000120000000X>4X=4Pa^>4^=4P513?GRa13j7RjP9O3%1a%1j'JP013>C#112CG/3?#118{zP513@_#1fT/2_/3@#1PgPfP5PNP\P8O310N\PgPfP512]PR]PQP7O310]QQ03#LR]#L,H:Q04,Bn'B/Ol1H:]Q05,Bn'B/OlQ065Nk5NkQ08Q091G:;7=81G:>?=7o7=9Q0:Pp%Rq,D:Rq9<ptP<PpPmP<PpA<pqv9MpuP<AMpwsC@C@C@P=Pxb@bAbBX4:X5:X6:X<:XG:XH:10y>10>9P>P;P@P?C5P7P?P>Q00C;[[[^4:^5:^6:^<:^G:^H:P5PEPDfffgP|P[P9P7PSO9b?bFb1bEb1WFWEP9P5O2n2001000000121000000b0b1W0W7XN:XL:P9P5O2n200110300012110<10<XVBP5O1AQ4^6Q0=P~1VR5b1W0X7Jn10110:00021110300P>P5O2W0P5O1n200100000021100011000b0b1PMPFPG10iMC;eW0W7W:P9P5O2n2001000000121000000W1W9P9P5O2n2001000000121000000W1WQP9P5O2n2001000000121000000W1WPP9P5O2n2001000000121000000W1XK:XD:WMX2AX3AX8AWCP?P7P8P9P5O5n01104000151109108105107106WRXT:XU:XO:o"). Qed.

Lemma chk_sb_sound : forall X lo hi b c s,
  ib_ok X lo hi b -> chk_sb b c s = true -> (X + c + s <= lo \/ hi <= X + c)%Z.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) [] "p'0h02Hch11Uh21hh31Hh41Lh51lh62Hhh72Hlh84__p1h94__x1h:4__x2h;4__x3h<4__x4h=7__arithh>4__ffh?8__varmaph@5__withA4__x5hB2b1hC2b2hD1chE1mhF1nhG1shH2PQhI1XhJ2_HhK3_H0hL3_H1hM1bi001bhN1ehO2hihP2loi011Pi021Qi031ii044ib_Li055ib_PQi064ib_Ui074ib_hi084ib_li091oi0:1pi0;1xi0<1zp;4p;3p;2p;1p;5p;6p;7p;8g004ij4[Tg00dZj3ATg00;mj20Tg0089R0j1VTg008[R1j2hTg009;j53Tg00:Uj1OTg00<Jj24Tg00=gj1DTg00??j1?Tg007]j21Tg00@Wj1:Tg00Aoj19Tg00CHj2STg00CeR2j28Tg00D?j2dTg00D_j2>Tg00F:j2<Tg00HPj2RTg00GUj2PTg00I2j2aTg00IRj1NTg00J1j2ITg00f4j1`Tg00fRj2_Tg00g3j3^Tg00VKj3CTg00JZj2MTg00KFj1]Tg00Kfj3LTg00LFj1\Tg00Lfj2HTg00W4j4BTg00Mbj1uTg00N@j1tTg00ONj1KTg00Nkj2@Tg00PVj1ZTg00P3j3GTg00Q;j1YTg00WRj4JTg00Q]j2sTg00R?j2rTg00RYj2oTg00SEj3nTg00Sdj4lTg004Mj6iTg00TVj2fTg00MDj1jTg00V1j3UTg00U5R3j2eTg00X=j7mTg00Xaj6cTg00YEj7bTg00Yij8qTg00ZMR4f0R5g00ZmR63Up=2f4R7f3R8'0f2R9'1f1R:/15'8p=7g00[MR;?U:5p=5118911:5'8p=;149:/e5p=6119:/85p=p%::/45p=QP;P:g00]JP5CJp=FP:g00[kR<g00\JR=P=g00\jR>P5g00^1Fmp==P:P<P=P=P>P5Ecp=XP9P<P=P=P>P:P5Fbp=WP8P<P=P=P>P9P:P5Gqp=E109:/15p=T1089/1:/85p=g11:5,89p=kg00^QR<P<f6R<f5R?P7P9C[AA89:#2f8R@/08RAP9f7RBP<PAD7[[^G;^D;P5%V;RA1h;;RC#Vf?RDf>REf=RFP<P?P7P8P9D3C[P3PBP<P?P7P8D3RG#Of@RHfARI/05RJ'5X5;'4%DG15DJX2;%?G115HX4;%:G11D5X1;P0PCp-0RJ%9GP1P;P;PJP5PIP:P5fBRGC;n200110:000120101102g00_kRKn10110;00021010:00363636P@PBP<P?P7D3?A89#210G7RLP8PIPHPLD7[P5f9RLP@PBP<P?D3#OfCRM/05,5GX5;'4f:RNPLP@PBP<D3RO#DfDRP/05,5GX2;%?O115MX4;%:O11G5X1;P0PCPJ%9OP1P;P;PJP5PPP:P5fEROC;n200110:000120101102PKn10110;00021010:00363636P3f;RQPNPLP@PBD3RR#D10O5,5MX2;'4%?R115PX4;%:R11M5X1;P0PCPJ%9RP1P;P;PJP5POP:P5fFRRC;n200110:000120101102PKn10110;00021010:003636f<RSPQPNPLP@D3?AB<#210R@R@PBPOPPP@D7[P5PFPSPQPNPLD3#DfGRL/05,5OX2;'4PEPFPSPQPND3R@#?115LX4;%:@11R5X1;P0PCPJ%9@P1P;P;PJP5fHR@P:P5fIRTC;n200110:000120101102PKn10110;00021010:003636P3PDPEPFPSPQD3RU#?115@X4;'4%:U11L5X1;P0PCPJ%9UP1P;P;PJP5fJRU,15RV9pT:n200110:000120101102PKn10110;00021010:0036PHPDPEPFPSD3?AQN#210USRSPQPTP@PSD7[P5PIPHPDPEPFD3#?PVX4;'4PGPIPHPDPED3RV#:11U5X1;P0PCPJ%9VP1P;P;PJP5fLRVP:P5fMRFC;n200110:000120101102PKn10110;00021010:0036P3PMPGPIPHPDD3RSfKRQ/15X1;'QP0PCPJ%9SP1P;P;PJP5PFP:P5fNRSC;n200110:000120101102PKn10110;00021010:00PPPMPGPIPHD3?ADE#210SHRHPDPFPVPHD7[P5POPPPMPGPID311F5X1;'QP0PCPJPRPOPPPMPGD3#9P1P;P;PJP5fPR1P:P5fQRCC;n200110:000120101102PKn10110;00021010:00PLPRPOPPPMD3?AGI#2P31S:5#2%29RI%2:RH'8[RD%25,8H1S9:#2RH[%28/8I\H1d:5P:n2001000000120000000XC4XB4PD^C4^B4P510PM/>TRD1<P@RHP:O3%2D%2H'8P210OP/>U#21<OT#2fTRP/0RR2POfSfRP2D7P510RO/>Q#2P0P;fVROfWR2/05RH'5X5;,4510T@/>:#2fXRD/0URIPTP2POPID7RI]0]7PV1R;5RN10D5RW,52X5;'410UT1R;:RX'>#2P31P:5#2119:[R311:51P9:#2RY[1189\Y1a:5P:n2001000000120000000XE;XF;RYP3^E;^F;R3P510VQRZP8P:O311Z8g00`gRZg00aSR[#NR\#N,I;R]g00b^R^#`,_;1I;\R\5^;1I;[R[5C;5C;g00b2R_'M%]ZR`3L%\ZRaP;P;1H;7RbP91H;?CBP:1H;8RcCB%u;Rd%t;Re%K^Rf,@;Rg%Z^Rh,@;Ri5G;%Kh,@;Rh'F,=e%Y=R=PeP;%Kf,@;Rjg00g\Rk1@;^R^=G;hRlCJ,=eP=AG;^gR^=G;i/Fj,=e1XeB5WeCECE1se>R>P5P91r461o59#2dg00cC=n;:ClRjb>b?b@X9;X:;X;;X<;XA;X8JAT:9710:?,571098RiP7P?PBCg[[^9;^:;^;;^<;^A;^8JP5fZRBf\Rm/0SRn'1P?f[RoPFPSPmP:P7O8b=b0b3fY/0QRpPUPDP2PpD7RpeW0W7X5;P5O1%Y;RDfURq10O5Rr'5X5;'410@L/>D#2P4g00`GP4PJP5g00caRLPKn0110000020000XN4g00d>P6P5EiPL1fI5b3102TR2P@POPqP2D7eR2W0W7n10110900021110<00PGP5O2W0P5O11<RU#2P0P;15qHX2;,451<T:#2PI]0]6PQ15OWX2;,4N1<UX#2PYP3P5P8PVP:O3118VAC;\[9C;]/M_=LZ`PaP;P;%j;RaP9PbCBP:P;PcP7PaCBCBPdPe1Fhg,=eP=PeP;%Zf,@;RfPkPlCJ,=eP=1Xe<1Ff^,=e5WeCECEP>Pjb>b?b@X9;X:;X;;X<;X8J118:10:7,58Ak<7i[[^9;^:;^;;^<;^8JP5ATnFoP?PBPSPmP:P7O7b=b0b3PpeW0W6X2;P5O115PrX2;,4D1<@D#2P2W0W6n10110900021110<00PEP5O2W0P5O1n200100000021100011000b0b310CMRCPGP1fOPCD7eW0WLWKP:P5O2n2001000000121000000W3WJP:P5O2n2001000000121000000W3W6P:P5O2n2001000000121000000W3W7P:P5O2n2001000000121000000W3XG;XD;WHX1AX4AX2AW5P7P8P9P:P5O5n01103000151108107104106105WMXO;XP;XI;o"). Qed.

Lemma chk_sb0_sound : forall X lo hi b s,
  ib_ok X lo hi b -> chk_sb b 0 s = true -> (X + s <= lo \/ hi <= X)%Z.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) [] "h04__x1h14__x2h24__x3h34__x4h41Hh52Hbh62Hch71Xh87__arithh94__ffh:8__varmaph;5__with<1bh=2hih>2loh?1sp;4p;3p;8p;2p;1p;7g004ij4OTg00dZj3NTg00V1j3:Tg00hCj8>Tg00;mj21Tg007]j20Tg00Cej25Tg00KFj1BTg00LFj1@Tg00Lfj2;Tg00MDj1=Tg00W4j47Tg00Mbj1<Tg00N@j1MTg00Nkj24Tg00icj2LTg00P3j36Tg00ONj19Tg00PVj1CTg00Q;j1ATg00Yij8DTg00Q]j2ETg00R?j2FTg00RYj2GTg00SEj3HTg00Sdj4?Tg00WRj4ITg00X=j7JTg00YEj7KTg00[MR0f1R1g00]Jf0R2CIp=3P1g00[kR3g00\JR4P4g00\jR5P2g00^1FJp=2f2R6P3P4P4P5P1P2FKp=8g00^Qf4R7f3R8P6P1COg00ZMR9g00cCR:=N61g00ZmR;3:f6R<f5R=P7P8P:P6P1P2G>11<:R>/16/0=107>'5g00`gR>#B%@>P0P01;07P6%=0C7P11;08C7%<0%M0R>P3P4P4P5g00b^R3,40R=1L0:560R?%93R@,40RA560%C3,40R3'3,2>%9@,40R@/3?,2>58>%A4A60=A/33,2>13@=,2>58>GD1E>5P2P61F9;1G26=:9;dAH0:1C?b9b:b;X00X10X20X30112:R:/11/06108:'51116/081071'5[^00^10^20^30P2P<f7P7f8P1O5b8b4W6W5X?0W<X=0X>0X70o"). Qed.

Fixpoint ibs_ok (X : Z) (W : list ivl) (B : list ibnd) : Prop :=
  match W, B with
  | [], [] => True
  | (lo, hi) :: W', b :: B' => ib_ok X lo hi b /\ ibs_ok X W' B'
  | _, _ => False
  end.

Fixpoint chks_lit (B : list ibnd) (A s : Z) : bool :=
  match B with [] => true | b :: B' => andb (chk_lit b A s) (chks_lit B' A s) end.
Fixpoint chks_sb (B : list ibnd) (c s : Z) : bool :=
  match B with [] => true | b :: B' => andb (chk_sb b c s) (chks_sb B' c s) end.

Lemma chks_lit_sound : forall X W B A s, ibs_ok X W B -> chks_lit B A s = true -> disjoint_from W A s.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) [] "p'0h01Ah11sh21Bh32Hch43Hokh51Wh62B0h71bh82b1h92b2h:1Hh;2H1h<2H2h=2HBh>2Hbh?2IHh@1XhA1ahB2hihC1li001lhD2loi011ii021pi031zp;1p;3p;2p;4p;8p;5g00LFR0j1?Tg00jFj31Tg00k`j37Tg00m<j32Tg00KFj1=Tg00Kfj3:Tg00;mj29Tg007]j24Tg00Cej28Tg00U5R1j25Tg00TVj2FTg00H2j2>Tg00UPj2ETg006Bj3;Tg004ij4<Tg00n_j8DTg010@j4CTg010[j5BTg00V1j3ATg011=j4@Tg00ZMR2f0R3g00Zm3Ap=0g011]R4f1R5;:3p=3g00[MR6P6P5P3C@p=6%?4R7P4g00^QR8#?R9f5R:f3R;f2R<31A7;<5#0R=A2:;<[R>[^16^06]2X57P0P8%=4R?=1:<A2?;<R@\=[^16^06P3f4RA%=8RB71?A7B<5#0RCg00d>P@eR@W3W4X16X06f8RDA:8;<RE71?A:8A;?7<5#0R?P@W3W4X16X06X29X78P5P3O2n10110000020020101100X69g008[P6P6f7R@?1;<P>[^16^06^2913:A=1D<f6RF,3@?2;<\=[^16^06^29[^C7P3f:RG?1;<P>[^16^06^29P0P8f<R016@F/3:;1<f9R>/6D/3@?2;<\=[^16^06P3f;R=16F:/3A;1B19;</4D14@;'8A2F;<'5/F516D@/3F?2;<eX3CW4X16X06f?RC16G>/3D;1EP11>53#0%0<RE%05RB'5[RH%03,5B1><5#0RB[%0;/5E\B1E53P5n2001000000120000000X92X82PH^92^82P3A;FA;R2A7:A;RHP5O3%02%0H'5P1A;@:A#0A7F:A#019F:/4Cf>RH/4F'8f=R2?2F:'5P3A;>@F#0A7>D@#0P1fGR1fBRDfARFP=C<f@=11G19G>fCR1'414DG'8A2FG>'5P@fIfDR@P1P2C<fJ?1121920fFRF'4fER>/42'8A2@20fKPFP>PCP2P0P5P:GDP1PHP2P0P3PAO5CCW=W>P5P3O2n2001000000120000000W<W;P5P3O2n2001000000120000000b3b:160=/3G?2;<eX3?W4X16X06X29X78P5P3O2n10110000020021101100X69W?X57XB6XD6P5P3O2n2001102000121103103XA4P3DBW5X@6o"). Qed.

Lemma chks_sb_sound : forall X W B c s, ibs_ok X W B -> chks_sb B c s = true -> disjoint_from W (X + c) s.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) [] "p'0h01ch11sh21Bh32Hch43Hokh51Wh62B0h71bh82b1h92b2h:1Hh;2H1h<2H2h=2HBh>2Hbh?2IHh@1XhA1ahB2hihC1li001lhD2loi011ii021pi031zp;1p;3p;2p;4p;8p;5g00LFR0j1?Tg00jFj33Tg0136j38Tg00;mj21Tg00m<j32Tg00KFj1<Tg00Kfj3:Tg007]j24Tg00Cej29Tg00U5R1j26Tg00TVj2FTg00H2j2>Tg00UPj2ETg00dZj3;Tg004ij4=Tg00hCj8DTg010@j4CTg010[j5BTg00V1j3ATg011=j4@Tg00ZMR2f0R3g00Zm3Ap=0g011]R4f1R5;:3p=5g00[MR6P6P5P3C@p=7%?4R7P4g00^QR8#?R9f5R:f3R;f2R<33A8;<5#0R=f7R>/1;R?=2:<[[^16^06]2X57P0P8%<4R@=3:<A2@?<\=[^16^06P3f4R?%<8RA73@A8A<5#0RBg00d>RCf6RD/1;=2@<eW3W4X16X06f8REA:8;<RF73@A:8?;?8<5#0RGPCf:RC/1;RH=2@<eW3W4X16X06X29X78P5P3O2n10110000020020101100X69g008[P6P6A3>;<f9R@/1;=2:<\=[^16^06^2915:?=3E<15>D?2H<\=[^16^06^29[^C7P3A3C;<f<RH/1;=2:<\=[^16^06^29P0P817>D/5:=3H<17@E/5>f>R0/1;;2<\=[^16^06P3f;R=17D:/5?;3Af=RA/1;RI/1</4E14>I'9A2DI<'6/F517E>/5D?2I<eX3BW4X16X06f?RB17C@/5E;3FP11>53#0%0<RF%05RI'6[RJ%03,6I1><5#0RI[%0;/6F\I1E53P5n2001000000120000000X92X82PJ^92^82P3A;D?;R2A8:?;RJP5O3%02%0J'6P1A;>:?#0A8D:?#0fDRJ/1DR2/1:/4B1402'9A2A2:'6P3A;@>D#0A8@E>#0P1fGR1fBREfARDP=C=f@=31CfH/1CR1/1@fCR2'414E1'9A2D1@'6P>fIPJP2PAC=fJ?32AfKR>/1AR1/1HfFR@'4fERE/41'9A2J1HP>P@PEPBPAPHP5P:GDP2P0PAPHP3P?O5CCW=W>P5P3O2n2001000000120000000W<W;P5P3O2n2001000000120000000b3b:17H=/5C11D;;2<eX3GW4X16X06X29X78P5P3O2n10110000020021101100X69W?X57XB6XD6P5P3O2n2001102000121103103XA4P3DBW5X@6o"). Qed.

Lemma chks_sb0_sound : forall X W B s, ibs_ok X W B -> chks_sb B 0 s = true -> disjoint_from W X s.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) [] "h01Dh11Bh22Hch33Hokh41Wh51Xh61sh71zp;1p;3p;7p;2p;6g00LFj12Tg00jFj38Tg0136j34Tg00V1j33Tg014Qj77Tg00;mj21Tg00m<j30Tg0162j15Tg004Mj66Tg00[MR0g011]#2g00^Q#2f3R1f2R2f1R338g00ZMg00cCR4=423g00Zm33f5R5f4R6P1P4P2P3f0R3F71154=062P0f6R2/14A0236X70P3P2%52E6A0521P3b0b0W2W3X60W1W4W5o"). Qed.

Section WithSegs.
Variable segs : list Segment.

Definition store_ctx (a n X : Z) (b : ibnd) : Prop :=
  (0 <= a)%Z /\ (a + n <= 2^64)%Z /\ ib_ok X a (a + n) b.

Lemma store_ctx_intro : forall a n X b,
  (0 <= a)%Z -> (a + n <= 2^64)%Z -> ib_ok X a (a + n) b -> store_ctx a n X b.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h02Hah12Hbh22Hlh31Xh41ah51bh61np;2p;1p;4g007]j21Tg00;mj22Tg00ONj10Tg016Sj13Tg0171j27Tg004ij45Tg00U5j26Tg010@j44Tg00[MR0g00^Qg00cCR1f3R2'1f4R3/22g00b^#0R4#3%04#0#0#0#0#3'7R4'1P2f5R51253f2R6C5f6R7,111275R5/14R4P3P7P5P2C5R2'6P6P4P2f1f0C4C4W1W2W0W5X30X60W4o"). Qed.

Lemma rw_cells_frame_lit : forall m a bs X b A cs,
  store_ctx a (Z.of_nat (length bs)) X b -> rw_cells segs m A cs ->
  chk_lit b A (Z.of_nat (cells_size cs)) = true ->
  rw_cells segs (write_to_mem m (wa a) bs) A cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh11Ah22H0h32Hah42Hbh52Hch62Hlh71Xh81ah91bh:2bsh;2csh<1mp;1p;2p;4p;3p;8p;:g00ONj12Tg017Nj1;Tg017lj1>Tg0089j1BTg00LFj1@Tg018Oj21Tg018oj10Tg019Oj4DTg007]j23Tg00;mj24Tg016Sj1:Tg0171j2ATg004ij46Tg00U5R0j2?Tg01:lj45Tg01<Ij17Tg006Bj38Tg01=ij1=Tg01??j3<Tg00n_j8FTg01@Cl:ETg00V1j3CTg00ZMf0R1g00Zm3Cp=9g00b^#2R2#2#2R3#2#2#2R4#;#>%;3#>R3#B[g00[MR5%@3g00^Qg01Af#@f5R6f4R7,13#0f3R8f2R9CDP0g00cCR:f6R;'31136#0,4;R<%:2%:4'AR4'3P7P;P<P8C6'?p,4segsR<f8R2P8P9C5%78#09867#9P<f:R=f9R>#=;<2P6P7C5[[P113:21132#0,4>R:/34f7R7P>P:P;C6'?P0113>#0,4=R0/34P2P=P0P7C6P<f<R0P7P;C5%77#098>2#9P<f>R;f=R:#=;<0P>P2C5[[P1f;R2,13#0,40/34P2P:1130#0,4:P=C6P<f?R4P=P>C5%7=#09802#9P<fAP0P2f@R<P4f1R=P7P8P;P<1134#0,4<P:P0%72#0P9P1GFM:EW5W0W4W6P=P1O2n2001000000120000000W0W3P=P1O2n2001000000121000000W2W;X15W9X75W:W8W<o"). Qed.

Lemma rw_cells_frame_sb : forall m a bs X b c cs,
  store_ctx a (Z.of_nat (length bs)) X b -> rw_cells segs m (X + c) cs ->
  chk_sb b c (Z.of_nat (cells_size cs)) = true ->
  rw_cells segs (write_to_mem m (wa a) bs) (X + c) cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh12H0h22Hah32Hbh42Hch52Hlh61Xh71ah81bh92bsh:1ch;2csh<1mp;1p;2p;4p;3p;8p;:g00ONj13Tg017Nj1;Tg017lj1>Tg0089j1BTg00LFj1@Tg018Oj22Tg018oj11Tg019Oj4DTg007]j24Tg00;mj20Tg016Sj1:Tg0171j2ATg004ij46Tg00U5R0j2?Tg01:lj45Tg01<Ij17Tg00dZj38Tg01=ij1=Tg01??j3<Tg00hCj8FTg01@Cl:ETg00V1j3CTg00ZMf0R1g00Zm3Cp=9g00b^#3R2#3#3R3#3#3#3R4#;#>%;3#>R3#B[g00[MR5%@3g00^Qg01Af#@f5R6f4R7,23#1f3R8f2R9CDP0g00cCR:f6R;'41236#1,0;R<%:2%:4'AR4'4P7P;P<P8C6'?p,4segsR<f8R21068P9C5%78#19867#9P<f:R=f9R>#=;<2f7R?/06P7C5[[P114:21232#1,0>R:/44P?P>P:P;C6'?P0123>#1,0=R0/44P2P=P0P?C6P<f<R010>?P;C5%7?#198>2#9P<f>R;f=R:#=;<0f;R7/0>P2C5[[P11237#1,00/44P7P:1230#1,0:P=C6P<f?R4100=P>C5%7=#19807#9P<fA10;0P7f@R<P4f1R=P?P8P;P<1234#1,0<P:P0%77#1P9P1GFM:EW4W0W3W5P=P1O2n2001000000120000000W0W2P=P1O2n2001000000121000000W1W;X:5W8X65W9W7W<o"). Qed.

Lemma rw_cells_frame_sb0 : forall m a bs X b cs,
  store_ctx a (Z.of_nat (length bs)) X b -> rw_cells segs m X cs ->
  chk_sb b 0 (Z.of_nat (cells_size cs)) = true ->
  rw_cells segs (write_to_mem m (wa a) bs) X cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh12H0h22Hah32Hbh42Hch52Hlh61Xh71ah81bh92bsh:2csh;1mp;1p;2p;4p;3p;7p;:g00ONj12Tg017Nj1;Tg017lj1>Tg0089j1BTg00LFj1@Tg018Oj21Tg018oj10Tg019Oj4DTg007]j23Tg00;mj24Tg016Sj1:Tg0171j2ATg004ij46Tg00U5R0j2?Tg01:lj45Tg01<Ij17Tg00dZj38Tg01=ij1=Tg01??j3<Tg01CBj7FTg01@Cl:ETg00V1j3CTg00ZMf0R1g00Zm3Cp=9g00b^#2R2#2#2R3#2#2#2R4#;#>%;3#>R3#B[g00[MR5%@3g00^Qg01Af#@f4R6f3R7,13#0f2R8f1R9CDP0g00cCR:f5R;'31136#0,4;R<%:2%:4'AR4'3P7P;P<P8C6'?p,4segsR<f7R2P6P8C5%77#0986:#9P<f9R=f8R>#=;<2f6R?P6C5[[P113:21132#0,4>R6/34P?P>P6P;C6'?P0113>#0,4=R0/34P2P=P0P?C6P<f;R0P>P?C5%72#098>:#9P<f=R?f<R;#=;<0f:R6P>C5[[P11136#0,40/34P6P;1130#0,4;P=C6P<f>R4P0P=C5%76#0980:#9P<f@P?P0f?R<P4P9P2P7P?P<1134#0,4<P;%70#0P8P1FFM:EW4W0W3W5P9P1O2n2001000000120000000W0W2P9P1O2n2001000000121000000W1W:W8X65W9W7W;o"). Qed.

Lemma rw_cells_frame_h : forall m a bs X b A cs,
  store_ctx a (Z.of_nat (length bs)) X b -> rw_cells segs m A cs ->
  (A + Z.of_nat (cells_size cs) <= a \/ a + Z.of_nat (length bs) <= A)%Z ->
  rw_cells segs (write_to_mem m (wa a) bs) A cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh11Ah22H0h32Hah42Hbh52Hdh62Hlh71Xh81ah91bh:2bsh;2csh<1mp;1p;4p;2p;3p;:g00ONj13Tg017Nj1=Tg017lj1;Tg0089j1ATg00LFj1?Tg019Oj4DTg007]j20Tg018Oj22Tg016Sj1:Tg0171j2@Tg004ij45Tg00U5R0j2>Tg01:lj44Tg01<Ij17Tg00Cej26Tg01=ij19Tg01??j38Tg01@Cl:CTg018oj1<Tg00;mj2BTf1R1f0R2'2#<p=E%<2,B1p=1g00b^#3R3#3#3R4#3#3#3R5#=#;%=4#;R4#A[g00[MR6%?4g00^Qg01Af#?f5R7f4R8,E4f3R9f2R:CDP0g00cCR;f6R<'01247,1<R=%:3%:5'@R5'0P8P<P=P9C5'>p,4segsR=f8R3P9P:C4%79,18/03f7R:,24,13/08'6P=f:R>f9R?#9;83P7P8C4[[P210;31243,1?R;/05P:P?P;P<C5'>P0124?,1>R0/05P3P>P0P:C5P=f<R0P:P<C4%7:,13/00f;R<,24,10R;/03'6P=f>R8f=R7#9;80P?P3C4[[P210;5P<P71240,17P>C5P=f?R7P>P?C4%7>,1</071248,17/0<'6P=fAP0P<f@P7P1P:P9P2M:CW5W0W4W6P1P2O2n2001000000120000000W0W3P1P2O2n2001000000121000000W2W;X16W9X76W:W8W<o"). Qed.

Lemma ro_cells_frame_lit : forall m a bs X b A cs,
  store_ctx a (Z.of_nat (length bs)) X b -> ro_cells segs m A cs ->
  chk_lit b A (Z.of_nat (cells_size cs)) = true ->
  ro_cells segs (write_to_mem m (wa a) bs) A cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh11Ah22H0h32Hah42Hbh52Hch62Hlh71Xh81ah91bh:2bsh;2csh<1mp;1p;2p;4p;3p;8p;:g00ONj12Tg017Nj1;Tg017lj1>Tg0089j1BTg00LFj1@Tg018Oj21Tg018oj10Tg019Oj4DTg007]j23Tg00;mj24Tg016Sj1:Tg0171j2ATg004ij46Tg00U5R0j2?Tg01Dcj45Tg01<Ij17Tg006Bj38Tg01=ij1=Tg01??j3<Tg00n_j8FTg01F@l:ETg00V1j3CTg00ZMf0R1g00Zm3Cp=9g00b^#2R2#2#2R3#2#2#2R4#;#>%;3#>R3#B[g00[MR5%@3g00^Qg01Af#@f5R6f4R7,13#0f3R8f2R9CDP0g00cCR:f6R;'31136#0,4;R<%:2%:4'AR4'3P7P;P<P8C6'?p,4segsR<f8R2P8P9C5%78#09867#9P<f:R=f9R>#=;<2P6P7C5[[P113:21132#0,4>R:/34f7R7P>P:P;C6'?P0113>#0,4=R0/34P2P=P0P7C6P<f<R0P7P;C5%77#098>2#9P<f>R;f=R:#=;<0P>P2C5[[P1f;R2,13#0,40/34P2P:1130#0,4:P=C6P<f?R4P=P>C5%7=#09802#9P<fAP0P2f@R<P4f1R=P7P8P;P<1134#0,4<P:P0%72#0P9P1GFM:EW5W0W4W6P=P1O2n2001000000120000000W0W3P=P1O2n2001000000121000000W2W;X15W9X75W:W8W<o"). Qed.
Lemma ro_cells_frame_sb : forall m a bs X b c cs,
  store_ctx a (Z.of_nat (length bs)) X b -> ro_cells segs m (X + c) cs ->
  chk_sb b c (Z.of_nat (cells_size cs)) = true ->
  ro_cells segs (write_to_mem m (wa a) bs) (X + c) cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh12H0h22Hah32Hbh42Hch52Hlh61Xh71ah81bh92bsh:1ch;2csh<1mp;1p;2p;4p;3p;8p;:g00ONj13Tg017Nj1;Tg017lj1>Tg0089j1BTg00LFj1@Tg018Oj22Tg018oj11Tg019Oj4DTg007]j24Tg00;mj20Tg016Sj1:Tg0171j2ATg004ij46Tg00U5R0j2?Tg01Dcj45Tg01<Ij17Tg00dZj38Tg01=ij1=Tg01??j3<Tg00hCj8FTg01F@l:ETg00V1j3CTg00ZMf0R1g00Zm3Cp=9g00b^#3R2#3#3R3#3#3#3R4#;#>%;3#>R3#B[g00[MR5%@3g00^Qg01Af#@f5R6f4R7,23#1f3R8f2R9CDP0g00cCR:f6R;'41236#1,0;R<%:2%:4'AR4'4P7P;P<P8C6'?p,4segsR<f8R21068P9C5%78#19867#9P<f:R=f9R>#=;<2f7R?/06P7C5[[P114:21232#1,0>R:/44P?P>P:P;C6'?P0123>#1,0=R0/44P2P=P0P?C6P<f<R010>?P;C5%7?#198>2#9P<f>R;f=R:#=;<0f;R7/0>P2C5[[P11237#1,00/44P7P:1230#1,0:P=C6P<f?R4100=P>C5%7=#19807#9P<fA10;0P7f@R<P4f1R=P?P8P;P<1234#1,0<P:P0%77#1P9P1GFM:EW4W0W3W5P=P1O2n2001000000120000000W0W2P=P1O2n2001000000121000000W1W;X:5W8X65W9W7W<o"). Qed.
Lemma ro_cells_frame_sb0 : forall m a bs X b cs,
  store_ctx a (Z.of_nat (length bs)) X b -> ro_cells segs m X cs ->
  chk_sb b 0 (Z.of_nat (cells_size cs)) = true ->
  ro_cells segs (write_to_mem m (wa a) bs) X cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh12H0h22Hah32Hbh42Hch52Hlh61Xh71ah81bh92bsh:2csh;1mp;1p;2p;4p;3p;7p;:g00ONj12Tg017Nj1;Tg017lj1>Tg0089j1BTg00LFj1@Tg018Oj21Tg018oj10Tg019Oj4DTg007]j23Tg00;mj24Tg016Sj1:Tg0171j2ATg004ij46Tg00U5R0j2?Tg01Dcj45Tg01<Ij17Tg00dZj38Tg01=ij1=Tg01??j3<Tg01CBj7FTg01F@l:ETg00V1j3CTg00ZMf0R1g00Zm3Cp=9g00b^#2R2#2#2R3#2#2#2R4#;#>%;3#>R3#B[g00[MR5%@3g00^Qg01Af#@f4R6f3R7,13#0f2R8f1R9CDP0g00cCR:f5R;'31136#0,4;R<%:2%:4'AR4'3P7P;P<P8C6'?p,4segsR<f7R2P6P8C5%77#0986:#9P<f9R=f8R>#=;<2f6R?P6C5[[P113:21132#0,4>R6/34P?P>P6P;C6'?P0113>#0,4=R0/34P2P=P0P?C6P<f;R0P>P?C5%72#098>:#9P<f=R?f<R;#=;<0f:R6P>C5[[P11136#0,40/34P6P;1130#0,4;P=C6P<f>R4P0P=C5%76#0980:#9P<f@P?P0f?R<P4P9P2P7P?P<1134#0,4<P;%70#0P8P1FFM:EW4W0W3W5P9P1O2n2001000000120000000W0W2P9P1O2n2001000000121000000W1W:W8X65W9W7W;o"). Qed.
Lemma ro_cells_frame_h : forall m a bs X b A cs,
  store_ctx a (Z.of_nat (length bs)) X b -> ro_cells segs m A cs ->
  (A + Z.of_nat (cells_size cs) <= a \/ a + Z.of_nat (length bs) <= A)%Z ->
  ro_cells segs (write_to_mem m (wa a) bs) A cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh11Ah22H0h32Hah42Hbh52Hdh62Hlh71Xh81ah91bh:2bsh;2csh<1mp;1p;4p;2p;3p;:g00ONj13Tg017Nj1=Tg017lj1;Tg0089j1ATg00LFj1?Tg019Oj4DTg007]j20Tg018Oj22Tg016Sj1:Tg0171j2@Tg004ij45Tg00U5R0j2>Tg01Dcj44Tg01<Ij17Tg00Cej26Tg01=ij19Tg01??j38Tg01F@l:CTg018oj1<Tg00;mj2BTf1R1f0R2'2#<p=E%<2,B1p=1g00b^#3R3#3#3R4#3#3#3R5#=#;%=4#;R4#A[g00[MR6%?4g00^Qg01Af#?f5R7f4R8,E4f3R9f2R:CDP0g00cCR;f6R<'01247,1<R=%:3%:5'@R5'0P8P<P=P9C5'>p,4segsR=f8R3P9P:C4%79,18/03f7R:,24,13/08'6P=f:R>f9R?#9;83P7P8C4[[P210;31243,1?R;/05P:P?P;P<C5'>P0124?,1>R0/05P3P>P0P:C5P=f<R0P:P<C4%7:,13/00f;R<,24,10R;/03'6P=f>R8f=R7#9;80P?P3C4[[P210;5P<P71240,17P>C5P=f?R7P>P?C4%7>,1</071248,17/0<'6P=fAP0P<f@P7P1P:P9P2M:CW5W0W4W6P1P2O2n2001000000120000000W0W3P1P2O2n2001000000121000000W2W;X16W9X76W:W8W<o"). Qed.

Lemma bytes_at_write_other_lit : forall m a bs X b A cs,
  store_ctx a (Z.of_nat (length bs)) X b -> bytes_at segs m A cs ->
  chk_lit b A (Z.of_nat (length cs)) = true ->
  bytes_at segs (write_to_mem m (wa a) bs) A cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh11Ah22H0h32Hah42Hbh52Hch62Hlh71Xh81ah91bh:2bsh;2csh<1mp;1p;4p;2p;3p;8p;:g00ONj12Tg017Nj1=Tg017lj1;Tg0089j1?Tg00LFj1FTg019Oj4DTg007]j21Tg00;mj23Tg016Sj19Tg0171j2>Tg004ij45Tg00U5R0j28Tg01Gcj44Tg006Bj37Tg01=ij1<Tg01??j3:Tg00n_j8ETg01I?l:CTg018Oj2BTg018oj1ATg00V1j3@Tf1R1f0R2'B#Ap=0g00ZMg00Zm7@2p=6g00b^#2R3#2#2R4#2#2#2R5#=#;%=4#;R4#?[g00[MR6%F4R7g00^Qf5R8f4R9,04f3R:f2R;CDP0g00cCR<f6R='11048,3=R>%93%95'>R5'1P9P=P>P:C5'8p,4segsR>f8R3P:P;C4104:9789#6P>f:R?f9R@#<;:3P8P9C4[[P211<31043,3@R</15f7R9P@P<P=C5'8P0104@,3?R0/15P3P?P0P9C5P>f<R0P9P=C4104997@3#6P>f>R=f=R<#<;:0P@P3C4[[P2f;R3,04R8,30/15P3P<1040,3<P?C5P>f?R5P?P@C4104?9703#6P>fAf@R>P5P0P3P1P9P:P=P>1045,3>P<P0P8P;P2GEM:CW5W0W4W6P1P2O2n2001000000120000000W0W3P1P2O2n2001000000121000000W2X;7X16W9X76W:W8W<o"). Qed.
Lemma bytes_at_write_other_sb : forall m a bs X b c cs,
  store_ctx a (Z.of_nat (length bs)) X b -> bytes_at segs m (X + c) cs ->
  chk_sb b c (Z.of_nat (length cs)) = true ->
  bytes_at segs (write_to_mem m (wa a) bs) (X + c) cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh12H0h22Hah32Hbh42Hch52Hlh61Xh71ah81bh92bsh:1ch;2csh<1mp;1p;4p;2p;3p;8p;:g00ONj13Tg017Nj1=Tg017lj1;Tg0089j1?Tg00LFj1FTg019Oj4DTg007]j22Tg00;mj20Tg016Sj19Tg0171j2>Tg004ij45Tg00U5R0j28Tg01Gcj44Tg00dZj37Tg01=ij1<Tg01??j3:Tg00hCj8ETg01I?l:CTg018Oj2BTg018oj1ATg00V1j3@Tf1R1f0R2'B#Ap=1g00ZMg00Zm7@2p=6g00b^#3R3#3#3R4#3#3#3R5#=#;%=4#;R4#?[g00[MR6%F4R7g00^Qf5R8f4R9,14f3R:f2R;CDP0g00cCR<f6R='21148,0=R>%93%95'>R5'2P9P=P>P:C5'8p,4segsR>f8R3108:P;C4114:9789#6P>f:R?f9R@#<;:3f7RA/08P9C4[[P212<31143,0@R</25PAP@P<P=C5'8P0114@,0?R0/25P3P?P0PAC5P>f<R010@AP=C4114A97@3#6P>f>R=f=R<#<;:0f;R9/0@P3C4[[P21149R3,00/25P9P<1140,0<P?C5P>f?R5100?P@C4114?9709#6P>fAf@R>P510=0P9P1PAP:P=P>1145,0>P<P0P3P;P2GEM:CW4W0W3W5P1P2O2n2001000000120000000W0W2P1P2O2n2001000000121000000W1X;7X:6W8X66W9W7W<o"). Qed.
Lemma bytes_at_write_other_sb0 : forall m a bs X b cs,
  store_ctx a (Z.of_nat (length bs)) X b -> bytes_at segs m X cs ->
  chk_sb b 0 (Z.of_nat (length cs)) = true ->
  bytes_at segs (write_to_mem m (wa a) bs) X cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh12H0h22Hah32Hbh42Hch52Hlh61Xh71ah81bh92bsh:2csh;1mp;1p;2p;4p;3p;7p;:g00ONj13Tg017Nj1>Tg017lj1;Tg0089j1@Tg00LFj1ETg018Oj20Tg018oj11Tg019Oj4ATg007]j22Tg00;mj24Tg016Sj19Tg0171j2?Tg004ij46Tg00U5R0j2=Tg01Gcj45Tg00dZj38Tg01=ij1<Tg01??j3:Tg01CBj7DTg01I?l:CTg00V1j3BTg00ZMf0R1g00Zm3Bp=7g00b^#3R2#3#3R3#3#3#3R4#>#;%>3#;R3#@[g00[MR5%E3R6g00^Qf4R7f3R8,03#1R9f2R:f1R;CAP0g00cCR<f5R='21037#1,4=R>%92%94'?R4'2P8P=P>P:C6'=p,4segsR>f7R2P7P:C5A87<9#7P>f9R9f8R?#<;:2f6R@P7C5[[P112<21032#1R7,4?RA/24P@P?PAP=C6'=P0103?#1,49R0/24P2P9P0P@C6P>f;R0P?P@C5A8?<7#7P>f=R7f<R@#<;:0f:R=P?C5[[P1103=#1R?,40/24P=P@1030#1R=,4@P9C6P>f>R4P0P9C5A80<?#7P>f@f?R>P4P7P0P;P2P8P7P>1034#1,4>P@P=P:P1FDM:CW4W0W3W5P;P1O2n2001000000120000000W0W2P;P1O2n2001000000121000000W1X:6W8X65W9W7W;o"). Qed.
Lemma bytes_at_write_other_h : forall m a bs X b A cs,
  store_ctx a (Z.of_nat (length bs)) X b -> bytes_at segs m A cs ->
  (A + Z.of_nat (length cs) <= a \/ a + Z.of_nat (length bs) <= A)%Z ->
  bytes_at segs (write_to_mem m (wa a) bs) A cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh11Ah22H0h32Hah42Hbh52Hdh62Hlh71Xh81ah91bh:2bsh;2csh<1mp;1p;4p;2p;3p;:g00ONj12Tg017Nj1=Tg017lj18Tg0089j1?Tg00LFj1DTg019Oj4@Tg007]j20Tg016Sj17Tg0171j2>Tg004ij44Tg00U5R0j29Tg01Gcj43Tg00Cej25Tg01=ij1<Tg01??j3;Tg01I?l:BTg018Oj2:Tg018oj16Tg00;mj2ATf1R1f0R2':#6p=Cf2R31:12#6'Ap=1g00b^#2R4#2#2R5#2#2#2R6#=#8%=5#8R5#?[g00[MR7%D5R8g00^Qf5R9f4R:,C5f3R;P3C@P0g00cCR<f6R='0A1=59R>%74%76'>R6'0P:P=P>P;C4'9p,4segsR>f8R4P;P3C3A1:5;/04f7R39145R?/0:'5P>f:R@f9RA#<;;4P9P:C3[[P210<4A1A54R</06P3PAP<P=C4'9P0A1@5AR0/06P4P@P0P3C4P>f<R0P3P=C310?0f;R?9105R=/04'5P>f>R<f=R:#<;;0PAP4C3[[P210=6P?P:A1:50P@C4P>f?R:P@PAC3A1?5@/0:A1:5</0?'5P>fAf@P:P0P?P1P3P;P2M:BW5W0W4W6P1P2O2n2001000000120000000W0W3P1P2O2n2001000000121000000W2X;8X17W9X77W:W8W<o"). Qed.

Lemma u8arr_frame_lit : forall m a bs X b A xs,
  store_ctx a (Z.of_nat (length bs)) X b -> u8arr segs m A xs ->
  chk_lit b A (Z.of_nat (length xs)) = true ->
  u8arr segs (write_to_mem m (wa a) bs) A xs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh11Ah22H0h32Hah42Hbh52Hch62Hlh71Xh81ah91bh:2bsh;1mh<2xsp;1p;4p;2p;3p;8p;:g00ONj12Tg017Nj1=Tg017lj1;Tg0089j1?Tg00LFj1FTg019Oj4DTg007]j21Tg00;mj23Tg016Sj19Tg0171j2>Tg004ij45Tg00U5R0j28Tg01Jgj44Tg006Bj37Tg01=ij1<Tg01??j3:Tg00n_j8ETg01L@l:CTg018Oj2BTg018oj1ATg00V1j3@Tf1R1f0R2'B#Ap=0g00ZMg00Zm7@2p=6g00b^#2R3#2#2R4#2#2#2R5#=#;%=4#;R4#?[g00[MR6%F4R7g00^Qf5R8f4R9,04f3R:f2R;CDP0g00cCR<f6R='11048,3=R>%93%95'>R5'1P9P=P>P:C5'8p,4segsR>f8R3P:P;C4104:9789#6P>f:R?f9R@#<;:3P8P9C4[[P211<31043,3@R</15f7R9P@P<P=C5'8P0104@,3?R0/15P3P?P0P9C5P>f<R0P9P=C4104997@3#6P>f>R=f=R<#<;:0P@P3C4[[P2f;R3,04R8,30/15P3P<1040,3<P?C5P>f?R5P?P@C4104?9703#6P>fAP0P3f@R3P5P1P9P:P=P31045,33P<P0P8P;P2GEM:CW5W0W4W6P1P2O2n2001000000120000000W0W3P1P2O2n2001000000121000000W2X<7X16W9X76W:W8W;o"). Qed.
Lemma u8arr_frame_sb : forall m a bs X b c xs,
  store_ctx a (Z.of_nat (length bs)) X b -> u8arr segs m (X + c) xs ->
  chk_sb b c (Z.of_nat (length xs)) = true ->
  u8arr segs (write_to_mem m (wa a) bs) (X + c) xs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh12H0h22Hah32Hbh42Hch52Hlh61Xh71ah81bh92bsh:1ch;1mh<2xsp;1p;4p;2p;3p;8p;:g00ONj13Tg017Nj1=Tg017lj1;Tg0089j1?Tg00LFj1FTg019Oj4DTg007]j22Tg00;mj20Tg016Sj19Tg0171j2>Tg004ij45Tg00U5R0j28Tg01Jgj44Tg00dZj37Tg01=ij1<Tg01??j3:Tg00hCj8ETg01L@l:CTg018Oj2BTg018oj1ATg00V1j3@Tf1R1f0R2'B#Ap=1g00ZMg00Zm7@2p=6g00b^#3R3#3#3R4#3#3#3R5#=#;%=4#;R4#?[g00[MR6%F4R7g00^Qf5R8f4R9,14f3R:f2R;CDP0g00cCR<f6R='21148,0=R>%93%95'>R5'2P9P=P>P:C5'8p,4segsR>f8R3108:P;C4114:9789#6P>f:R?f9R@#<;:3f7RA/08P9C4[[P212<31143,0@R</25PAP@P<P=C5'8P0114@,0?R0/25P3P?P0PAC5P>f<R010@AP=C4114A97@3#6P>f>R=f=R<#<;:0f;R9/0@P3C4[[P21149R3,00/25P9P<1140,0<P?C5P>f?R5100?P@C4114?9709#6P>fA10=0P9f@R9P5P1PAP:P=P91145,09P<P0P3P;P2GEM:CW4W0W3W5P1P2O2n2001000000120000000W0W2P1P2O2n2001000000121000000W1X<7X:6W8X66W9W7W;o"). Qed.
Lemma u8arr_frame_sb0 : forall m a bs X b xs,
  store_ctx a (Z.of_nat (length bs)) X b -> u8arr segs m X xs ->
  chk_sb b 0 (Z.of_nat (length xs)) = true ->
  u8arr segs (write_to_mem m (wa a) bs) X xs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh12H0h22Hah32Hbh42Hch52Hlh61Xh71ah81bh92bsh:1mh;2xsp;1p;2p;4p;3p;7p;:g00ONj13Tg017Nj1>Tg017lj1;Tg0089j1@Tg00LFj1ETg018Oj20Tg018oj11Tg019Oj4ATg007]j22Tg00;mj24Tg016Sj19Tg0171j2?Tg004ij46Tg00U5R0j2=Tg01Jgj45Tg00dZj38Tg01=ij1<Tg01??j3:Tg01CBj7DTg01L@l:CTg00V1j3BTg00ZMf0R1g00Zm3Bp=7g00b^#3R2#3#3R3#3#3#3R4#>#;%>3#;R3#@[g00[MR5%E3R6g00^Qf4R7f3R8,03#1R9f2R:f1R;CAP0g00cCR<f5R='21037#1,4=R>%92%94'?R4'2P8P=P>P:C6'=p,4segsR>f7R2P7P:C5A87<9#7P>f9R9f8R?#<;:2f6R@P7C5[[P112<21032#1R7,4?RA/24P@P?PAP=C6'=P0103?#1,49R0/24P2P9P0P@C6P>f;R0P?P@C5A8?<7#7P>f=R7f<R@#<;:0f:R=P?C5[[P1103=#1R?,40/24P=P@1030#1R=,4@P9C6P>f>R4P0P9C5A80<?#7P>f@P7P0f?R0P4P;P2P8P7P01034#1,40P@P=P:P1FDM:CW4W0W3W5P;P1O2n2001000000120000000W0W2P;P1O2n2001000000121000000W1X;6W8X65W9W7W:o"). Qed.
Lemma u8arr_frame_h : forall m a bs X b A xs,
  store_ctx a (Z.of_nat (length bs)) X b -> u8arr segs m A xs ->
  (A + Z.of_nat (length xs) <= a \/ a + Z.of_nat (length bs) <= A)%Z ->
  u8arr segs (write_to_mem m (wa a) bs) A xs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh11Ah22H0h32Hah42Hbh52Hdh62Hlh71Xh81ah91bh:2bsh;1mh<2xsp;1p;4p;2p;3p;:g00ONj12Tg017Nj1=Tg017lj18Tg0089j1?Tg00LFj1DTg019Oj4@Tg007]j20Tg016Sj17Tg0171j2>Tg004ij44Tg00U5R0j29Tg01Jgj43Tg00Cej25Tg01=ij1<Tg01??j3;Tg01L@l:BTg018Oj2:Tg018oj16Tg00;mj2ATf1R1f0R2':#6p=Cf2R31:12#6'Ap=1g00b^#2R4#2#2R5#2#2#2R6#=#8%=5#8R5#?[g00[MR7%D5R8g00^Qf5R9f4R:,C5f3R;P3C@P0g00cCR<f6R='0A1=59R>%74%76'>R6'0P:P=P>P;C4'9p,4segsR>f8R4P;P3C3A1:5;/04f7R39145R?/0:'5P>f:R@f9RA#<;;4P9P:C3[[P210<4A1A54R</06P3PAP<P=C4'9P0A1@5AR0/06P4P@P0P3C4P>f<R0P3P=C310?0f;R?9105R=/04'5P>f>R<f=R:#<;;0PAP4C3[[P210=6P?P:A1:50P@C4P>f?R:P@PAC3A1?5@/0:A1:5</0?'5P>fAP0P?f@P:P1P3P;P2M:BW5W0W4W6P1P2O2n2001000000120000000W0W3P1P2O2n2001000000121000000W2X<8X17W9X77W:W8W;o"). Qed.

Lemma u32arr_frame_lit : forall m a bs X b A ws,
  store_ctx a (Z.of_nat (length bs)) X b -> u32arr segs m A ws ->
  chk_lit b A (4 * Z.of_nat (length ws)) = true ->
  u32arr segs (write_to_mem m (wa a) bs) A ws.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh11Ah22H0h32Hah42Hbh52Hch62Hlh71Xh81ah91bh:2bsh;1mh<2wsp;1p;4p;2p;3p;8p;:g00ONj12Tg017Nj1<Tg017lj1>Tg0089j1ATg00LFj1?Tg019Oj4GTg007]j21Tg00;mj23Tg016Sj17Tg0171j2@Tg004ij45Tg00U5R0j2:Tg01M_j44Tg01O9j26Tg006Bj39Tg01=ij1=Tg01??j3;Tg00n_j8FTg01OVl:ETg018Oj2DTg018oj1CTg00V1j3BTf1R1f0R2'D#Cp=0g00ZMg00Zm7B2p=8g00b^#2R3#2R4#2R5#2#2#2R6#<#>R7%<5#>R5#A[g00[MR8%?5g00^Q%?7f5R9f4R:,05f3R;f2R<CGP0g00cCR=f6R>'11059,3>R?%73%76'@R6'1P:P>P?P;C5':p,4segsR?f8R3P;P<C4%74R4107;'6999:#8P?f:R@f9RA#=;;3P9P:C4[[P211=31053,3AR=/16f7R:PAP=P>C5':P0105A,3@R0/16P3P@P0P:C5P?f<R0P:P>C4107:,6499A3#8P?f>R>f=R=#=;;0PAP3C4[[P2f;R3,05,30/16P3P=1050,3=P@C5P?f?R6P@PAC4107@,649903#8P?fAP0P3f@R?P6P1P:P;P>P?1056,3?P=P01073,64P<P2GFM:EW5W0W4W6P1P2O2n2001000000120000000W0W3P1P2O2n2001000000121000000W2W<X18W9X78W:W8W;o"). Qed.
Lemma u32arr_frame_sb : forall m a bs X b c ws,
  store_ctx a (Z.of_nat (length bs)) X b -> u32arr segs m (X + c) ws ->
  chk_sb b c (4 * Z.of_nat (length ws)) = true ->
  u32arr segs (write_to_mem m (wa a) bs) (X + c) ws.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh12H0h22Hah32Hbh42Hch52Hlh61Xh71ah81bh92bsh:1ch;1mh<2wsp;1p;4p;2p;3p;8p;:g00ONj13Tg017Nj1<Tg017lj1>Tg0089j1ATg00LFj1?Tg019Oj4GTg007]j22Tg00;mj20Tg016Sj17Tg0171j2@Tg004ij45Tg00U5R0j2:Tg01M_j44Tg01O9j26Tg00dZj39Tg01=ij1=Tg01??j3;Tg00hCj8FTg01OVl:ETg018Oj2DTg018oj1CTg00V1j3BTf1R1f0R2'D#Cp=1g00ZMg00Zm7B2p=8g00b^#3R3#3R4#3R5#3#3#3R6#<#>R7%<5#>R5#A[g00[MR8%?5g00^Q%?7f5R9f4R:,15f3R;f2R<CGP0g00cCR=f6R>'21159,0>R?%73%76'@R6'2P:P>P?P;C5':p,4segsR?f8R3109;P<C4%74R4117;'6999:#8P?f:R@f9RA#=;;3f7RB/09P:C4[[P212=31153,0AR=/26PBPAP=P>C5':P0115A,0@R0/26P3P@P0PBC5P?f<R010ABP>C4117B,6499A3#8P?f>R>f=R=#=;;0f;R:/0AP3C4[[P2115:,00/26P:P=1150,0=P@C5P?f?R6100@PAC4117@,64990:#8P?fA10>0P:f@R?P6P1PBP;P>P?1156,0?P=P0117:,64P<P2GFM:EW4W0W3W5P1P2O2n2001000000120000000W0W2P1P2O2n2001000000121000000W1W<X:8W8X68W9W7W;o"). Qed.
Lemma u32arr_frame_sb0 : forall m a bs X b ws,
  store_ctx a (Z.of_nat (length bs)) X b -> u32arr segs m X ws ->
  chk_sb b 0 (4 * Z.of_nat (length ws)) = true ->
  u32arr segs (write_to_mem m (wa a) bs) X ws.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh12H0h22Hah32Hbh42Hch52Hlh61Xh71ah81bh92bsh:1mh;2wsp;1p;4p;2p;3p;7p;:g00ONj12Tg017Nj1<Tg017lj1>Tg0089j1ATg00LFj1?Tg019Oj4GTg007]j21Tg00;mj23Tg016Sj17Tg0171j2@Tg004ij45Tg00U5R0j2:Tg01M_j44Tg01O9j26Tg00dZj39Tg01=ij1=Tg01??j3;Tg01CBj7FTg01OVl:ETg018Oj2DTg018oj1CTg00V1j3BTf1R1f0R2'D#Cp=0g00ZMg00Zm7B2p=8g00b^#2R3#2R4#2R5#2#2#2R6#<#>R7%<5#>R5#A[g00[MR8%?5g00^Q%?7f4R9f3R:,05f2R;P1CGP0g00cCR<f5R='11059,3=R>%73%76'@R6'1P:P=P>P;C5':p,4segsR>f7R3P9P;C4%74R4107:'6999<#8P>f9R?f8R@#=;;3f6RAP9C4[[P211<31053,3@R9/16PAP@P9P=C5':P0105@,3?R0/16P3P?P0PAC5P>f;R0P@PAC41073,6499@<#8P>f=RAf<R=#=;;0f:R9P@C4[[P21059,30/16P9P=1050,3=P?C5P>f>R6P0P?C41079,64990<#8P>f@PAP0f?R>P6P1P3P:PAP>1056,3>P=1070,64P;P2FFM:EW4W0W3W5P1P2O2n2001000000120000000W0W2P1P2O2n2001000000121000000W1W;W8X68W9W7W:o"). Qed.
Lemma u32arr_frame_h : forall m a bs X b A ws,
  store_ctx a (Z.of_nat (length bs)) X b -> u32arr segs m A ws ->
  (A + 4 * Z.of_nat (length ws) <= a \/ a + Z.of_nat (length bs) <= A)%Z ->
  u32arr segs (write_to_mem m (wa a) bs) A ws.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh11Ah22H0h32Hah42Hbh52Hdh62Hlh71Xh81ah91bh:2bsh;1mh<2wsp;1p;4p;2p;3p;:g00ONj13Tg017Nj1=Tg017lj1<Tg0089j1@Tg00LFj1>Tg019Oj4CTg007]j20Tg00;mj22Tg016Sj16Tg0171j2?Tg004ij45Tg00U5R0j29Tg01M_j44Tg01O9j28Tg00Cej27Tg01=ij1:Tg01??j3;Tg01OVl:DTg018Oj2BTg018oj1ATf1R1f0R2'B#Ap=1g00b^#3R3#3R4#3R5#3#3#3R6#=#<R7%=5#<R5#@[g00[MR8%>5g00^Q%>7f5R9f4R:,15f3R;f2R<CCP0g00cCR=f6R>'01159,2>R?%63%66'?R6'0P:P>P?P;C5'9p,4segsR?f8R3P;P<C4%64R4117;'8,2:/03f7R<,15,23/0:'7P?f:R@f9RA#:;;3P9P:C4[[P210=31153,2AR=/06P<PAP=P>C5'9P0115A,2@R0/06P3P@P0P<C5P?f<R0P<P>C4117<,84,23/00f;R>,15,20R=/03'7P?f>R:f=R9#:;;0PAP3C4[[P210=6P>P91150,29P@C5P?f?R9P@PAC4117@,84,2>/09115:,29/0>'7P?fAP0P>f@P9P1P<P;P2M:DW5W0W4W6P1P2O2n2001000000120000000W0W3P1P2O2n2001000000121000000W2W<X18W9X78W:W8W;o"). Qed.

Lemma u64arr_frame_lit : forall m a bs X b A ws,
  store_ctx a (Z.of_nat (length bs)) X b -> u64arr segs m A ws ->
  chk_lit b A (8 * Z.of_nat (length ws)) = true ->
  u64arr segs (write_to_mem m (wa a) bs) A ws.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh11Ah22H0h32Hah42Hbh52Hch62Hlh71Xh81ah91bh:2bsh;1mh<2wsp;1p;4p;2p;3p;8p;:g00ONj12Tg017Nj1<Tg017lj1>Tg0089j1ATg00LFj1?Tg019Oj4GTg007]j21Tg00;mj23Tg016Sj17Tg0171j2@Tg004ij45Tg00U5R0j2:Tg01Q6j44Tg01O9j26Tg006Bj39Tg01=ij1=Tg01??j3;Tg00n_j8FTg01RPl:ETg018Oj2DTg018oj1CTg00V1j3BTf1R1f0R2'D#Cp=0g00ZMg00Zm7B2p=8g00b^#2R3#2#2R4#2#2#2R5#<#>R6%<4#>R7#A[g00[MR8%?7g00^Q%?6f5R9f4R:,07f3R;f2R<CGP0g00cCR=f6R>'11079,3>R?%73%75'@R5'1P:P>P?P;C5':p,4segsR?f8R3P;P<C4%74R4106;'6999:#8P?f:R@f9RA#=;;3P9P:C4[[P211=31073,3AR=/15f7R:PAP=P>C5':P0107A,3@R0/15P3P@P0P:C5P?f<R0P:P>C4106:,6499A3#8P?f>R>f=R=#=;;0PAP3C4[[P2f;R3,07,30/15P3P=1070,3=P@C5P?f?R5P@PAC4106@,649903#8P?fAP0P3f@R?P5P1P:P;P>P?1075,3?P=P01063,64P<P2GFM:EW5W0W4W6P1P2O2n2001000000120000000W0W3P1P2O2n2001000000121000000W2W<X18W9X78W:W8W;o"). Qed.
Lemma u64arr_frame_sb : forall m a bs X b c ws,
  store_ctx a (Z.of_nat (length bs)) X b -> u64arr segs m (X + c) ws ->
  chk_sb b c (8 * Z.of_nat (length ws)) = true ->
  u64arr segs (write_to_mem m (wa a) bs) (X + c) ws.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh12H0h22Hah32Hbh42Hch52Hlh61Xh71ah81bh92bsh:1ch;1mh<2wsp;1p;4p;2p;3p;8p;:g00ONj13Tg017Nj1<Tg017lj1>Tg0089j1ATg00LFj1?Tg019Oj4GTg007]j22Tg00;mj20Tg016Sj17Tg0171j2@Tg004ij45Tg00U5R0j2:Tg01Q6j44Tg01O9j26Tg00dZj39Tg01=ij1=Tg01??j3;Tg00hCj8FTg01RPl:ETg018Oj2DTg018oj1CTg00V1j3BTf1R1f0R2'D#Cp=1g00ZMg00Zm7B2p=8g00b^#3R3#3#3R4#3#3#3R5#<#>R6%<4#>R7#A[g00[MR8%?7g00^Q%?6f5R9f4R:,17f3R;f2R<CGP0g00cCR=f6R>'21179,0>R?%73%75'@R5'2P:P>P?P;C5':p,4segsR?f8R3109;P<C4%74R4116;'6999:#8P?f:R@f9RA#=;;3f7RB/09P:C4[[P212=31173,0AR=/25PBPAP=P>C5':P0117A,0@R0/25P3P@P0PBC5P?f<R010ABP>C4116B,6499A3#8P?f>R>f=R=#=;;0f;R:/0AP3C4[[P2117:,00/25P:P=1170,0=P@C5P?f?R5100@PAC4116@,64990:#8P?fA10>0P:f@R?P5P1PBP;P>P?1175,0?P=P0116:,64P<P2GFM:EW4W0W3W5P1P2O2n2001000000120000000W0W2P1P2O2n2001000000121000000W1W<X:8W8X68W9W7W;o"). Qed.
Lemma u64arr_frame_sb0 : forall m a bs X b ws,
  store_ctx a (Z.of_nat (length bs)) X b -> u64arr segs m X ws ->
  chk_sb b 0 (8 * Z.of_nat (length ws)) = true ->
  u64arr segs (write_to_mem m (wa a) bs) X ws.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh12H0h22Hah32Hbh42Hch52Hlh61Xh71ah81bh92bsh:1mh;2wsp;1p;4p;2p;3p;7p;:g00ONj12Tg017Nj1<Tg017lj1>Tg0089j1ATg00LFj1?Tg019Oj4GTg007]j21Tg00;mj23Tg016Sj17Tg0171j2@Tg004ij45Tg00U5R0j2:Tg01Q6j44Tg01O9j26Tg00dZj39Tg01=ij1=Tg01??j3;Tg01CBj7FTg01RPl:ETg018Oj2DTg018oj1CTg00V1j3BTf1R1f0R2'D#Cp=0g00ZMg00Zm7B2p=8g00b^#2R3#2#2R4#2#2#2R5#<#>R6%<4#>R7#A[g00[MR8%?7g00^Q%?6f4R9f3R:,07f2R;P1CGP0g00cCR<f5R='11079,3=R>%73%75'@R5'1P:P=P>P;C5':p,4segsR>f7R3P9P;C4%74R4106:'6999<#8P>f9R?f8R@#=;;3f6RAP9C4[[P211<31073,3@R9/15PAP@P9P=C5':P0107@,3?R0/15P3P?P0PAC5P>f;R0P@PAC41063,6499@<#8P>f=RAf<R=#=;;0f:R9P@C4[[P21079,30/15P9P=1070,3=P?C5P>f>R5P0P?C41069,64990<#8P>f@PAP0f?R>P5P1P3P:PAP>1075,3>P=1060,64P;P2FFM:EW4W0W3W5P1P2O2n2001000000120000000W0W2P1P2O2n2001000000121000000W1W;W8X68W9W7W:o"). Qed.
Lemma u64arr_frame_h : forall m a bs X b A ws,
  store_ctx a (Z.of_nat (length bs)) X b -> u64arr segs m A ws ->
  (A + 8 * Z.of_nat (length ws) <= a \/ a + Z.of_nat (length bs) <= A)%Z ->
  u64arr segs (write_to_mem m (wa a) bs) A ws.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh11Ah22H0h32Hah42Hbh52Hdh62Hlh71Xh81ah91bh:2bsh;1mh<2wsp;1p;4p;2p;3p;:g00ONj13Tg017Nj1=Tg017lj1<Tg0089j1@Tg00LFj1>Tg019Oj4CTg007]j20Tg00;mj22Tg016Sj16Tg0171j2?Tg004ij45Tg00U5R0j29Tg01Q6j44Tg01O9j28Tg00Cej27Tg01=ij1:Tg01??j3;Tg01RPl:DTg018Oj2BTg018oj1ATf1R1f0R2'B#Ap=1g00b^#3R3#3#3R4#3#3#3R5#=#<R6%=4#<R7#@[g00[MR8%>7g00^Q%>6f5R9f4R:,17f3R;f2R<CCP0g00cCR=f6R>'01179,2>R?%63%65'?R5'0P:P>P?P;C5'9p,4segsR?f8R3P;P<C4%64R4116;'8,2:/03f7R<,17,23/0:'7P?f:R@f9RA#:;;3P9P:C4[[P210=31173,2AR=/05P<PAP=P>C5'9P0117A,2@R0/05P3P@P0P<C5P?f<R0P<P>C4116<,84,23/00f;R>,17,20R=/03'7P?f>R:f=R9#:;;0PAP3C4[[P210=5P>P91170,29P@C5P?f?R9P@PAC4116@,84,2>/09117:,29/0>'7P?fAP0P>f@P9P1P<P;P2M:DW5W0W4W6P1P2O2n2001000000120000000W0W3P1P2O2n2001000000121000000W2W<X18W9X78W:W8W;o"). Qed.

Lemma u8ro_frame_lit : forall m a bs X b A xs,
  store_ctx a (Z.of_nat (length bs)) X b -> u8ro segs m A xs ->
  chk_lit b A (Z.of_nat (length xs)) = true ->
  u8ro segs (write_to_mem m (wa a) bs) A xs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh11Ah22H0h32Hah42Hbh52Hch62Hlh71Xh81ah91bh:2bsh;1mh<2xsp;1p;4p;2p;3p;8p;:g00ONj12Tg017Nj1=Tg017lj1;Tg0089j1?Tg00LFj1FTg019Oj4DTg007]j21Tg00;mj23Tg016Sj19Tg0171j2>Tg004ij45Tg00U5R0j28Tg01T0j44Tg006Bj37Tg01=ij1<Tg01??j3:Tg00n_j8ETg01UHl:CTg018Oj2BTg018oj1ATg00V1j3@Tf1R1f0R2'B#Ap=0g00ZMg00Zm7@2p=6g00b^#2R3#2#2R4#2#2#2R5#=#;%=4#;R4#?[g00[MR6%F4R7g00^Qf5R8f4R9,04f3R:f2R;CDP0g00cCR<f6R='11048,3=R>%93%95'>R5'1P9P=P>P:C5'8p,4segsR>f8R3P:P;C4104:9789#6P>f:R?f9R@#<;:3P8P9C4[[P211<31043,3@R</15f7R9P@P<P=C5'8P0104@,3?R0/15P3P?P0P9C5P>f<R0P9P=C4104997@3#6P>f>R=f=R<#<;:0P@P3C4[[P2f;R3,04R8,30/15P3P<1040,3<P?C5P>f?R5P?P@C4104?9703#6P>fAP0P3f@R3P5P1P9P:P=P31045,33P<P0P8P;P2GEM:CW5W0W4W6P1P2O2n2001000000120000000W0W3P1P2O2n2001000000121000000W2X<7X16W9X76W:W8W;o"). Qed.
Lemma u8ro_frame_sb : forall m a bs X b c xs,
  store_ctx a (Z.of_nat (length bs)) X b -> u8ro segs m (X + c) xs ->
  chk_sb b c (Z.of_nat (length xs)) = true ->
  u8ro segs (write_to_mem m (wa a) bs) (X + c) xs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh12H0h22Hah32Hbh42Hch52Hlh61Xh71ah81bh92bsh:1ch;1mh<2xsp;1p;4p;2p;3p;8p;:g00ONj13Tg017Nj1=Tg017lj1;Tg0089j1?Tg00LFj1FTg019Oj4DTg007]j22Tg00;mj20Tg016Sj19Tg0171j2>Tg004ij45Tg00U5R0j28Tg01T0j44Tg00dZj37Tg01=ij1<Tg01??j3:Tg00hCj8ETg01UHl:CTg018Oj2BTg018oj1ATg00V1j3@Tf1R1f0R2'B#Ap=1g00ZMg00Zm7@2p=6g00b^#3R3#3#3R4#3#3#3R5#=#;%=4#;R4#?[g00[MR6%F4R7g00^Qf5R8f4R9,14f3R:f2R;CDP0g00cCR<f6R='21148,0=R>%93%95'>R5'2P9P=P>P:C5'8p,4segsR>f8R3108:P;C4114:9789#6P>f:R?f9R@#<;:3f7RA/08P9C4[[P212<31143,0@R</25PAP@P<P=C5'8P0114@,0?R0/25P3P?P0PAC5P>f<R010@AP=C4114A97@3#6P>f>R=f=R<#<;:0f;R9/0@P3C4[[P21149R3,00/25P9P<1140,0<P?C5P>f?R5100?P@C4114?9709#6P>fA10=0P9f@R9P5P1PAP:P=P91145,09P<P0P3P;P2GEM:CW4W0W3W5P1P2O2n2001000000120000000W0W2P1P2O2n2001000000121000000W1X<7X:6W8X66W9W7W;o"). Qed.
Lemma u8ro_frame_sb0 : forall m a bs X b xs,
  store_ctx a (Z.of_nat (length bs)) X b -> u8ro segs m X xs ->
  chk_sb b 0 (Z.of_nat (length xs)) = true ->
  u8ro segs (write_to_mem m (wa a) bs) X xs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh12H0h22Hah32Hbh42Hch52Hlh61Xh71ah81bh92bsh:1mh;2xsp;1p;2p;4p;3p;7p;:g00ONj13Tg017Nj1>Tg017lj1;Tg0089j1@Tg00LFj1ETg018Oj20Tg018oj11Tg019Oj4ATg007]j22Tg00;mj24Tg016Sj19Tg0171j2?Tg004ij46Tg00U5R0j2=Tg01T0j45Tg00dZj38Tg01=ij1<Tg01??j3:Tg01CBj7DTg01UHl:CTg00V1j3BTg00ZMf0R1g00Zm3Bp=7g00b^#3R2#3#3R3#3#3#3R4#>#;%>3#;R3#@[g00[MR5%E3R6g00^Qf4R7f3R8,03#1R9f2R:f1R;CAP0g00cCR<f5R='21037#1,4=R>%92%94'?R4'2P8P=P>P:C6'=p,4segsR>f7R2P7P:C5A87<9#7P>f9R9f8R?#<;:2f6R@P7C5[[P112<21032#1R7,4?RA/24P@P?PAP=C6'=P0103?#1,49R0/24P2P9P0P@C6P>f;R0P?P@C5A8?<7#7P>f=R7f<R@#<;:0f:R=P?C5[[P1103=#1R?,40/24P=P@1030#1R=,4@P9C6P>f>R4P0P9C5A80<?#7P>f@P7P0f?R0P4P;P2P8P7P01034#1,40P@P=P:P1FDM:CW4W0W3W5P;P1O2n2001000000120000000W0W2P;P1O2n2001000000121000000W1X;6W8X65W9W7W:o"). Qed.
Lemma u8ro_frame_h : forall m a bs X b A xs,
  store_ctx a (Z.of_nat (length bs)) X b -> u8ro segs m A xs ->
  (A + Z.of_nat (length xs) <= a \/ a + Z.of_nat (length bs) <= A)%Z ->
  u8ro segs (write_to_mem m (wa a) bs) A xs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh11Ah22H0h32Hah42Hbh52Hdh62Hlh71Xh81ah91bh:2bsh;1mh<2xsp;1p;4p;2p;3p;:g00ONj12Tg017Nj1=Tg017lj18Tg0089j1?Tg00LFj1DTg019Oj4@Tg007]j20Tg016Sj17Tg0171j2>Tg004ij44Tg00U5R0j29Tg01T0j43Tg00Cej25Tg01=ij1<Tg01??j3;Tg01UHl:BTg018Oj2:Tg018oj16Tg00;mj2ATf1R1f0R2':#6p=Cf2R31:12#6'Ap=1g00b^#2R4#2#2R5#2#2#2R6#=#8%=5#8R5#?[g00[MR7%D5R8g00^Qf5R9f4R:,C5f3R;P3C@P0g00cCR<f6R='0A1=59R>%74%76'>R6'0P:P=P>P;C4'9p,4segsR>f8R4P;P3C3A1:5;/04f7R39145R?/0:'5P>f:R@f9RA#<;;4P9P:C3[[P210<4A1A54R</06P3PAP<P=C4'9P0A1@5AR0/06P4P@P0P3C4P>f<R0P3P=C310?0f;R?9105R=/04'5P>f>R<f=R:#<;;0PAP4C3[[P210=6P?P:A1:50P@C4P>f?R:P@PAC3A1?5@/0:A1:5</0?'5P>fAP0P?f@P:P1P3P;P2M:BW5W0W4W6P1P2O2n2001000000120000000W0W3P1P2O2n2001000000121000000W2X<8X17W9X77W:W8W;o"). Qed.

Lemma stk_write_h : forall m lo hi a bs X b,
  store_ctx a (Z.of_nat (length bs)) X b -> stk segs m lo hi -> stk segs (write_to_mem m (wa a) bs) lo hi.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Hh12H0h22Hah32Hbh42Hlh51Xh61ah71bh82bsh92hih:2loh;1mp;1p;2p;4p;3p;9g00ONj10Tg017Nj1<Tg017lj18Tg0089j1>Tg00LFj1ATg018Oj23Tg018oj12Tg019Oj4?Tg007]j21Tg00;mj24Tg016Sj17Tg0171j2=Tg004ij46Tg00U5R0j2;Tg01Vfj45Tg01=ij19Tg01??j3:Tg01X?l9@Tg00b^#0R1#0#0R2#0#0#0R3#<#8%<2#8R2#>[g00[MR4%A2g00^Qf3R5f2R6,32#2f1R7f0R8C?P0g00cCR9f4R:'11325#2,4:R5%71%73'=R3'1P6P:P5P7C6';p,4segsR5f8R1f7R;f6R<C5P5f9R=%9<f5R>3:P1P;C5[P8119<132<#2,4;R9/13P>P;P9P:C6';P0132;#2,41R;/13P<P1P;P>C6P5f<R>f;R;f:R0C5P5f=R:%90;:=P>P;C5[P8132=#2,40/13P=P;1320#2,4;P1C6P5f?R1f>R;P:C5P5f@P1P;P:P>P8P<P6M9@W0W3W4P7P8O2n2001000000120000000W0W2P7P8O2n2001000000120000000W1W7X54W8X64X94W:W;o"). Qed.

Definition call_ctx (m m' : word -> option byte) (X : Z) (B : list ibnd) : Prop :=
  exists W, munch W m m' /\ wmono segs m m' /\ ibs_ok X W B.

Lemma call_ctx_intro : forall W m m' X B,
  munch W m m' -> wmono segs m m' -> ibs_ok X W B -> call_ctx m m' X B.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Wh11Bh22HBh32MUh42WMh51Xh61mh72m0p;1p;3p;2p;4g00LFj18Tg00ONj10Tg017Nj16Tg017lj15Tg0089j1:Tg01Y^j34Tg01[9j31Tg00jFj32Tg00U5j23Tg010@j47Tg01\Tj49Tg011]#8R0g00b^#0#0#0R1#0#0#0#6#5%61#5#:[R1g00[Mg00^Q#8f4R2f3R3f2R434p,4segsR5?123f6R6=234P0f0R7f7R8;46A1586f5R9?272'3'3X00P8A4869A1569R9A2283R8'3P4P9P8f1P7C7C7C9W2W4W3W1W5X71W6W0o"). Qed.

Lemma bytes_at_transport_lit : forall m m' X B A bs,
  call_ctx m m' X B -> bytes_at segs m A bs -> chks_lit B A (Z.of_nat (length bs)) = true -> bytes_at segs m' A bs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Ah31Bh42H0h52HBh62Hch72MUh82WMh91Xh:2bsh;1mh<2m'i001xp;1p;4p;3p;2p;7p;9g00ONj12Tg017Nj1<Tg017lj1;Tg0089j1=Tg00LFj1:Tg01\nj4@Tg01Y^j38Tg01[9j33Tg00jFj31Tg00U5R0j24Tg01Gcj40Tg018Oj26Tg018oj15Tg00k`j39Tg01^Jj7ATg01_ll9?Tg00V1j3>Tg00ZMf0R1g00Zm3>p=7g00b^#2#2#2R2#2#2#2#<#;%<2#;R2#=[R3g00[MR4g00^Q#:%:2f5R5f4R6f3R7f2R8C@g01aTg011]#:R9f7R:f6R;581p,4segsR<?3:;A1516'4'4X19P<P:P7P8C01627#59956#7P<f8R=P5P6C0[[P1f9R>=81=A3<>=A1:1;'4'4P0f1R?f:R@;8>A3<@>A1=?:'4P<f;RAP:P;C0162:#599>=#7P<f<R;P>P=C0[[P1A87;Af=R7=3<;A1A6@'4P0f>R0=3<7A1;5AP<f?R5PAP@C0162A#5997;#7P<f@R@P7P;C0[[P1A3<@5A15=0P<fBR=P0P7C01620#599@5#7P<PAfDfCP@P5P?P:P=PAfAP@1625#5P8P1FAM9?W6W0W5W8P?P1O2n2001000000120000000W0W7P?P1O2n2001000000120000000W0X19P?P1O2n2001000000120100000W4W:X24W3W9X<3W;o"). Qed.
Lemma bytes_at_transport_sb : forall m m' X B c bs,
  call_ctx m m' X B -> bytes_at segs m (X + c) bs -> chks_sb B c (Z.of_nat (length bs)) = true -> bytes_at segs m' (X + c) bs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Bh32H0h42HBh52Hch62MUh72WMh81Xh92bsh:1ch;1mh<2m'i001xp;1p;4p;3p;2p;7p;9g00ONj15Tg017Nj1=Tg017lj1<Tg0089j1>Tg00LFj1;Tg01\nj4BTg01Y^j39Tg01[9j33Tg00jFj34Tg00U5R0j22Tg00;mj20Tg01Gcj41Tg018Oj27Tg018oj16Tg0136j3:Tg014Qj7ATg01_ll9@Tg00V1j3?Tg00ZMf0R1g00Zm3?p=8g00b^#5#5#5R2#5#5#5#=#<%=2#<R2#>[R3g00[MR4g00^Q#;%;2f5R5f4R6f3R7f2R8CBg01aTg011]#;R9f7R:f6R;591p,4segsR<?3:;A4516'2'2X19P<P:1057P8C11727#69:56#8P<f8R=10:5P6C1[[P1f9R>=91=A3<>=A4:1;'2'2P0f1R?f:R@;9>A3<@>A4=?:'2P<f;RA10>:P;C1172:#69:>=#8P<f<R;10A>P=C1[[P1A97;Af=R7=3<;A4A6@'2P0f>R0=3<7A4;5AP<f?R5107AP@C1172A#69:7;#8P<f@R@1057P;C1[[P1A3<@5A45=0P<fBR=10@0P7C11720#69:@5#8P<PAfDfC10=@P5P?P:P=PAfAP@1725#6P8P1FAM9@W5W0W4W7P?P1O2n2001000000120000000W0W6P?P1O2n2001000000120000000W0X19P?P1O2n2001000000120100000W3W9X:4W2W8X<3W;o"). Qed.
Lemma bytes_at_transport_sb0 : forall m m' X B bs,
  call_ctx m m' X B -> bytes_at segs m X bs -> chks_sb B 0 (Z.of_nat (length bs)) = true -> bytes_at segs m' X bs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Bh32H0h42HBh52Hch62MUh72WMh81Xh92bsh:1mh;2m'i001xp;1p;4p;3p;2p;6p;9g00ONj12Tg017Nj1<Tg017lj1;Tg0089j1=Tg00LFj1:Tg01\nj4@Tg01Y^j38Tg01[9j33Tg00jFj31Tg00U5R0j24Tg01Gcj40Tg018Oj26Tg018oj15Tg0136j39Tg01anj6ATg01_ll9?Tg00V1j3>Tg00ZMf0R1g00Zm3>p=7g00b^#2#2#2R2#2#2#2#<#;%<2#;R2#=[R3g00[Mg00^Q#:%:2f4R4f3R5f2R6f1R7C@g01aTg011]#:R8f6R9f5R:581p,4segsR;?39:A1415'4'4X18P;P9P4P6C0g00cCR<1625#5594#7P;f7R=P9P4C0[[P1f8R>=81=A3;>=A191:'4'4P0f9R?=87>A3;?>A1=79'4P;f:R@P>P9C0162=#599><#7P;f;R9P@P>C0[[P1A859@f<R5=3;9A1@4?'4P0f=R0=3;5A19:@P;f>R:P5P@C01629#5995<#7P;f?R@P:P5C0[[P1A3;@:A1:>0P;fAR>P@P0C0162:#599@<#7P;P9fCfBP>P@P7P=P>P9f@162@#5P6P1EAM9?W5W0W4W7P7P1O2n2001000000120000000W0W6P7P1O2n2001000000120000000W0X18P7P1O2n2001000000120100000W3W9W2W8X;3W:o"). Qed.

Lemma rw_cells_transport_lit : forall m m' X B A cs,
  call_ctx m m' X B -> rw_cells segs m A cs -> chks_lit B A (Z.of_nat (cells_size cs)) = true -> rw_cells segs m' A cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Ah31Bh42H0h52HBh62Hch72MUh82WMh91Xh:2csh;1mh<2m'i001xp;1p;4p;3p;2p;7p;:g00ONj12Tg017Nj1<Tg017lj1;Tg0089j1=Tg00LFj1:Tg01\nj4@Tg01Y^j38Tg01[9j33Tg00jFj31Tg00U5R0j24Tg01:lj40Tg01<Ij16Tg018oj15Tg00k`j39Tg01^Jj7ATg01cPl:?Tg00V1j3>Tg00ZMf0R1g00Zm3>p=7g00b^#2#2#2R2#2#2#2#<#;%<2#;#=[R2g00[MR3g00^Q#:g01Af#:f5R4f4R5f3R6f2R7C@g01aTg011]#:R8f7R9f6R:581p,4segsR;?39:A1415'4'4X18P;P9P6P7C0%66#59945#7P;f8R<P4P5C0[[P1f9R==81<A3;=<A191:'4'4P0f1R>f:R?;8=A3;?=A1<>9'4P;f;R@P9P:C0%69#599=<#7P;f<R:P=P<C0[[P1A86:@f=R==3;:A1@5?'4P0f>R0=3;=A1:4@P;f?R4P@P?C0%6@#599=:#7P;f@R?P=P:C0[[P1A3;?4A14<0P;fBR<P0P=C0%60#599?4#7P;P@fDfCP?P4P>P9P6P<P@fAP?%64#5P7P1FAM:?W6W0W5W8P>P1O2n2001000000120000000W0W7P>P1O2n2001000000120000000W0X18P>P1O2n2001000000120100000W4W:X23W3W9X<2W;o"). Qed.
Lemma rw_cells_transport_sb : forall m m' X B c cs,
  call_ctx m m' X B -> rw_cells segs m (X + c) cs -> chks_sb B c (Z.of_nat (cells_size cs)) = true -> rw_cells segs m' (X + c) cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Bh32H0h42HBh52Hch62MUh72WMh81Xh91ch:2csh;1mh<2m'i001xp;1p;4p;3p;2p;7p;:g00ONj15Tg017Nj1=Tg017lj1<Tg0089j1>Tg00LFj1;Tg01\nj4BTg01Y^j39Tg01[9j33Tg00jFj34Tg00U5R0j22Tg00;mj20Tg01:lj41Tg01<Ij17Tg018oj16Tg0136j3:Tg014Qj7ATg01cPl:@Tg00V1j3?Tg00ZMf0R1g00Zm3?p=8g00b^#5#5#5R2#5#5#5#=#<%=2#<#>[R2g00[MR3g00^Q#;g01Af#;f5R4f4R5f3R6f2R7CBg01aTg011]#;R8f7R9f6R:591p,4segsR;?39:A4415'2'2X18P;P91046P7C1%76#69:45#8P;f8R<1094P5C1[[P1f9R==91<A3;=<A491:'2'2P0f1R>f:R?;9=A3;?=A4<>9'2P;f;R@10=9P:C1%79#69:=<#8P;f<R:10@=P<C1[[P1A96:@f=R==3;:A4@5?'2P0f>R0=3;=A4:4@P;f?R410=@P?C1%7@#69:=:#8P;f@R?104=P:C1[[P1A3;?4A44<0P;fBR<10?0P=C1%70#69:?4#8P;P@fDfC10<?P4P>P9P6P<P@fAP?%74#6P7P1FAM:@W5W0W4W7P>P1O2n2001000000120000000W0W6P>P1O2n2001000000120000000W0X18P>P1O2n2001000000120100000W3W:X93W2W8X<2W;o"). Qed.
Lemma rw_cells_transport_sb0 : forall m m' X B cs,
  call_ctx m m' X B -> rw_cells segs m X cs -> chks_sb B 0 (Z.of_nat (cells_size cs)) = true -> rw_cells segs m' X cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Bh32H0h42HBh52Hch62MUh72WMh81Xh92csh:1mh;2m'i001xp;1p;4p;3p;2p;6p;:g00ONj12Tg017Nj1<Tg017lj1;Tg0089j1=Tg00LFj1:Tg01\nj4@Tg01Y^j38Tg01[9j33Tg00jFj31Tg00U5R0j24Tg01:lj40Tg01<Ij16Tg018oj15Tg0136j39Tg01anj6ATg01cPl:?Tg00V1j3>Tg00ZMf0R1g00Zm3>p=7g00b^#2#2#2R2#2#2#2#<#;%<2#;#=[R2g00[Mg00^Q#:g01Af#:f4R3f3R4f2R5f1R6C@g01aTg011]#:R7f6R8f5R9581p,4segsR:?389A1314'4'4X17P:P8P3P5C0g00cCR;%64#5593#7P:f7R<P8P3C0[[P1f8R==81<A3:=<A1819'4'4P0f9R>=86=A3:>=A1<68'4P:f:R?P=P8C0%6<#599=;#7P:f;R8P?P=C0[[P1A848?f<R@=3:8A1?3>'4P0f=R0=3:@A189?P:f>R9P@P?C0%68#599@;#7P:f?R?P9P@C0[[P1A3:?9A19=0P:fAR=P?P0C0%69#599?;#7P:P8fCfBP=P?P6P<P4P=P8f@%6?#5P5P1EAM:?W5W0W4W7P6P1O2n2001000000120000000W0W6P6P1O2n2001000000120000000W0X17P6P1O2n2001000000120100000W3W9W2W8X;2W:o"). Qed.

Lemma ro_cells_transport_lit : forall m m' X B A cs,
  call_ctx m m' X B -> ro_cells segs m A cs -> chks_lit B A (Z.of_nat (cells_size cs)) = true -> ro_cells segs m' A cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Ah31Bh42H0h52HBh62Hch72MUh82WMh91Xh:2csh;1mh<2m'i001xp;1p;4p;3p;2p;7p;9g00ONj12Tg017Nj1<Tg017lj1;Tg0089j1=Tg00LFj1:Tg01\nj4@Tg01Y^j38Tg01[9j33Tg00jFj31Tg00U5R0j24Tg01Dcj40Tg01<Ij16Tg018oj15Tg00k`j39Tg01^Jj7ATg01e8l9?Tg00V1j3>Tg00ZMf0R1g00Zm3>p=7g00b^#2#2#2R2#2#2#2#<#;%<2#;#=[R2g00[MR3g00^Q#:g01Af#:f5R4f4R5f3R6f2R7C@g01aTg011]#:R8f7R9f6R:581p,4segsR;?39:A1415'4'4X18P;P9P6P7C0%66#59945#7P;f8R<P4P5C0[[P1f9R==81<A3;=<A191:'4'4P0f1R>f:R?;8=A3;?=A1<>9'4P;f;R@P9P:C0%69#599=<#7P;f<R:P=P<C0[[P1A86:@f=R6=3;:A1@5?'4P0f>R0=3;6A1:4@P;f?R4P@P?C0%6@#5996:#7P;f@R?P6P:C0[[P1A3;?4A14<0P;fBR<P0P6C0%60#599?4#7P;P@fDfCP?P4P>P9P<P@fAP?%64#5P7P1FAM9?W6W0W5W8P>P1O2n2001000000120000000W0W7P>P1O2n2001000000120000000W0X18P>P1O2n2001000000120100000W4W:X23W3W9X<2W;o"). Qed.
Lemma ro_cells_transport_sb : forall m m' X B c cs,
  call_ctx m m' X B -> ro_cells segs m (X + c) cs -> chks_sb B c (Z.of_nat (cells_size cs)) = true -> ro_cells segs m' (X + c) cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Bh32H0h42HBh52Hch62MUh72WMh81Xh91ch:2csh;1mh<2m'i001xp;1p;4p;3p;2p;7p;9g00ONj15Tg017Nj1=Tg017lj1<Tg0089j1>Tg00LFj1;Tg01\nj4BTg01Y^j39Tg01[9j33Tg00jFj34Tg00U5R0j22Tg00;mj20Tg01Dcj41Tg01<Ij17Tg018oj16Tg0136j3:Tg014Qj7ATg01e8l9@Tg00V1j3?Tg00ZMf0R1g00Zm3?p=8g00b^#5#5#5R2#5#5#5#=#<%=2#<#>[R2g00[MR3g00^Q#;g01Af#;f5R4f4R5f3R6f2R7CBg01aTg011]#;R8f7R9f6R:591p,4segsR;?39:A4415'2'2X18P;P91046P7C1%76#69:45#8P;f8R<1094P5C1[[P1f9R==91<A3;=<A491:'2'2P0f1R>f:R?;9=A3;?=A4<>9'2P;f;R@10=9P:C1%79#69:=<#8P;f<R:10@=P<C1[[P1A96:@f=R6=3;:A4@5?'2P0f>R0=3;6A4:4@P;f?R4106@P?C1%7@#69:6:#8P;f@R?1046P:C1[[P1A3;?4A44<0P;fBR<10?0P6C1%70#69:?4#8P;P@fDfC10<?P4P>P9P<P@fAP?%74#6P7P1FAM9@W5W0W4W7P>P1O2n2001000000120000000W0W6P>P1O2n2001000000120000000W0X18P>P1O2n2001000000120100000W3W:X93W2W8X<2W;o"). Qed.
Lemma ro_cells_transport_sb0 : forall m m' X B cs,
  call_ctx m m' X B -> ro_cells segs m X cs -> chks_sb B 0 (Z.of_nat (cells_size cs)) = true -> ro_cells segs m' X cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Bh32H0h42HBh52Hch62MUh72WMh81Xh92csh:1mh;2m'i001xp;1p;4p;3p;2p;6p;9g00ONj12Tg017Nj1<Tg017lj1;Tg0089j1=Tg00LFj1:Tg01\nj4@Tg01Y^j38Tg01[9j33Tg00jFj31Tg00U5R0j24Tg01Dcj40Tg01<Ij16Tg018oj15Tg0136j39Tg01anj6ATg01e8l9?Tg00V1j3>Tg00ZMf0R1g00Zm3>p=7g00b^#2#2#2R2#2#2#2#<#;%<2#;#=[R2g00[Mg00^Q#:g01Af#:f4R3f3R4f2R5f1R6C@g01aTg011]#:R7f6R8f5R9581p,4segsR:?389A1314'4'4X17P:P8P3P5C0g00cCR;%64#5593#7P:f7R<P8P3C0[[P1f8R==81<A3:=<A1819'4'4P0f9R>=86=A3:>=A1<68'4P:f:R?P=P8C0%6<#599=;#7P:f;R8P?P=C0[[P1A848?f<R4=3:8A1?3>'4P0f=R0=3:4A189?P:f>R9P4P?C0%68#5994;#7P:f?R?P9P4C0[[P1A3:?9A19=0P:fAR=P?P0C0%69#599?;#7P:P8fCfBP=P?P6P<P=P8f@%6?#5P5P1EAM9?W5W0W4W7P6P1O2n2001000000120000000W0W6P6P1O2n2001000000120000000W0X17P6P1O2n2001000000120100000W3W9W2W8X;2W:o"). Qed.

Lemma u8arr_transport_lit : forall m m' X B A xs,
  call_ctx m m' X B -> u8arr segs m A xs -> chks_lit B A (Z.of_nat (length xs)) = true -> u8arr segs m' A xs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Ah31Bh42H0h52HBh62Hch72MUh82WMh91Xh:1mh;2m'h<2xsi001xp;1p;4p;3p;2p;7p;:g00ONj12Tg017Nj1<Tg017lj1;Tg0089j1=Tg00LFj1:Tg01\nj4@Tg01Y^j38Tg01[9j33Tg00jFj31Tg00U5R0j24Tg01Jgj40Tg018Oj26Tg018oj15Tg00k`j39Tg01^Jj7ATg01f`l:?Tg00V1j3>Tg00ZMf0R1g00Zm3>p=7g00b^#2#2#2R2#2#2#2#<#;%<2#;R2#=[R3g00[MR4g00^Q#:%:2f5R5f4R6f3R7f2R8C@g01aTg011]#:R9f7R:f6R;581p,4segsR<?3:;A1516'4'4X19P<P:P7P8C01627#59956#7P<f8R=P5P6C0[[P1f9R>=81=A3<>=A1:1;'4'4P0f1R?f:R@;8>A3<@>A1=?:'4P<f;RAP:P;C0162:#599>=#7P<f<R;P>P=C0[[P1A87;Af=R>=3<;A1A6@'4P0f>R0=3<>A1;5AP<f?R5PAP@C0162A#599>;#7P<f@R@P>P;C0[[P1A3<@5A15=0P<fBR=P0P>C01620#599@5#7P<PAfDfCP@P5P?P:P7P=PAfAP@1625#5P8P1FAM:?W6W0W5W8P?P1O2n2001000000120000000W0W7P?P1O2n2001000000120000000W0X19P?P1O2n2001000000120100000W4W<X24W3W9X;3W:o"). Qed.
Lemma u8arr_transport_sb : forall m m' X B c xs,
  call_ctx m m' X B -> u8arr segs m (X + c) xs -> chks_sb B c (Z.of_nat (length xs)) = true -> u8arr segs m' (X + c) xs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Bh32H0h42HBh52Hch62MUh72WMh81Xh91ch:1mh;2m'h<2xsi001xp;1p;4p;3p;2p;7p;:g00ONj15Tg017Nj1=Tg017lj1<Tg0089j1>Tg00LFj1;Tg01\nj4BTg01Y^j39Tg01[9j33Tg00jFj34Tg00U5R0j22Tg00;mj20Tg01Jgj41Tg018Oj27Tg018oj16Tg0136j3:Tg014Qj7ATg01f`l:@Tg00V1j3?Tg00ZMf0R1g00Zm3?p=8g00b^#5#5#5R2#5#5#5#=#<%=2#<R2#>[R3g00[MR4g00^Q#;%;2f5R5f4R6f3R7f2R8CBg01aTg011]#;R9f7R:f6R;591p,4segsR<?3:;A4516'2'2X19P<P:1057P8C11727#69:56#8P<f8R=10:5P6C1[[P1f9R>=91=A3<>=A4:1;'2'2P0f1R?f:R@;9>A3<@>A4=?:'2P<f;RA10>:P;C1172:#69:>=#8P<f<R;10A>P=C1[[P1A97;Af=R>=3<;A4A6@'2P0f>R0=3<>A4;5AP<f?R510>AP@C1172A#69:>;#8P<f@R@105>P;C1[[P1A3<@5A45=0P<fBR=10@0P>C11720#69:@5#8P<PAfDfC10=@P5P?P:P7P=PAfAP@1725#6P8P1FAM:@W5W0W4W7P?P1O2n2001000000120000000W0W6P?P1O2n2001000000120000000W0X19P?P1O2n2001000000120100000W3W<X94W2W8X;3W:o"). Qed.
Lemma u8arr_transport_sb0 : forall m m' X B xs,
  call_ctx m m' X B -> u8arr segs m X xs -> chks_sb B 0 (Z.of_nat (length xs)) = true -> u8arr segs m' X xs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Bh32H0h42HBh52Hch62MUh72WMh81Xh91mh:2m'h;2xsi001xp;1p;4p;3p;2p;6p;:g00ONj12Tg017Nj1<Tg017lj1;Tg0089j1=Tg00LFj1:Tg01\nj4@Tg01Y^j38Tg01[9j33Tg00jFj31Tg00U5R0j24Tg01Jgj40Tg018Oj26Tg018oj15Tg0136j39Tg01anj6ATg01f`l:?Tg00V1j3>Tg00ZMf0R1g00Zm3>p=7g00b^#2#2#2R2#2#2#2#<#;%<2#;R2#=[R3g00[Mg00^Q#:%:2f4R4f3R5f2R6f1R7C@g01aTg011]#:R8f6R9f5R:581p,4segsR;?39:A1415'4'4X18P;P9P4P6C0g00cCR<1625#5594#7P;f7R=P9P4C0[[P1f8R>=81=A3;>=A191:'4'4P0f9R?=87>A3;?>A1=79'4P;f:R@P>P9C0162=#599><#7P;f;R9P@P>C0[[P1A859@f<RA=3;9A1@4?'4P0f=R0=3;AA19:@P;f>R:PAP@C01629#599A<#7P;f?R@P:PAC0[[P1A3;@:A1:>0P;fAR>P@P0C0162:#599@<#7P;P9fCfBP>P@P7P=P5P>P9f@162@#5P6P1EAM:?W5W0W4W7P7P1O2n2001000000120000000W0W6P7P1O2n2001000000120000000W0X18P7P1O2n2001000000120100000W3W;W2W8X:3W9o"). Qed.

Lemma u32arr_transport_lit : forall m m' X B A ws,
  call_ctx m m' X B -> u32arr segs m A ws -> chks_lit B A (4 * Z.of_nat (length ws)) = true -> u32arr segs m' A ws.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Ah31Bh42H0h52HBh62Hch72MUh82WMh91Xh:1mh;2m'h<2wsi001xp;1p;4p;3p;2p;7p;:g00ONj12Tg017Nj1=Tg017lj1<Tg0089j1?Tg00LFj1;Tg01\nj4CTg01Y^j38Tg01[9j33Tg00jFj34Tg00U5R0j21Tg01M_j40Tg016Sj1>Tg018Oj26Tg018oj17Tg01O9j25Tg00k`j39Tg01^Jj7BTg01hCl:ATg00V1j3@Tg00ZMf0R1g00Zm3@p=:g00b^#2#2R2#2R3#2#2#2#=#<R4%=3#<#?[R3g00[MR5g00^Q#;%;4f5R6f4R7f3R8f2R9CCg01aTg011]#;R:f7R;f6R<581p,4segsR=?3;<A4617'1'1X1:P=P;P8P9C0%>2R21648#7'59967#:P=f8R>P6P7C0[[P1f9R?=81>A3=?>A4;1<'1'1P0f1R@f:RA;8?A3=A?A4>@;'1P=f;RBP;P<C0164;#7,5299?>#:P=f<R<P?P>C0[[P1A88<Bf=R?=3=<A4B7A'1P0f>R0=3=?A4<6BP=f?R6PBPAC0164B#7,5299?<#:P=f@RAP?P<C0[[P1A3=A6A46>0P=fBR>P0P?C01640#7,5299A6#:P=PBfDfCPAP6P@P;P8P>PBfAPA1646#7,52P9P1FBM:AW6W0W5W8P@P1O2n2001000000120000000W0W7P@P1O2n2001000000120000000W0X1:P@P1O2n2001000000120100000W4W<X25W3W9X;3W:o"). Qed.
Lemma u32arr_transport_sb : forall m m' X B c ws,
  call_ctx m m' X B -> u32arr segs m (X + c) ws -> chks_sb B c (4 * Z.of_nat (length ws)) = true -> u32arr segs m' (X + c) ws.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Bh32H0h42HBh52Hch62MUh72WMh81Xh91ch:1mh;2m'h<2wsi001xp;1p;4p;3p;2p;7p;:g00ONj13Tg017Nj1>Tg017lj1=Tg0089j1@Tg00LFj1<Tg01\nj4DTg01Y^j3:Tg01[9j32Tg00jFj34Tg00U5R0j25Tg00;mj20Tg01M_j41Tg016Sj1?Tg018Oj28Tg018oj16Tg01O9j27Tg0136j3;Tg014Qj7CTg01hCl:BTg00V1j3ATg00ZMf0R1g00Zm3Ap=9g00b^#3#3R2#3R3#3#3#3#>#=R4%>3#=#@[R3g00[MR5g00^Q#<%<4f5R6f4R7f3R8f2R9CDg01aTg011]#<R:f7R;f6R<5:1p,4segsR=?2;<A4617'5'5X1:P=P;1068P9C1%?2R21848#6'79;67#9P=f8R>10;6P7C1[[P1f9R?=:1>A2=?>A4;1<'5'5P0f1R@f:RA;:?A2=A?A4>@;'5P=f;RB10?;P<C1184;#6,729;?>#9P=f<R<10B?P>C1[[P1A:8<Bf=R?=2=<A4B7A'5P0f>R0=2=?A4<6BP=f?R610?BPAC1184B#6,729;?<#9P=f@RA106?P<C1[[P1A2=A6A46>0P=fBR>10A0P?C11840#6,729;A6#9P=PBfDfC10>AP6P@P;P8P>PBfAPA1846#6,72P9P1FCM:BW5W0W4W7P@P1O2n2001000000120000000W0W6P@P1O2n2001000000120000000W0X1:P@P1O2n2001000000121100000W3W<X95W2W8X;3W:o"). Qed.
Lemma u32arr_transport_sb0 : forall m m' X B ws,
  call_ctx m m' X B -> u32arr segs m X ws -> chks_sb B 0 (4 * Z.of_nat (length ws)) = true -> u32arr segs m' X ws.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Bh32H0h42HBh52Hch62MUh72WMh81Xh91mh:2m'h;2wsi001xp;1p;4p;3p;2p;6p;:g00ONj12Tg017Nj1=Tg017lj1<Tg0089j1?Tg00LFj1;Tg01\nj4CTg01Y^j38Tg01[9j33Tg00jFj34Tg00U5R0j21Tg01M_j40Tg016Sj1>Tg018Oj26Tg018oj17Tg01O9j25Tg0136j39Tg01anj6BTg01hCl:ATg00V1j3@Tg00ZMf0R1g00Zm3@p=:g00b^#2#2R2#2R3#2#2#2#=#<R4%=3#<#?[R3g00[Mg00^Q#;%;4f4R5f3R6f2R7f1R8CCg01aTg011]#;R9f6R:f5R;581p,4segsR<?3:;A4516'1'1X19P<P:P5P7C0g00cCR=%>2R21646#7'5595#:P<f7R>P:P5C0[[P1f8R?=81>A3<?>A4:1;'1'1P0f9R@=88?A3<@?A4>8:'1P<f:RAP?P:C0164>#7,5299?=#:P<f;R:PAP?C0[[P1A86:Af<RB=3<:A4A5@'1P0f=R0=3<BA4:;AP<f>R;PBPAC0164:#7,5299B=#:P<f?RAP;PBC0[[P1A3<A;A4;?0P<fAR?PAP0C0164;#7,5299A=#:P<P:fCfBP?PAP8P>P6P?P:f@164A#7,52P7P1EBM:AW5W0W4W7P8P1O2n2001000000120000000W0W6P8P1O2n2001000000120000000W0X19P8P1O2n2001000000120100000W3W;W2W8X:3W9o"). Qed.

Lemma u64arr_transport_lit : forall m m' X B A ws,
  call_ctx m m' X B -> u64arr segs m A ws -> chks_lit B A (8 * Z.of_nat (length ws)) = true -> u64arr segs m' A ws.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Ah31Bh42H0h52HBh62Hch72MUh82WMh91Xh:1mh;2m'h<2wsi001xp;1p;4p;3p;2p;7p;:g00ONj12Tg017Nj1=Tg017lj1<Tg0089j1?Tg00LFj1;Tg01\nj4CTg01Y^j38Tg01[9j33Tg00jFj34Tg00U5R0j21Tg01Q6j40Tg016Sj1>Tg018Oj26Tg018oj17Tg01O9j25Tg00k`j39Tg01^Jj7BTg01igl:ATg00V1j3@Tg00ZMf0R1g00Zm3@p=:g00b^#2#2#2R2#2#2#2#=#<R3%=2#<#?[R4g00[MR5g00^Q#;%;3f5R6f4R7f3R8f2R9CCg01aTg011]#;R:f7R;f6R<581p,4segsR=?3;<A4617'1'1X1:P=P;P8P9C0%>2R21638#7'59967#:P=f8R>P6P7C0[[P1f9R?=81>A3=?>A4;1<'1'1P0f1R@f:RA;8?A3=A?A4>@;'1P=f;RBP;P<C0163;#7,5299?>#:P=f<R<P?P>C0[[P1A88<Bf=R?=3=<A4B7A'1P0f>R0=3=?A4<6BP=f?R6PBPAC0163B#7,5299?<#:P=f@RAP?P<C0[[P1A3=A6A46>0P=fBR>P0P?C01630#7,5299A6#:P=PBfDfCPAP6P@P;P8P>PBfAPA1636#7,52P9P1FBM:AW6W0W5W8P@P1O2n2001000000120000000W0W7P@P1O2n2001000000120000000W0X1:P@P1O2n2001000000121100000W4W<X25W3W9X;4W:o"). Qed.
Lemma u64arr_transport_sb : forall m m' X B c ws,
  call_ctx m m' X B -> u64arr segs m (X + c) ws -> chks_sb B c (8 * Z.of_nat (length ws)) = true -> u64arr segs m' (X + c) ws.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Bh32H0h42HBh52Hch62MUh72WMh81Xh91ch:1mh;2m'h<2wsi001xp;1p;4p;3p;2p;7p;:g00ONj13Tg017Nj1>Tg017lj1=Tg0089j1@Tg00LFj1<Tg01\nj4DTg01Y^j3:Tg01[9j32Tg00jFj34Tg00U5R0j25Tg00;mj20Tg01Q6j41Tg016Sj1?Tg018Oj28Tg018oj16Tg01O9j27Tg0136j3;Tg014Qj7CTg01igl:BTg00V1j3ATg00ZMf0R1g00Zm3Ap=9g00b^#3#3#3R2#3#3#3#>#=R3%>2#=#@[R4g00[MR5g00^Q#<%<3f5R6f4R7f3R8f2R9CDg01aTg011]#<R:f7R;f6R<5:1p,4segsR=?2;<A4617'5'5X1:P=P;1068P9C1%?2R21838#6'79;67#9P=f8R>10;6P7C1[[P1f9R?=:1>A2=?>A4;1<'5'5P0f1R@f:RA;:?A2=A?A4>@;'5P=f;RB10?;P<C1183;#6,729;?>#9P=f<R<10B?P>C1[[P1A:8<Bf=R?=2=<A4B7A'5P0f>R0=2=?A4<6BP=f?R610?BPAC1183B#6,729;?<#9P=f@RA106?P<C1[[P1A2=A6A46>0P=fBR>10A0P?C11830#6,729;A6#9P=PBfDfC10>AP6P@P;P8P>PBfAPA1836#6,72P9P1FCM:BW5W0W4W7P@P1O2n2001000000120000000W0W6P@P1O2n2001000000120000000W0X1:P@P1O2n2001000000121100000W3W<X95W2W8X;4W:o"). Qed.
Lemma u64arr_transport_sb0 : forall m m' X B ws,
  call_ctx m m' X B -> u64arr segs m X ws -> chks_sb B 0 (8 * Z.of_nat (length ws)) = true -> u64arr segs m' X ws.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Bh32H0h42HBh52Hch62MUh72WMh81Xh91mh:2m'h;2wsi001xp;1p;4p;3p;2p;6p;:g00ONj12Tg017Nj1=Tg017lj1<Tg0089j1?Tg00LFj1;Tg01\nj4CTg01Y^j38Tg01[9j33Tg00jFj34Tg00U5R0j21Tg01Q6j40Tg016Sj1>Tg018Oj26Tg018oj17Tg01O9j25Tg0136j39Tg01anj6BTg01igl:ATg00V1j3@Tg00ZMf0R1g00Zm3@p=:g00b^#2#2#2R2#2#2#2#=#<R3%=2#<#?[R4g00[Mg00^Q#;%;3f4R5f3R6f2R7f1R8CCg01aTg011]#;R9f6R:f5R;581p,4segsR<?3:;A4516'1'1X19P<P:P5P7C0g00cCR=%>2R21636#7'5595#:P<f7R>P:P5C0[[P1f8R?=81>A3<?>A4:1;'1'1P0f9R@=88?A3<@?A4>8:'1P<f:RAP?P:C0163>#7,5299?=#:P<f;R:PAP?C0[[P1A86:Af<RB=3<:A4A5@'1P0f=R0=3<BA4:;AP<f>R;PBPAC0163:#7,5299B=#:P<f?RAP;PBC0[[P1A3<A;A4;?0P<fAR?PAP0C0163;#7,5299A=#:P<P:fCfBP?PAP8P>P6P?P:f@163A#7,52P7P1EBM:AW5W0W4W7P8P1O2n2001000000120000000W0W6P8P1O2n2001000000120000000W0X19P8P1O2n2001000000121100000W3W;W2W8X:4W9o"). Qed.

Lemma u8ro_transport_lit : forall m m' X B A xs,
  call_ctx m m' X B -> u8ro segs m A xs -> chks_lit B A (Z.of_nat (length xs)) = true -> u8ro segs m' A xs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Ah31Bh42H0h52HBh62Hch72MUh82WMh91Xh:1mh;2m'h<2xsi001xp;1p;4p;3p;2p;7p;9g00ONj12Tg017Nj1<Tg017lj1;Tg0089j1=Tg00LFj1:Tg01\nj4@Tg01Y^j38Tg01[9j33Tg00jFj31Tg00U5R0j24Tg01T0j40Tg018Oj26Tg018oj15Tg00k`j39Tg01^Jj7ATg01kKl9?Tg00V1j3>Tg00ZMf0R1g00Zm3>p=7g00b^#2#2#2R2#2#2#2#<#;%<2#;R2#=[R3g00[MR4g00^Q#:%:2f5R5f4R6f3R7f2R8C@g01aTg011]#:R9f7R:f6R;581p,4segsR<?3:;A1516'4'4X19P<P:P7P8C01627#59956#7P<f8R=P5P6C0[[P1f9R>=81=A3<>=A1:1;'4'4P0f1R?f:R@;8>A3<@>A1=?:'4P<f;RAP:P;C0162:#599>=#7P<f<R;P>P=C0[[P1A87;Af=R7=3<;A1A6@'4P0f>R0=3<7A1;5AP<f?R5PAP@C0162A#5997;#7P<f@R@P7P;C0[[P1A3<@5A15=0P<fBR=P0P7C01620#599@5#7P<PAfDfCP@P5P?P:P=PAfAP@1625#5P8P1FAM9?W6W0W5W8P?P1O2n2001000000120000000W0W7P?P1O2n2001000000120000000W0X19P?P1O2n2001000000120100000W4W<X24W3W9X;3W:o"). Qed.
Lemma u8ro_transport_sb : forall m m' X B c xs,
  call_ctx m m' X B -> u8ro segs m (X + c) xs -> chks_sb B c (Z.of_nat (length xs)) = true -> u8ro segs m' (X + c) xs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Bh32H0h42HBh52Hch62MUh72WMh81Xh91ch:1mh;2m'h<2xsi001xp;1p;4p;3p;2p;7p;9g00ONj15Tg017Nj1=Tg017lj1<Tg0089j1>Tg00LFj1;Tg01\nj4BTg01Y^j39Tg01[9j33Tg00jFj34Tg00U5R0j22Tg00;mj20Tg01T0j41Tg018Oj27Tg018oj16Tg0136j3:Tg014Qj7ATg01kKl9@Tg00V1j3?Tg00ZMf0R1g00Zm3?p=8g00b^#5#5#5R2#5#5#5#=#<%=2#<R2#>[R3g00[MR4g00^Q#;%;2f5R5f4R6f3R7f2R8CBg01aTg011]#;R9f7R:f6R;591p,4segsR<?3:;A4516'2'2X19P<P:1057P8C11727#69:56#8P<f8R=10:5P6C1[[P1f9R>=91=A3<>=A4:1;'2'2P0f1R?f:R@;9>A3<@>A4=?:'2P<f;RA10>:P;C1172:#69:>=#8P<f<R;10A>P=C1[[P1A97;Af=R7=3<;A4A6@'2P0f>R0=3<7A4;5AP<f?R5107AP@C1172A#69:7;#8P<f@R@1057P;C1[[P1A3<@5A45=0P<fBR=10@0P7C11720#69:@5#8P<PAfDfC10=@P5P?P:P=PAfAP@1725#6P8P1FAM9@W5W0W4W7P?P1O2n2001000000120000000W0W6P?P1O2n2001000000120000000W0X19P?P1O2n2001000000120100000W3W<X94W2W8X;3W:o"). Qed.
Lemma u8ro_transport_sb0 : forall m m' X B xs,
  call_ctx m m' X B -> u8ro segs m X xs -> chks_sb B 0 (Z.of_nat (length xs)) = true -> u8ro segs m' X xs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01Hh11Wh21Bh32H0h42HBh52Hch62MUh72WMh81Xh91mh:2m'h;2xsi001xp;1p;4p;3p;2p;6p;9g00ONj12Tg017Nj1<Tg017lj1;Tg0089j1=Tg00LFj1:Tg01\nj4@Tg01Y^j38Tg01[9j33Tg00jFj31Tg00U5R0j24Tg01T0j40Tg018Oj26Tg018oj15Tg0136j39Tg01anj6ATg01kKl9?Tg00V1j3>Tg00ZMf0R1g00Zm3>p=7g00b^#2#2#2R2#2#2#2#<#;%<2#;R2#=[R3g00[Mg00^Q#:%:2f4R4f3R5f2R6f1R7C@g01aTg011]#:R8f6R9f5R:581p,4segsR;?39:A1415'4'4X18P;P9P4P6C0g00cCR<1625#5594#7P;f7R=P9P4C0[[P1f8R>=81=A3;>=A191:'4'4P0f9R?=87>A3;?>A1=79'4P;f:R@P>P9C0162=#599><#7P;f;R9P@P>C0[[P1A859@f<R5=3;9A1@4?'4P0f=R0=3;5A19:@P;f>R:P5P@C01629#5995<#7P;f?R@P:P5C0[[P1A3;@:A1:>0P;fAR>P@P0C0162:#599@<#7P;P9fCfBP>P@P7P=P>P9f@162@#5P6P1EAM9?W5W0W4W7P7P1O2n2001000000120000000W0W6P7P1O2n2001000000120000000W0X18P7P1O2n2001000000120100000W3W;W2W8X:3W9o"). Qed.

End WithSegs.

Lemma munch_write_h : forall W m0 m a bs X b,
  store_ctx a (Z.of_nat (length bs)) X b -> munch W m0 m -> inside W a (Z.of_nat (length bs)) ->
  munch W m0 (write_to_mem m (wa a) bs).
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) [] "h01Hh12H0h22Hah32Hbh43Hinh52Hlh61Wh71Xh81ah91bh:2bsh;1mh<2m0p;1p;4p;2p;3p;9g00LFj1<Tg00ONj11Tg017Nj19Tg017lj17Tg0089j1CTg019Oj4?Tg007]j22Tg00;mj23Tg016Sj18Tg0171j2>Tg004ij45Tg00U5R0j2:Tg01Y^j34Tg01lmj36Tg01=ij1=Tg01??j3;Tg01nIl9BTg018Oj2ATg018oj1@Tf1R1f0R2'A#@p=0g011]#<g00b^#1R3#1#1R4#1#1#1R5#9#7%94#7R4#C[R6g00[MR7%<4g00^Qf3R8f2R9,04P1P2C?P0g00cCR:f4R;'21048,3;R<%83%85'>R5'2P9P;P<P1C5':f8R<f7R9f6R334f9R=f5R>,04763f:R?%=9=;<374=[[P212:31043,39R:/25P>P9P:P;C5':P01049,3<R0/25P3P<P0P>C5f<R>f;R0;4?f=R3104=R;76?f>R:%=0=;>?743[[P213?;/25P=P0104?,30P<C5f?R<?4:3f@R0104>763fAP0P<P:P3P1P9P8P2M9BW4W0W3W5P1P2O2n2001000000120000000W0W2P1P2O2n2001000000120000000W1W9X77W:W8X;6W<W6o"). Qed.

Lemma store_lb_of_bound : forall A sz k n,
  (0 <= A /\ A + sz <= 2^64)%Z -> andb (Z.leb 0 k) (Z.leb (k + n) sz) = true -> (0 <= A + k)%Z.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) [] "h02Hch11Hh21nh32Hah46__sat4h54__x1h64__x2h72b1h82b2h91mh:1Ah;2H1h<2H2h=2_Hh>7__arithh?4__ffh@6__sat3hA8__varmaphB5__withC1khD2szp;2p;1p;3p;4p;7p;8g00;mj23Tg00ONj15Tg016Sj1;Tg0171j2[Tg007]j24Tg00U5R0j26Tg00GUj21Tg00H2j27Tg00UPj2ETg00I2j2CTg01ojj2BTg020Rj2ATg020nj3VTg021Rj2UTg00R?j2?Tg00IRj1>Tg00J1j29Tg00VKj3=Tg00JZj2PTg00KFj1OTg00Kfj3MTg00LFj1LTg00Lfj2KTg00MDj1ITg00W4j4HTg00Mbj1GTg00N@j1FTg00icj2JTg00Nkj2<Tg00Q;j1DTg00P3j3NTg00Q]j2QTg00RYj2RTg00SEj3STg00Sdj4TTg00V1j3ZTg00WRj4YTg00X=j7XTg00Yij8WTg00cCR1f0R2'4p=2g00ZMR3g00ZmR47Z2p=0g00[MR5f1R6g00]JP2CYp=:P6g00[kR7g00\JR8P8g00\jR9P2g00^1FXp=8f3R:P7P8P8P9f2R7P6P2GWp=@%2:13:7R;g00b^R<#5R=#;R>%5=#5#5#5#5#;R?'[R@'4'6P0f4RA#213A:/4@111:11;A'7#0f6R;/3A#2[P2%2;f7RB/3;/4@111;f5,3;/1B'7#0P01762#0%07R;%06RC'6[RD%02,6C1776#0RC[%0:/6;\C1E62P6n2001000000120000000X83X73PD^83^73P2f8RD,11RC13DBf9RB'1R;P6O3%0C%0;'6P0111B#013BDf:RB'1#0f<RD/3B#2P2f;RB,11#013DBf='1#0P01162#01476[R014621176#0RB[14:7\B1C62P6n2001000000120000000X95X25P0^95^25P2P1f>R0P7O3%201B>?1A1>RB%2?1A1@[RD[%2>R;g00_kRCAV>?6UW3%2@\C^3;P6g02231U1>'?PBeO1PDg00`gRDg00aSRB#>R>#>,95195>195B5=55=5g00b2'P%OD3M%LDP51K57P6%I5CH%G5%F5RD1J51RB1<5=R=':,8D%D8R8PD1<5<R<,:B,8DP8AN5<=,:B,8DC@C@1QD9P2P71?341R27#0dAS516CTb?bAbBX55X65%26R1137:#2\1[^55^65P2fCfEPAP0O4b>b4b@b4b0b1W=W0P6P2O2n2001000000121000000b0b1W0W<W;P6P2O2n2001000000121000000W1X25XC5XD5X:5o"). Qed.
Lemma store_ub_of_bound : forall A sz k n,
  (0 <= A /\ A + sz <= 2^64)%Z -> andb (Z.leb 0 k) (Z.leb (k + n) sz) = true -> (A + k + n <= 2^64)%Z.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) [] "h02Hch11Hh21nh32Hah46__sat4h54__x1h64__x2h74__x3h84__x4h92b1h:2b2h;1mh<1Ah=2H1h>2H2h?2_Hh@7__arithhA4__ffhB6__sat3hC8__varmaphD5__withE1khF2szp;2p;1p;3p;4p;7p;8g00;mj21Tg00ONj15Tg016Sj1=Tg0171j2^Tg007]j22Tg00U5R0j26Tg00GUj23Tg00H2j27Tg00UPj2GTg00I2j2FTg01ojj2ETg020Rj2DTg020nj3VTg021Rj2UTg00R?j2BTg00IRj1ATg00J1j2;Tg00VKj3@Tg00JZj2STg00KFj1RTg00Kfj3MTg00LFj1LTg00Lfj2?Tg00MDj1JTg00W4j4>Tg00Mbj1ITg00N@j1HTg00Nkj28Tg00PVj1KTg00P3j39Tg00Q;j1NTg00icj2OTg017Nj1PTg022Yj3QTg00Q]j2TTg00RYj2]Tg00SEj3\Tg00Sdj4[Tg00V1j3WTg00WRj4XTg00X=j7YTg00Yij8ZTg00cCR1f0R2'2p=4g00ZMR3g00ZmR47W2p=0g00[MR5f1R6g00]JP2CXp=:P6g00[kR7g00\JR8P8g00\jR9P2g00^1FYp=<f3R:P7P8P8P9f2R7P6P2GZp=C%4:11:7R;g00b^R<#5R=#=R>%5=R?#5#5#5#5R@#=RA'^RB'2'6P0f4RC#411C:/2B131:13;C'7#0f6R;/1C/1:/2B[P2%4;f7RD/1;/2B131;f5,1;/3D'7#0P01762#0%07R;%06RE'6[RF%02,6E1776#0RE[%0:/6;\E1G62P6n2001000000120000000X:3X93PF^:3^93P2f8RF,31RE11FDf9RD'3R;P6O3%0E%0;'6P0131D#011DFf:RF'3#0f<R;/1F/1D/2BP2f;RD,31#011;Df=RD'3#0P01362#01276[R012621376#0R;[12:7\;1F62P6n2001000000120000000X;5X25P0^;5^25P2f>/1DR0f?R;P6O3120;1E>A1D1>R;%4A1D1B[R0[%4>RFg00_kREAV>A6UW3%4B\E^3FP6g02231U1>'BP;eO1P0g00`gR0g00aSR;#ARF#A,;51;5F1;5;5@55@5g00b2'S%R03M%L0P5P51?5CP7%J5C>P61?5:C>%I5%H5R0185=R=%K<,85R;595185?R?':,<0%N8R8P0185<R<=95?1O5>%P@5Q5R@':,<0P8A95<==95;/:@,<0CCCC1T09P2P71B341]27#0dA\516C[bAbCbDX55X65X75X851167/2:116C/2B117:/1C/2B[[^55^65^75^85P2fDfBfCfEPCPDO6b@b4bBb4b0b1W0W?P6P2O2n2001000000121000000b0b1W0W>W=P6P2O2n2001000000121000000W1X25XE5XF5X<5o"). Qed.

Record wdesc := WD { wd_l : option Z; wd_h : option Z; wd_lo : option Z; wd_hi : option Z }.
Definition wd_ok (X lo hi : Z) (w : wdesc) : Prop :=
  opt_holds (wd_l w) (fun l => lo = X + l)%Z /\ opt_holds (wd_h w) (fun h => hi = X + h)%Z /\
  opt_holds (wd_lo w) (fun v => lo = v)%Z /\ opt_holds (wd_hi w) (fun v => hi = v)%Z.
Fixpoint wds_ok (X : Z) (W : list ivl) (D : list wdesc) : Prop :=
  match W, D with
  | [], [] => True
  | (lo, hi) :: W', w :: D' => wd_ok X lo hi w /\ wds_ok X W' D'
  | _, _ => False
  end.

Definition chk_inside1 (w : wdesc) (b : ibnd) (n : Z) : bool :=
  orb (match ib_l b, wd_l w, wd_h w with
       | Some d, Some l, Some h => andb (Z.leb l d) (Z.leb (d + n) h)
       | _, _, _ => false
       end)
      (match ib_L b, ib_U b, wd_lo w, wd_hi w with
       | Some L, Some U, Some lo, Some hi => andb (Z.leb lo L) (Z.leb U hi)
       | _, _, _, _ => false
       end).
Fixpoint chk_inside (D : list wdesc) (b : ibnd) (n : Z) : bool :=
  match D with [] => false | w :: D' => orb (chk_inside1 w b n) (chk_inside D' b n) end.

Lemma chk_inside_sound : forall X a n b W D,
  ib_ok X a (a + n) b -> wds_ok X W D -> chk_inside D b n = true -> inside W a n.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) [] "p'0h02Hch11Hh21Dh31vh41Ui001Uh51hi011hh61li021lh71Li031Lh82IHh92C1h:2C2h;2H1h<2H2h=2H3h>2H4h?2HLh@2HUhA2HbhB2HlhC3HokhD1WhE4__x1hF4__x2hG4__x3hH4__x4hI4__x5hJ4__x6hK4__x7hL4__x8hM2b1hN2b2hO2HwhP1nhQ2D0hR7__arithhS4__ffhT8__varmaphU5__withV1mhW1wi041whX2whhY3whihZ2wlh[3wloh\2HDh]2Hhh^2PQh_1Xh`2_Hha1ahb2a0hc1bi051bhd1di061dhe1ehf2hii072hihg2loi082loi091Pi0:1Qi0;1ii0<4ib_Li0=5ib_PQi0>4ib_Ui0?4ib_hi0@4ib_li0A1oi0B1pi0C4wd_hi0D5wd_hii0E4wd_li0F5wd_loi0G1xi0H1zp%0p%1p&0p;1p;3p;2p;5p;6p;4p;7p;8g00LFR0j1pTg023<j3;Tg01lmj39Tg0089R1j1zTg008[R2k20ATg009;j50Tg00KFj1lTg004Mj6qTg00TVj2KTg00Kfj3UTg00;mj24Tg007]j21Tg00CeR3j2MTg024Vj4jTg00CHj2xTg00D?k20<Tg025oj3bTg027Nj3uTg028lj45Tg00:Uj1[Tg00<Jj23Tg00=gj1gTg00??j1@Tg00@Wj16Tg00Aoj1RTg02:Gj1TTg02;_j1<Tg02=7j1?Tg02>Pj1ATg00GUj2NTg00H2j2kTg00U5R4j2ETg00UPk20CTg00I2k20@Tg00IRj1]Tg00f4k10?Tg00fRk20>Tg00g3j3nTg00J1j2wTg00JZj2iTg00Lfj2hTg00MDk10=Tg00W4j4eTg00Mbk10;Tg00N@k10:Tg00PVj1mTg00ONj1fTg00P3j3cTg00Q;j1tTg00Nkj2sTg02?ik709Tg00Q]k208Tg00R?k207Tg00RYk204Tg00SEk303Tg00Sdk405Tg02@Mk302Tg02@gk306Tg010[k501Tg004ij4vTg00V1j3aTg011=k400Tg00HPj2~Tg00VKj3}Tg00WRj4oTg00X=j7yTg00Yij8|Tf4R5f3R6f2R7f1R8'4f0R9Cvp=Ig00ZMR:Au789g00ZmS003ap=7g011]S01?U89p=Pg00[MR;P;P8P9H00p=_1178/E9p=Xf7R<f6R=f5R>P5P6P7P8P9D0Cvp=L11561478/19'Ep==Q009a:9p=2Aa;89p=81178/M9p=Q1378/E9p=Z13561378/E9'Ep=YP5P6P7P8P9D0#[p=H14899a;7p=:1478/19p=dP5P6P7P8P9D0#@p=O%68/39p={P6P7P8P9C5#Tp=JP6P7P8P9C5#?p=SP6P7P8P9C5#Ap=G1478/N9,k6p=B1N89,k7p>0D1~;9p=>1478/N9p>0B1N89Q005a:p=F1w;9p=\A};89p=D1s;9p=VP;P8g00]JR?P9Cop=^P;P8g00g\P9Cop=`P7g00[kS02g00\JR@P@g00\jS03P;P8P?P9Cog00^1R?Fyp=rP5Q02P@P@Q03P6Q02P@P@Q03P7P?FyP8P9G|p=CP:P7P8g00d>R?Q00P9Eqp=Wg00^QRAPAQ01#pS04g02AARA#pRBP=P>P>P5P7DIA;<78A775=f8RC=95<[[[]2]DP9%z;RD20A;;RE#zQ04Q01Q04f@RFf?RGPGf>S05P<P=P>P5P6D0DIRHfARI?;78f9RJPCP<P=P>D0RK=77FRLfBRM=95I[[[^2BWDP0PAQ01#lRN=;I8A9NMI\L[\HP9PGQ05Q05f=RHP=P>P5P6P7D0DI%lARL9;FNPCP<P=P>P5D0=7LGP:g00`GROP:p-0RPP9g00caRQg00_kRRn0110500020000Xe:RSP?Q00P9EqR?PQ1KQ9b1A9NIFeW0WCWAfCRTPMPMPIf:RUPJPCP<P=D0DIRVfDRWAUA78RX7;NAUA67RYf<RZf;R[PUPJPCD0R\;7T1KQ8fER]=9NWeW0WCWAX2BXWAP8P9O2n10110200020020104102XQBQ01P2P;P;Q04PMPIPIPFPKDIA;T78P[PUPJPCP<D0=77MA95WT[[[^2B1P56=;W8A77\T1P=>?9]W[[\V^2B[]6P9Q04P]PWPWPTP\DIfFR\?;78Q05PHPZP[PUD0RV=77]fGRK=95\[[[^2BP0PAPKP\P\P]PVDIfHRV1_=>/P5;;8PFPGQ05PHPZD0=77K1_C</P=fIR0;9V[[[P9P\P]P]PWPHPZP[PUPJD0DI1_>5/P6=;KLPGQ05PHPZP[D0=7L\P?PQ140VR?/1<9XC0A9=0V'M/K9b11_<=/P>?9VKeW0WCWAfJRLP0P?PIPFPGQ05PHGLfKS061_JC/P<;;XPTPMPIPFPGD0=7YLP4fMRYP[PUP5CjA;YJ6PZPYPYfLS07P[D=Q0799UY'MP8fORXPHPZP=CjfPR??;Z=P41x89#2%27RN%28R^'M[R_%29S08,M^1x78#2R`[%26S09/MN\`20<89P8n2001000000120000000XN:XM:R`P_^N:^M:R_P9P0PVPKP\P]D0Ra=bJ?RbAuCa?RaP>O3%2b%2a'MP3PLP0PVPKP\D0RafQRb5bU#2A7JabPMfSRaPafRRcPID=A9Fac'MP9Q06PLP0PVPKD0S0:=b[c#2PTfTRdPdPaPMD=S0;A9IdaS0<PAfVRePWPTP9CjfNRfPYQ07Q06PLD0fURg5b8#2P\fWS0=Q0=PeP]D=]0]OPZf]RhQ06PLP6P7P8P9C5CjP5P6P7P8C5PgPdPaPcPbD0f\Ri3b#2P4PePgPdPaPcD0Rj#[f_Rkf`Rl/49Rm'8X6;'3%gjf^Rn,4kRo/8mX5;%@j119kX7;%6j11o9X4;P1PEPP%RjP2P;P;PPP9faRj/4l119j7Q8n200110B00012010910:PRn10110G00021010B003ZDY11oY9XfkPWfXS0>Q0=PePgPdDHfbRo=:j9X6;'3fYRmQ0>Q0=PePgD0Rp#g14ojRqfcRr;:9X5;%@p119oX7;%6p11q9X4;P1PEPP%RpP2P;P;PPP9fdRp/4r119p7Q8n200110B00012010910:PRn10110G00021010B003ZDYP4fZRqPmQ0>Q0=PeD0Rs#g14roRt?:p9X5;'3%@s119rX7;%6s11t9X4;P1PEPP%RsP2P;P;PPP9feRs/4pRu119s7Q8n200110B00012010910:PRn10110G00021010B00DY11tb9XcrP9Pif[RtPqPmQ0>D0#gffRv=:u9X5;'3PhPiPtPqPmD0Ru#@119vX7;%6uAdvs9X4;P1PEPP%RuP2P;P;PPP9fhRufgRw'4119u7Q8n200110B00012010910:PRn10110G00021010B00DYP4PnPhPiPtPqD0Rx#@119wX7;'3%6x14wvRy/19X4;P1PEPP%RxP2P;P;PPP9fiS0?/4uQ0?,19Rx7Q8n200110B00012010910:PRn10110G00021010B003Z11yg9XewP9PlPkPnPhPiDOPxX7;'3PjPlPkPnPhD0Rx#6fjS0@Q0?;d9X4;P1PEPP%RxP2P;P;PPP9flRxfkRy'4119x7Q8n200110B00012010910:PRn10110G00021010B003ZP4PoPjPlPkPnD0RzQ0@,4yR{/19X4;'{P1PEPP%RzP2P;P;PPP9fmS0A/4xRzQ0A,197Q8n200110B00012010910:PRn10110G00021010B0011{m9XqyP9PpPrPoPjPlD011z9X4;'{P1PEPPPsPpPrPoPjD0#RP2P;P;PPP9fpRPfoS0B'4119P7Q8n200110B00012010910:PRn10110G00021010B00P4P]PWPTPMC5RT#T14P9RR,8nX6;'3%<T18hRX5;%?T18n9X3;%AT18h9X3;'3DYPnQ0BQ0BfnRTPhD=PIPKP\P]PWCJfrS0C=:l9X6;'3PVPKP\P]C5RR#<fsR2=:l9X5;%?R18j9X3;RE%AR18l9X3;'3DYP4P0PVPKP\C5RR#<ftRz=:j9X5;'3%?R18o9X3;%AR/3E3ZPoP2P2Q0CPjD=P9Q06PLP0PVC5#<fvRV=:r9X5;'3Q07Q06PLP0C5RE#?18s9X3;RR%AE18p9X3;'33ZP4PYQ07Q06PLC5RL#?18v9X3;'3%AL/3RPvfwRRPRPVPsD=P9PXPfPYQ07CS18u9X3;RL'3P?PXPfPYCG/3LP`P_P9P1P;P:P2Q0CfqR_PPQ0BD0R`#[P1P;P:PaPcPbP?CJP1P;P:PdPaPcPbC5Rb#<1N87R?P7f}RLP9CBPOn10110G00021010100POn10110G00021010200POn10110G00021010600RfP1P;P:%@`P1P;P:PzP2Q0CP_PPD0R`#6P1P;P:%?bP1P;P:PgPdPaPcC5RX#A1N86@0D79REPOn10110G00021010700POn10110G00021010800POn10110G00021010000POn10110G00021010300R{PYO3%2f%2{'MP3P1P;P:%[`P1P;P:%TbP1P;P:%<XP?P7f~RbP9CBPOn10110G00021010100POn10110G00021010200POn10110G00021010600#2P1P;P:%@`P1P;P:fuR`PzP2Q0CP_D0S0D#6P1P;P:%?XP1P;P:PePgPdPaC5S0E#APEPOn10110G00021010700POn10110G00021010800POn10110G00021010000POn10110G00021010300#2PxPLPLf|RxPyD=P9P1P;P:Q0D#[P1P;P:%TXP1P;P:Q0E#<P?P7p+01@RXP9CBPOn10110G00021010100POn10110G00021010200POn10110G00021010600#2P1P;p+01BRyp+01ARa14aXS0FP8PRPVP`PzGLp+01CR3?;T8S0GP6fyRTfxR{PRPVD0=77yp+01DRf=9P3S0H[[[^2BA:y39X6;,38P1P;P:P7P{PRPVP`DHP1P;P:PmQ0>Q0=PeC5S0I#TP1P;P:PqPmQ0>Q0=C5S0J#<P?P7PfP9CBPOn10110G00021010100POn10110G00021010200S0KPOn10110G00021010600#2P_P3P3PyPPD=S0L]0]B]8PVP3Py14yaS0M%>8S0NP{PRPVP`GLQ0B=;f8S0O%>6S0PfzRPPTP{PRD0=773p+01ES0Q=9_fS0R[[[^2BQ0NA:3f9X6;'3P1P;P:%>7S0SPTP{PRPVDHP1P;P:Q0J#TP1P;P:PtPqPmQ0>C5S0T#<P?P7Q0QP9CBPOn10110G00021010100POn10110G00021010200POn10110G00021010600#2P1P;p+01GR_=:z9X6;,39P1P;P:%>>S0UPxf{S0VPPPTDHS0WP1P;P:P7PiPtPqCJP1P;P:P6PhPiPtC5#<P?P7p+01HR|P9CBS0XPOn10110G00021010100POn10110G00021010200POn10110G00021010600#2p+01FR},4_S0Y/1z9X`_S0Z]0];Pq%>9S0[A:`|9X6;'3P1P;P:%>=S0\PLPxQ0VPPDHP1P;P:Q0SPhPiPtCJP1P;P:Q0PPnPhPiC5#<P?P7p+01IS0]P9CBPOn10110G00021010100POn10110G00021010200POn10110G00021010600#2P1P;p+01KS0^=:R9X5;,39P1P;P:%>JS0_PaPXPbPLDHS0`P1P;P:Q0UP7PkPnCJP1P;P:Q0\P6PlPkC5#<P?P7p+01LS0aP9CBS0bPOn10110G00021010100POn10110G00021010200POn10110G00021010600#2PTQ0^Q0^p+01JS0cP{D=S0d]0]<PhQ0[Q0a=:{9X5;'3P1P;P:%>US0ePyPaPXPbDHP1P;P:Q0\Q0SPlPkCJP1P;P:%><S0fQ0PPjPlC5#<P?P7p+01MR~P9CBPOn10110G00021010100POn10110G00021010200POn10110G00021010600#2P41k89#21EN^[S0gQ08,E^1k78#2R^[Q09/EN\^20C89P8n2001000000120000000XN:XM:S09Q0g^N:^M:S0gP91N<ZR^Q0a>0BZ6RNP8O3%2^%2N'EP41FCH14H~/F5PLp+01OS08Q08p+01NPxD=P91FUGp+01PS0h,4F/F<P41F891178[R~11891F78RN[1167\N20@89P8n2001000000120000000XV;XP;S0iP~^V;^P;S0jP9PHPMP7O311HMQ0iQ0jP9p+01TS0k,4WR~P[P6O311~[g00`gR~g00aSS0l#]RN#]S0m#]R^#]S0n#]S0o#\S0pg00b^S0q$0?-0>;S0r%\^S0s5n;%\NRNQ0l,w;S0l'DS0t'D'Dg00b2S0u'iQ0n#\S0nQ0m#\S0mQ0r=n;NQ0l'D'D'DQ0u'i%l~S0v5U~3U%p~S0wP;P;P;1h;CP5&0=;CeP71h;=CeP8P;1h;>P61h;<CeCeS0x&0;;S0y&0:;RNPNQ0q#mS0z#f#VS0{Q0z#VS0|5c;Q0q#fS0}#fS0~#f#VS10'^%t@R^PNPNQ0z#m#VS0zQ0{'^P^PNPNQ0~#VS0~Q0}#m#VS11Q105c;'`P^PNPNQ0q,s;S0qQ11Q0z5c;'`P^PNPNQ0}#VS0}Q11Q0{5c;'`P^PNQ02P@P@Q03Q0qQ0}5rNQ0}Q0|5c;S0|Q0~5rNK09S02DCDCDCDCDCQ03-08NS03P9P7Q00-07:20497#2dg00cC>03;8H05S00bSbTbUXE;XF;XG;XH;XI;XJ;XK;XL;Ad>7<11<=A:>=JA:6<JA:>CJP>P=P=P<PCD=[[[[[^E;^F;^G;^H;^I;^J;^K;^L;P9PHPIP\p+01XQ0Qp+01Vp+01WP}P8P6PZPFPWO=bRb:b1b9b1W:W9P8P9O2n2001000000121000000b0b1PPQ0aQ0aQ0^PTD=S0aeW0W<XX;P9O1%t;R@Q0c=:V9X5;'3P1P;P:%>CS12PXPbPLPxDHP1P;P:%>5S13P@PnPhCJP1P;P:Q0UP@PkPnC5S14#<P?P7Q0^P9CBPOn10110G00021010100POn10110G00021010200POn10110G00021010600#2P1P;P:Q0`P1P;P:Q14#TP1P;P:Q0\P@PlPkC5#<Q0bPOn10110G00021010100POn10110G00021010200POn10110G00021010600?WS9PQQ0d/K9b1W0W<n10110A00021110H00PMP9O2W0W;XZ;P9O1A:2}9X6;,3@P1P;P:Q13Q0VPPPTP{DHP1P;P:P@PtPqPmCJP1P;P:P@PiPtPqC5S0d#<P?P7P_P9CBPOn10110G00021010100POn10110G00021010200POn10110G00021010600#2P1P;P:Q0WP1P;P:Q0d#TP1P;P:P@PhPiPtC5#<Q0XPOn10110G00021010100POn10110G00021010200POn10110G00021010600?WS9PQQ0Z/K9b1W0W;n10110A00021110H00PMP9O2W0WBW8Xd;P9O1PaPX14XbS0ZP@PVP`PzP2GLQ0A=;y8S0AP@P{PRPVP`D0S0X=77aQ0B?93yS0B[[[^2BA:ay9X6;,3@P1P;P:P@PRPVP`PzDHP1P;P:Q0>Q0=PePgCJP1P;P:Q0I#<P?P7P3P9CBPOn10110G00021010100POn10110G00021010200POn10110G00021010600#2P1P;P:Q0X#[Q0KPOn10110G00021010600?WS9PQQ0L/K9S0Kb1W0WBW8n10110A00021110H00Q0@PYP9O3W0P9O1P1P;P:Q0D#@P1P;P:PVP`PzP2Q0CD0#6P1P;P:Q0E#?P1P;P:Q0=PePgPdCGPEPOn10110G00021010700POn10110G00021010800POn10110G00021010000POn10110G00021010300#2P1P;PyPaQ0FP{PRP8P`PzGLQ0GPPPTP6PRPVD0Rd=77yQ0H[[[^2B119yX7;,38P1P;P:PTP{P7PVP`DOP1P;P:%6dP1P;P:Q0J#?P1P;P:Q0T#APEPOn10110G00021010700POn10110G00021010800S0GPOn10110G00021010000POn10110G00021010300#2Q0L]0]?]8PzP3PyQ0MPTP{Q0NPVP`GLQ0OQ0VPPQ0PP{PRD0Rd=773Q0R[[[^2BQ0N1193X7;'3P1P;P:PPPTQ0SPRPVDOP1P;P:%6dP1P;P:Q0T#?P1P;P:PiPtPqPmCGPEPOn10110G00021010700POn10110G00021010800POn10110G00021010000POn10110G00021010300#2P1P;P_P}Q0Q,4}S0TPLPxQ0UP8PTGLA;|28PXPbQ0fP6Q0VD0Rm=77_Q0]=9`|[[[^2BQ0Y/19X4;,38P1P;P:PbPLQ0\P7PPDOP1P;P:%6mP1P;P:PkPnPhPiC5Rm#?P1P;P:PlPkPnPhC5Rq#APEPOn10110G00021010700POn10110G00021010800S0OPOn10110G00021010000POn10110G00021010300#214|_Rd/1`9XV|Rg]0]@]8P{P|P_Q0YPbPLQ0\Q0NPPGLQ0]?;z8PaPXQ12Q0PPxD0Re=77|Q0cQ0]59V[[[^2BQ0N11d9X4;'3P1P;P:PXPbQ0fQ0SQ0VDOP1P;P:%6eP1P;P:%?qP1P;P:PjPlPkPnCGPEPOn10110G00021010700POn10110G00021010800POn10110G00021010000POn10110G00021010300#2P1P;18T9X3;,39P1P;P:P3PyQ0eQ0UPbD0Rq#@S0SP1P;P:PfP3%>[ReQ0\PXD0Rd#6S0NP1P;P:PrPoP6PlCSP1P;P:PpPrP5PjCGPEPOn10110G00021010700POn10110G00021010800POn10110G00021010000POn10110G00021010300#2Q0a]0]=PhQ0[18P9X3;'3P1P;P:%@dP1P;P:Q0QPf%>ZQ0fPaD0#6P1P;P:PpPrQ0PPjCSP1P;P:PsPpQ13PoCGPEPOn10110G00021010700POn10110G00021010800POn10110G00021010000POn10110G00021010300#2P1P;18x9X3;,39P1P;P:P_P}Q05#>Q0_P3D0Rd#@S05P1P;P:P|P_%>GQ0ePfD0RY#6S0eP1P;P:PwPvQ0\P6CSP1P;P:PuPwQ0fP5CGPEPOn10110G00021010700POn10110G00021010800POn10110G00021010000POn10110G00021010300#2PbQ0hQ0hQ08PLD=R?]0]>PlQ0[18L9X3;'3P1P;P:%@YP1P;P:Q0]P|%>FPeQ0QD0#6P1P;P:PuPwQ0fQ0PCSP1P;P:Q0?PuQ12Q13CGPEPOn10110G00021010700POn10110G00021010800POn10110G00021010000POn10110G00021010300#2Q09Q0gP91N<IRe1NZ6RYP8O3%2e%2Y'EP41FCM1FH5P3Q0kQ0kp+01SPyD=P91FUW1FF<Q0iQ0jP9PHPKP7O311HKQ0iQ0jP9PWP[P6O311W[Q0pQ0sQ0t'D'DQ0u'iQ0o#]#\Q0rQ0n5n;Q0mQ0l'D'D'DQ0u'iQ0v5U~5U~Q0wQ0xQ0yPNPNQ0{Q10'^P^PNPNQ0zQ11'^P^PNPNQ0~Q10'`P^PNPNQ0qQ0z'`P^PNPNQ0|Q0{'^P^PNPNQ11Q0}'^P^Q02DCDCDCDCDCDCQ03Q00bSbTbUXE;XF;XG;XH;XI;XJ;XK;XL;11><11<>18>J186JAd>=J11J=P=P<P<PCPJD=[[[[[[^E;^F;^G;^H;^I;^J;^K;^L;P9PHPIP\Q06Q0cp+01[p+01\Q0^P8P6PZPFPWP0O>bRb:b1b9b1W:W9P8P9O2n2001000000121000000b0b1PXp+01QR0P0Q0hPbD=eW0W>XY;P9O1Q0V/89X3;,3@P1P;P:P}Q0Q%>HQ12PyDOP1P;P:%6dP1P;P:PvPsQ0UP@CSP1P;P:PwPvQ0\P@C5Rv#APEPOn10110G00021010700POn10110G00021010800POn10110G00021010000POn10110G00021010300#2P1P;P:Q05P1P;P:Q0eP1P;P:%?vP1P;P:PuPwQ0fP@CGPEPOn10110G00021010700POn10110G00021010800POn10110G00021010000POn10110G00021010300?WS9PQ1K?9b1W0W>n10110A00021110H00PMP9O2W0W=X[;P9O118{9X3;,3@P1P;P:PyPaQ0_Q13PLDOP1P;P:%6qP1P;P:PoPjP@PkCSP1P;P:PrPoP@PlC5Rl#APEPOn10110G00021010700POn10110G00021010800POn10110G00021010000POn10110G00021010300#2P1P;P:Q0SP1P;P:Q0NP1P;P:%?lP1P;P:PpPrP@PjCGPEPOn10110G00021010700POn10110G00021010800POn10110G00021010000POn10110G00021010300?WS9PQQ0a/K9b1W0W=n10110A00021110H00PGP9O2W0W@W8X4;P9O1P}Q0QQ0QPfPxQ0VQ13P@P{D0DIQ0C=;_8PbPLQ0\P@PPD0Rf=77}A9z|_[[[^2BQ0T/19X4;,3@P1P;P:PLPxQ0UP@PTDOP1P;P:%6fP1P;P:PnPhPiPtCSP1P;P:%AmPEPOn10110G00021010700POn10110G00021010800POn10110G00021010000POn10110G00021010300#2P1P;P:%@fP1P;P:PXPbQ0fP@Q0VD0#6Q0OPOn10110G00021010000POn10110G00021010300?WS9PQ1Kg9b1W0W@W8n10110A00021110H00P7P\P9O3W0W?W8X7;P9O1PaPXQ0ZPRPVP@PzP2GLQ0APTP{P@PVP`D0R2=77aQ0B[[[^2B119aX7;,3@P1P;P:P{PRP@P`PzDOP1P;P:%62P1P;P:Q0I#?P1P;P:Q0J#APEPOn10110G00021010700POn10110G00021010800POn10110G00021010000POn10110G00021010300#2P1P;P:%@2P1P;P:PPPTP@PRPVD0#6Q0GPOn10110G00021010000POn10110G00021010300?WS9PQQ0Kb1W0W?W8n10110A00021110H00Q0@P]P9O3W0P9O1n200100000021100011000b0b1Q0?PPPPPTPuD=eW>W=P8P9O2n2001000000121000000W1W<P8P9O2n2001000000121000000W1W;P8P9O2n2001000000121000000W`W@P8P9O2n2001000000121000000W1W?P8P9O2n2001000000121000000W1W]P8P9O2n2001000000121000000W1WBP8P9O2n2001000000121000000W0WOXYDX[DXXDXZDP6P7P8P9O4n0110400014110E10C10F10DP>P9O2402W0P9O1Q0:=7UcQ0;Q0<PFP[PUP5P9O4406W0P9O1n200100000021100010000b0b1W\WOP8P9O2n20010000001210000001_[U/PJQ07Q0639eW0WCWAX2BXWAP8P9O2n10110200020021104102XQBW8WDXf;Xg;P8P9O2n200110B00012110H10HWbP9I01WDW^X4DX7DX5DW6P5P6P7P8P9O5n0110;00015110@10?10<10>10=WcXP;Xa;X_;o"). Qed.

Lemma munch_write_wd : forall W m0 m a bs X b D,
  store_ctx a (Z.of_nat (length bs)) X b -> wds_ok X W D -> munch W m0 m ->
  chk_inside D b (Z.of_nat (length bs)) = true ->
  munch W m0 (write_to_mem m (wa a) bs).
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) [] "h01Hh11Dh22H0h32HDh42Hah52Hbh62Hch72Hlh81Wh91Xh:1ah;1bh<2bsh=1mh>2m0p;1p;4p;2p;3p;9g00LFj16Tg00ONj12Tg017Nj1=Tg017lj1;Tg0089j1GTg019Oj4FTg007]j21Tg00;mj23Tg016Sj1<Tg0171j2@Tg004ij45Tg00U5R0j2:Tg023<j39Tg01Y^j34Tg027Nj37Tg01=ij1?Tg01??j3>Tg02B\l9ETg01nIl9DTg018Oj2CTg018oj1BTg00V1j3ATf1R1f0R2'C#Bp=0g00ZMg00Zm7A2p=8g011]#6g00b^#2R3#2#2R4#2#2#2R5#=#;%=4#;R4#G[R6g00[MR7%64g00^Qg02AA#6f4R8f3R9,04f2R:P1CFP0g00cCR;f5R<'11048,3<R=%<3%<5'@R5'1P9P<P=P:C5':f9R==98:f:R3f8R>74=f7R?,04R@978<#8f<RAf;RB%?==>3>34[[[P211;?13>@R@/15f6R;P>P@P<C5':P0104>,3=R0/15P?P=P0P;C5f=R0=9>;f>R;?40A104BR?97>=#8f@R<f?R@%?0=>;A34[[[P21043,3B/15P3PA13A?P=C5A9B<=fAR=?4<@104;97BA#8fCRBfBP=P<P@P1P>P8P;P<104@P0PBPAP9P:P2M9EM9DW6W0W3W5W7P1P2O2n2001000000120000000W0W4P1P2O2n2001000000121000000W2W1W;X97W<W:X=6W>W8o"). Qed.

Module DietL2.
  Import Ltac2.
  Ltac2 rec is_pos_lit (c : constr) : bool :=
    lazy_match! c with xI ?p => is_pos_lit p | xO ?p => is_pos_lit p | xH => true | _ => false end.
  Ltac2 is_z_lit (c : constr) : bool :=
    lazy_match! c with Z0 => true | Zpos ?p => is_pos_lit p | Zneg ?p => is_pos_lit p | _ => false end.
  Ltac2 size_lit (sz : constr) : constr option :=
    let v := eval cbv beta iota zeta delta
      [cells_size csize length app cbytes cells_bytes le8 le4 le2 le1 word_to_le_bytes Z_to_le_bytes u32s u64s
       Nat.add Nat.mul Z.of_nat Pos.of_succ_nat Pos.succ Z.mul Pos.mul Z.add Pos.add] in $sz in
    if is_z_lit v then Some v else None.
  Ltac2 chunk_of (ty : constr) : (constr * constr) option :=
    lazy_match! ty with
    | rw_cells _ _ ?a ?cs => Some (a, constr:(Z.of_nat (cells_size $cs)))
    | ro_cells _ _ ?a ?cs => Some (a, constr:(Z.of_nat (cells_size $cs)))
    | bytes_at _ _ ?a ?bs => Some (a, constr:(Z.of_nat (@length byte $bs)))
    | u8arr _ _ ?a ?bs => Some (a, constr:(Z.of_nat (@length byte $bs)))
    | u8ro _ _ ?a ?bs => Some (a, constr:(Z.of_nat (@length byte $bs)))
    | u32arr _ _ ?a ?ws => Some (a, constr:((4 * Z.of_nat (@length word $ws))%Z))
    | u64arr _ _ ?a ?ws => Some (a, constr:((8 * Z.of_nat (@length word $ws))%Z))
    | _ => None
    end.
  Ltac2 hull () : unit :=
    let cands := List.map_filter (fun h => let (_, _, ty) := h in
        match chunk_of ty with
        | None => None
        | Some p => let (a, sz) := p in
            if is_z_lit a then match size_lit sz with Some s => Some (a, s) | None => None end else None
        end) (Control.hyps ()) in
    match cands with
    | [] => ltac1:(pose (diet_hull := @None (Z * Z)))
    | c :: rest =>
        let (a0, s0) := c in
        let smin := List.fold_left (fun acc c => let (a, _) := c in Std.eval_vm None constr:(Z.min $acc $a)) a0 rest in
        let emax := List.fold_left (fun acc c => let (a, s) := c in Std.eval_vm None constr:(Z.max $acc ($a + $s)%Z))
                      (Std.eval_vm None constr:(($a0 + $s0)%Z)) rest in
        let v := constr:(@Some (Z * Z) ($smin, $emax)) in
        ltac1:(v |- pose (diet_hull := v)) (Ltac1.of_constr v)
    end.
  Ltac2 hull1 () : unit := Control.enter hull.
End DietL2.
Ltac diet_hull k :=
  ltac2:(DietL2.hull1 ());
  lazymatch goal with D := ?v : option (Z * Z) |- _ => clear D; k v end.

Ltac size_lit sz :=
  let v := eval cbv beta iota zeta delta
      [cells_size csize length app cbytes cells_bytes le8 le4 le2 le1 word_to_le_bytes Z_to_le_bytes u32s u64s
       Nat.add Nat.mul Z.of_nat Pos.of_succ_nat Pos.succ Z.mul Pos.mul Z.add Pos.add] in sz in
  lazymatch v with Z0 => v | Zpos _ => v | Zneg _ => v end.

Ltac len_term bs :=
  let nT := constr:(Z.of_nat (@length byte bs)) in
  match nT with _ => size_lit nT | _ => nT end.

Ltac zval a :=
  lazymatch a with
  | Z.add ?x ?y => let u := zval x in let v := zval y in eval vm_compute in (u + v)%Z
  | Z.sub ?x ?y => let u := zval x in let v := zval y in eval vm_compute in (u - v)%Z
  | _ => zlit_of a
  end.

Ltac store_ctx_of_facts full a bs Ha Hl hullprover k :=
  let Hd := fresh "dHd" in let HPQ := fresh "dHPQ" in let SC := fresh "dSC" in
  let nT := constr:(Z.of_nat (@length byte bs)) in
  let n := len_term bs in
  sb_split a ltac:(fun X d pfd =>

    try (assert (Hd : dfact (a = (X + d)%Z)) by exact pfd);

    let av := match constr:(tt) with _ => let v := zval a in constr:(@Some Z v) | _ => constr:(@None Z) end in
    lazymatch full with
    | true =>
        lazymatch av with
        | Some _ => idtac
        | None => diet_hull ltac:(fun hv =>
                    lazymatch hv with
                    | Some (?smin, ?emax) => try (assert (HPQ : dfact (a + nT <= smin \/ emax <= a)%Z) by (unfold dfact; hullprover))
                    | None => idtac
                    end)
        end
    | false => idtac
    end;

    let l := lazymatch goal with _ : dfact (a = (X + d)%Z) |- _ => constr:(@Some Z d) | _ => constr:(@None Z) end in
    let h := lazymatch l with
             | Some _ => match n with
                         | Z.of_nat _ => constr:(@None Z)
                         | _ => let e := eval vm_compute in (d + n)%Z in constr:(@Some Z e)
                         end
             | _ => constr:(@None Z)
             end in
    let U := lazymatch av with
             | Some ?v => match n with
                          | Z.of_nat _ => constr:(@None Z)
                          | _ => let e := eval vm_compute in (v + n)%Z in constr:(@Some Z e)
                          end
             | None => constr:(@None Z)
             end in
    let PQ := lazymatch goal with
              | _ : dfact (a + nT <= ?smin \/ ?emax <= a)%Z |- _ => constr:(@Some (Z * Z) (smin, emax))
              | _ => constr:(@None (Z * Z))
              end in
    let b := constr:(IB l h av U PQ) in
    assert (SC : store_ctx a nT X b);
    [ apply store_ctx_intro; [ exact Ha | exact Hl | ];
      cbv beta iota delta [ib_ok opt_holds ib_l ib_h ib_L ib_U ib_PQ];
      split; [ | split; [ | split; [ | split ] ] ];
      [   first [ exact I | lazymatch goal with |- ?G => lazymatch goal with Hf : dfact G |- _ => exact Hf end end ]
      |   first [ exact I
                      | lazymatch goal with Hf : dfact (a = (X + d)%Z) |- _ =>
                          exact (@eq_trans Z (a + n)%Z (X + d + n)%Z (X + (d + n))%Z
                                 (@f_equal Z Z (fun t => (t + n)%Z) a (X + d)%Z Hf)
                                 (@eq_sym Z (X + (d + n))%Z (X + d + n)%Z (Z.add_assoc X d n)))
                        end ]
      |   first [ exact I | lazymatch goal with |- (?v <= _)%Z => exact (Z.le_refl v) end ]
      |   first [ exact I | lazymatch goal with |- (_ <= ?v)%Z => exact (Z.le_refl v) end ]
      |   first [ exact I | lazymatch goal with |- ?G => lazymatch goal with Hf : dfact G |- _ => exact Hf end end ] ]
    | k SC X b;
      try clear SC; try clear HPQ; try clear Hd ]).

Ltac store_ctx_pose full a bs k kfail :=
  let Ha := fresh "dHa" in let Hl := fresh "dHl" in
  let nT := constr:(Z.of_nat (@length byte bs)) in

  tryif (first [ assert (Ha : (0 <= a)%Z) by lia
               | lazymatch a with
                 | (?A0 + ?k)%Z =>
                     lazymatch goal with
                     | HB : (0 <= A0 /\ A0 + ?sz <= 2 ^ 64)%Z |- _ =>
                         pose proof (store_lb_of_bound A0 sz k nT HB (@eq_refl bool true)) as Ha
                     end
                 end ])
  then (
   tryif (first [ assert (Hl : (a + nT <= 2^64)%Z) by (simpl_sizes; slia)
                | lazymatch a with
                  | (?A0 + ?k)%Z =>
                      lazymatch goal with
                      | HB : (0 <= A0 /\ A0 + ?sz <= 2 ^ 64)%Z |- _ =>
                          pose proof (store_ub_of_bound A0 sz k nT HB (@eq_refl bool true)) as Hl
                      end
                  end ])
   then (store_ctx_of_facts full a bs Ha Hl ltac:(simpl_sizes; slia) k; clear Ha Hl)
   else (clear Ha; kfail))
  else kfail.

Ltac tr_lit H lem b A2 sz :=
  is_Zlit A2;
  let s := size_lit sz in
  lazymatch eval vm_compute in (chk_lit b A2 s) with true => idtac end;
  apply lem in H; [ | exact (@eq_refl bool true) ].
Ltac tr_lits H lem B A2 sz :=
  is_Zlit A2;
  let s := size_lit sz in
  lazymatch eval vm_compute in (chks_lit B A2 s) with true => idtac end;
  apply lem in H; [ | exact (@eq_refl bool true) ].

Ltac tr_sb H lem lem0 chk b X A2 sz :=
  lazymatch A2 with
  | Z.add X ?c => is_Zlit c; let s := size_lit sz in
                 lazymatch eval vm_compute in (chk b c s) with true => idtac end;
                 apply lem in H; [ | exact (@eq_refl bool true) ]
  | X => let s := size_lit sz in
         lazymatch eval vm_compute in (chk b 0%Z s) with true => idtac end;
         apply lem0 in H; [ | exact (@eq_refl bool true) ]
  end.

Local Open Scope Z_scope.

Definition zsep (A sT A2 s2 : Z) : Prop := (A2 + s2 <= A \/ A + sT <= A2).
Definition zins (W : list ivl) (A sT : Z) : Prop := inside W A sT.
Definition zdis (W : list ivl) (A2 s2 : Z) : Prop := disjoint_from W A2 s2.

Lemma zsep_store : forall A sT A2 s2 k n,
  zsep A sT A2 s2 -> andb (0 <=? k) (k + n <=? sT) = true -> (A2 + s2 <= A + k \/ A + k + n <= A2).
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) [] "h01Hh11nh22H1h32H2h42Hch54__x1h64__x2h74__x3h84__x4h94__x5h:4__x6h;2b1h<2b2h=1mh>1Ah?2A2h@2HshA7__arithhB4__ffhC8__varmaphD5__withE1khF2s2hG2sTp;4p;2p;1p;3p;7p;8g02D@j4YTg00GUj23Tg00;mj22Tg00H2j2>Tg00U5R0j2:Tg00UPj2RTg007]j21Tg00Cej2<Tg00I2j2LTg00IRj1;Tg00J1j28Tg00VKj39Tg00JZj2ETg00KFj1VTg00Kfj3DTg00LFj1UTg00Lfj2ATg00W4j4@Tg00MDj1QTg00Mbj1NTg00N@j1MTg00ONj1=Tg00Nkj24Tg00PVj1BTg00P3j37Tg00Q;j1KTg00icj2JTg00Q]j2ITg00R?j2HTg00RYj2GTg00SEj3OTg00Sdj4PTg00V1j3FTg00WRj4STg00X=j7TTg00YEj7XTg00Yij8WTg00ZMR1f0R2g00ZmR33Fp=0g00[MR4f1R5g00]JP2CSp=5P5g00[kR6g00\JR7P7g00\jR8P2g00^1FTp=6f2R9P6P7P7P8P5P2FXp=Cf3R:P6P7P7P8P9P5P2GWp=?f5R6f4R;P:P9CYg00cCR</391295/36'>#0P01>52#0%09R=%05R>':[R?%02,:>1>95#0R>[%0:/:=\>1R52P5n2001000000120000000X<1X;1P?^<1^;1P213<;R?12;:f7R>'3R=P5O3%0?%0=':P013<6#0126;f8R='3#012=>R?f:R@f6RA'2RB'112B6/1='<P213<>#0f;R=,3?#0P01352#01195[R011521395#0R?[11:9\?1L52P5n2001000000120000000X=4X14R?P0^=4^14R0P2P<P@P9O311<@P?P0P2f<R0/2=R=f?R?P:O311=?g00`gR=g00aSR@#;RB#;RC#;RD#;,84184CRC184@594594g00b2R@'E184D184B994C594/E@%V=5D=3D%U=P4P41A4;P91A4AC@P5P41A46P:%Q4C@C@%N4%M4R=g00b^R@#=RC#=,44RB%BC,44RD574%B@RE#=,44RF'5,6=%K7R7P=1J4</5B,6=P7P=144@R@144C574RC144ERE'5,6=A74EF/5@,6=5C=P7A74EBRE,5C,6=A74ED/5@,6=5C=C?C?C?1I=8P2P91H131G29#0dAO4<5CPbBbCbDX54X64X74X84X94X:412:;R3/1611<;129:/1;12;>/19'<126ARA,1312A>/1:'<[[[^54^64^74^84^94^:4P2fAf=f>fBP?f@P5P:P0O9bAb3b0b2b0W3W2P5P2O2n2001000000121000000b4b0W4W@X14XE4XF4X?4XG4X>4o"). Qed.
Lemma zins_store : forall W A sT k n,
  zins W A sT -> andb (0 <=? k) (k + n <=? sT) = true -> inside W (A + k) n.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) [] "p'0h02Hih11Hh21Wh31nh42H1h52H2h62Hch74__x1h84__x2h94__x3h:4__x4h;4__x5h<4__x6h=2b1h>2b2h?1mh@1AhA2IHhB7__arithhC4__ffhD8__varmaphE5__withF1ahG2hihH1khI1lhJ2lohK2sTi001pi011zp;1p;3p;2p;4p;6p;7p;8g00LFj1GTg02EXj3^Tg00GUj25Tg00;mj20Tg00H2j2BTg00U5R0j24Tg00UPj2PTg01lmj32Tg007]j21Tg00I2j2LTg00KFj1FTg00Kfj38Tg011=j4HTg00CeR1j2ZTg00IRj1=Tg00J1j2:Tg00VKj3<Tg00JZj2ETg00Lfj2@Tg00W4j4>Tg00MDj1UTg00Mbj1OTg00N@j1NTg00PVj1DTg00Nkj29Tg00ONj1?Tg00P3j3;Tg00Q;j1MTg00icj2KTg00Q]j2JTg00R?j2QTg00RYj2RTg00SEj3ITg00Sdj4STg02@Mj3TTg02@gj3]Tg010[j6\Tg00V1j3[Tg00WRj4YTg00X=j7WTg02?ij7XTg00Yij8VTg00ZMR2f0R3g00ZmR43[p=3g00[MR5f1R6g00]JP3CYp=7P6g00[kR7g00\JR8P8g00\jR9P3g00^1FWp=6f2R:P7P8P8P9P6P3FXp=Cf3R;P7P8P8P9P:P6P3GVp=Ag011]R7#GR<f4R=?^;:g00cCR>/5:10:6/5;'B#3P01B63#3%3:R?%36R@'4[RA%33,4@1B:6#3R@[%3;/4?\@1P63P6n2001000000120000000X>2X=2PA^>2^=2P315>=RA10=;f5R@'5R?P6O3%3A%3?'4P015>@#310@=f6R?'5#3f9RAf8RB/0?;2@P3f7RC,5>#310BC/5A#3P01563#311:6[R0116315:6#3RA[11;:\A1L63P6n2001000000120000000X?5X35RAP0^?5^35R0P3P>f:RBP:O311>BPAP0P3f<f;R0'0RAf=RBP;O311ABP7f@RAf?RD523fARE/0Df>RF526]0X2<%F7RG?2DFP310AF=2GBeW0g008[P5P5fBRG=23EfCRF/0E=26A]0A87:6?2FGA87;:fDRD/0G;2E]0[^I<P3fERE=23DfFRG/0D=26F]0P5P5P;P:CH=876?2GEP1fGR1,1=101G/1;'4A2:1GfHRF/0GRH,1@10HE/1='4A2;HE'ZP311@F10F1/1='4fIRH/01RI,1?10IG/1@'4RJA2=IGRIg00`gRGg00aSRK#=RL#=RM#=RN#=,:51:5L1:5KRK5<55<5g00b2RL'E1:5N1:5M=<5K5<5/EL%FG58G38%GGP5P51@5=P:1@5?C>P6P51@5@P;%U5C>C>%O5%N5RGg00b^RL#DRK,95RM%?LRN#?,95RO5;5%?K,95RK'7,6G%M8R8PG1K5>/7M,6GP8PG195LRL195NRP'7,6GA;5PK%DN,95RN'7,6G5CGP8A;5PMRP,7L,6GA;5PO/7N,6G5CGCACACA1JG9P3P:1Q241R3:#3dAI5>6CSbCbDbEX75X85X95X:5X;5X<510:;/1@11>;11:;10;C/1?'410=@R@,1;10@?/1C'4[[[^75^85^95^:5^;5^<5P3PHP?P1PFfJPCP0PBP6O9bB3TW0P3O1A2;F1P;P3O19]JIW0P3O1n200100000021100010000P5P5P=P;CH=87:101E;2DeW0WAX2<XG5XJ5P6P3O2n2001100000121101101XF7PAP0E\b5b1b4b1W5W4P6P3O2n2001000000121000000b6b1W6W0X35XH5XK5X@5W2o"). Qed.

Section WithSegs.
Variable segs : list Segment.

Lemma rw_cells_frame_s : forall m a bs (n : Z) A cs (s : Z),
  Z.of_nat (length bs) = n -> 0 <= a -> a + n <= 2^64 -> zsize A cs (Z.of_nat (cells_size cs)) s ->
  rw_cells segs m A cs -> (A + s <= a \/ a + n <= A) -> rw_cells segs (write_to_mem m (wa a) bs) A cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01yi001yh12H0h21nh31sh41xi011xh51Ah61Bh71Hh82Hah92Hdh:2Hlh;1ah<2bsh=2csh>1eh?5lemmah@1mi022x'i032y'p;1p;2p;3p;5p;4p;8p;7p;6p;;p;:p;9g00ONj13Tg017Nj1BTg017lj1>Tg0089j1ITg00LFj1DTg018Oj26Tg018oj11Tg00V1j3ATg007]j20Tg00;mR0j22Tg016Sj17Tg0171j2GTg01<Ij1:Tg02G0j5Ej3LTg01:lj44Tg00Cej2<Tg01=ij1;Tg01??j38Tg001?j4WTg02HJj45Tg02I1j2VTg02I^R1j2UTg02J<j4STg02J^j8=Tg02KQj7RTg02L@j3OTg02M6j2NTg02MWj2?Tg00f4j1JTg02N8j2HTg02Nej2@Tg02OQj1PTg02P@j6QTg02Pkl;CTg02Qfj6FTg02RQj6TTg02SBR2j6]Tg01@Cl:\Tg004Mj6[Tg02T=j4ZTg02U0l9YTg02UXl:XTp-0R3g02VCR4f1R5f0R6CZp=9g00[MR7g00cCR8f2R9P5g01O9R:g02V\R;g02W9R<P6g02WVR=M9Yp=KP7P8P9P5P:P;P<P6P=g02X?M:Xp=Mg00b^R=#3R<#3#3R;#3#3#3R:#B#>%B;#>R;#I[%D;g01Af#DR>f4R?,6;#1f3R@5A7P7f5RA,6;#1f7RB,08f8RC/25%7<%7:'GR:'0P>f6R<PA%:A#1P?DERDp,4segsREf;RFPBP<C4RG12C</0F12F?/0C'<PEf=f<RH#;;8Ff9RIPCC4[[[[[X27108<16;<#1,2B/0:P>PAP?%:?#1P@DEP3P3^63R:P4P3P3P4P3P3P3P1CWR8C5RJP1P:\3P3P3\3P4P3P3P4P4C5RKC5P1P2P3P:P4PJC5g00^1P3P:P4P41V34R:PKPJP3P3P4P4P:P4P8P3P41U65X03X43g02XfCSG=G=FRPGg02Y\9O34R4/9G12BARGf:R3'0R816;I#1,23/0BR;'<R:PE%;F=8H3PCPBC4RJ[%:<#1RK,2BR2/03R1/<;RLPJ[P:PLP8P1PGP2P7P7^07%7=R=P7P7P5P6P7P7P5P91N56R2#71?56n011000003001010310103P7P7P5P91?65%J2n011000003001010310103n011010003001010210102X07X47R2AA756X37X>7R93K,H7RGP7P7AL>B<R>PGC5P0AM=29PB1@7BPAPKP7P>%P7PKPAP6EQM;CP3P31@73EFP;P;194;ETPE%;3=8FIPBP<C4RIPI194IE]M;CX?DP6PEP3P<PAC4PEPHPCPBPFP3P5P?P@P6M:\X9LW7O2W1W:W8P?P6E[W1X37W=X57X27W<X;7W@o"). Qed.
Lemma ro_cells_frame_s : forall m a bs (n : Z) A cs (s : Z),
  Z.of_nat (length bs) = n -> 0 <= a -> a + n <= 2^64 -> zsize A cs (Z.of_nat (cells_size cs)) s ->
  ro_cells segs m A cs -> (A + s <= a \/ a + n <= A) -> ro_cells segs (write_to_mem m (wa a) bs) A cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01yi001yh12H0h21nh31sh41xi011xh51Ah61Bh71Hh82Hah92Hdh:2Hlh;1ah<2bsh=2csh>1eh?5lemmah@1mi022x'i032y'p;1p;2p;3p;5p;4p;8p;7p;6p;;p;:p;9g00ONj13Tg017Nj1BTg017lj1>Tg0089j1ITg00LFj1DTg018Oj26Tg018oj11Tg00V1j3ATg007]j20Tg00;mR0j22Tg016Sj17Tg0171j2GTg01<Ij1:Tg02G0j5Ej3LTg01Dcj44Tg00Cej2<Tg01=ij1;Tg01??j38Tg001?j4WTg02HJj45Tg02I1j2VTg02I^R1j2UTg02J<j4STg02J^j8=Tg02KQj7RTg02L@j3OTg02M6j2NTg02MWj2?Tg00f4j1JTg02N8j2HTg02Nej2@Tg02OQj1PTg02P@j6QTg02Pkl;CTg02Qfj6FTg02RQj6TTg02SBR2j6]Tg01F@l:\Tg004Mj6[Tg02T=j4ZTg02U0l9YTg02UXl:XTp-0R3g02VCR4f1R5f0R6CZp=9g00[MR7g00cCR8f2R9P5g01O9R:g02V\R;g02W9R<P6g02WVR=M9Yp=KP7P8P9P5P:P;P<P6P=g02X?M:Xp=Mg00b^R=#3R<#3#3R;#3#3#3R:#B#>%B;#>R;#I[%D;g01Af#DR>f4R?,6;#1f3R@5A7P7f5RA,6;#1f7RB,08f8RC/25%7<%7:'GR:'0P>f6R<PA%:A#1P?DERDp,4segsREf;RFPBP<C4RG12C</0F12F?/0C'<PEf=f<RH#;;8Ff9RIPCC4[[[[[X27108<16;<#1,2B/0:P>PAP?%:?#1P@DEP3P3^63R:P4P3P3P4P3P3P3P1CWR8C5RJP1P:\3P3P3\3P4P3P3P4P4C5RKC5P1P2P3P:P4PJC5g00^1P3P:P4P41V34R:PKPJP3P3P4P4P:P4P8P3P41U65X03X43g02XfCSG=G=FRPGg02Y\9O34R4/9G12BARGf:R3'0R816;I#1,23/0BR;'<R:PE%;F=8H3PCPBC4RJ[%:<#1RK,2BR2/03R1/<;RLPJ[P:PLP8P1PGP2P7P7^07%7=R=P7P7P5P6P7P7P5P91N56R2#71?56n011000003001010310103P7P7P5P91?65%J2n011000003001010310103n011010003001010210102X07X47R2AA756X37X>7R93K,H7RGP7P7AL>B<R>PGC5P0AM=29PB1@7BPAPKP7P>%P7PKPAP6EQM;CP3P31@73EFP;P;194;ETPE%;3=8FIPBP<C4RIPI194IE]M;CX?DP6PEP3P<PAC4PEPHPCPBPFP3P5P?P@P6M:\X9LW7O2W1W:W8P?P6E[W1X37W=X57X27W<X;7W@o"). Qed.
Lemma bytes_at_write_other_s : forall m a bs (n : Z) A (cs : list byte) (s : Z),
  Z.of_nat (length bs) = n -> 0 <= a -> a + n <= 2^64 -> zsize A cs (Z.of_nat (length cs)) s ->
  bytes_at segs m A cs -> (A + s <= a \/ a + n <= A) -> bytes_at segs (write_to_mem m (wa a) bs) A cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01yi001yh12H0h21nh31sh41xi011xh51Ah61Bh71Hh82Hah92Hdh:2Hlh;1ah<2bsh=2csh>1eh?5lemmah@1mi022x'i032y'p;1p;2p;3p;5p;4p;8p;7p;6p;;p;:p;9g00ONj11Tg017Nj1CTg017lj1=Tg0089j1GTg00LFj1\Tg018Oj25Tg018oj16Tg00V1j3?Tg007]j20Tg00;mR0j22Tg016Sj17Tg0171j2ETg02G0j5Bj3FTg01Gcj44Tg00Cej2;Tg01=ij1:Tg01??j39Tg001?j4VTg02HJj43Tg02I1j2UTg02I^R1j2TTg02J<j4QTg02J^j8@Tg02KQj7MTg02L@j3LTg02M6j2ITg02MWj2>Tg00f4j1HTg02N8j2KTg02Nej2ATg02OQj1OTg02P@j6PTg02Pkl;<Tg02Qfj6DTg02RQj6RTg02SBR2j6STg01I?l:[Tg004Mj6ZTg02T=j4YTg02U0l9WTg02UXl:XTp-0R3g02VCR4f1R5f0R6CYp=8g00[MR7g00cCR8f2R9P5g01O9R:g02V\R;g02W9R<P6g02WVR=M9Wp=JP7P8P9P5P:P;P<P6P=g02X?M:Xp=Ng00b^R=#1R<#1#1R;#1#1#1R:#C#=%C;#=R;#G[%\;R>f4R?,5;#6R@f3RA5?7P7f5RB,5;#6RCf7RD,08f8RE/25%7<%7:'ER:'0P>f6R<PBPCP?DBRCp,4segsRFf;RGPDP<C4RH12E</0G12G?/0E';PFf=f<RI#:;9Gf9RJPEC4[[[[[X27108<15;<#6R8,2DRK/0:P>PBP?P@PADBP3P3^63R@P4P3P3P4P3P3P3P1CVR:C3RLP1P@\3P3P3\3P4P3P3P4P4C3RMC3P1P2P3P@P4PLC3g00^1P3P@P4P41U34R@PMPLP3P3P4P4P@P4P:P3P41T65X03X43g02XfCQG@G@FMPHg02Y\9L34R4/8H12DBRHf:R3'0R:15;J#6,23/0DR;';R@PF%:G=9I3PEPDC4RL[10K3RM/;;R2PL[P@P2P:PMPHPKP7P7^07%7=R=P7P7P5P6P7P7P5P91I56RK#71>56n011000003001010310103P7P7P5P91>65%HKn011000003001010310103n011010003001010210102X07X47RKA?756X37X>7R93J,K7RHP7P7AF>D<RMPHC3P0AN=K9PD1A7DPBP8P7PM%O7P8PBP6EPM;<P3P31A73EDP;P;184;ERPF%:3=9GJPDP<C4RJPJ184JESM;<X?CP6PFP3P<PBC4PFPIPGP3PEPDP5P?PAP6M:[X92W7O2W1W:W8P?P6EZW1X37X=>X57X27W<X;7W@o"). Qed.
Lemma u8arr_frame_s : forall m a bs (n : Z) A (xs : list byte) (s : Z),
  Z.of_nat (length bs) = n -> 0 <= a -> a + n <= 2^64 -> zsize A xs (Z.of_nat (length xs)) s ->
  u8arr segs m A xs -> (A + s <= a \/ a + n <= A) -> u8arr segs (write_to_mem m (wa a) bs) A xs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01yi001yh12H0h21nh31sh41xi011xh51Ah61Bh71Hh82Hah92Hdh:2Hlh;1ah<2bsh=1eh>5lemmah?1mh@2xsi022x'i032y'p;1p;2p;3p;5p;4p;8p;7p;6p;;p;:p;9g00ONj11Tg017Nj1CTg017lj1=Tg0089j1GTg00LFj1\Tg018Oj25Tg018oj16Tg00V1j3?Tg007]j20Tg00;mR0j22Tg016Sj17Tg0171j2ETg02G0j5Bj3FTg01Jgj44Tg00Cej2;Tg01=ij1:Tg01??j39Tg001?j4VTg02HJj43Tg02I1j2UTg02I^R1j2TTg02J<j4QTg02J^j8@Tg02KQj7MTg02L@j3LTg02M6j2ITg02MWj2>Tg00f4j1HTg02N8j2KTg02Nej2ATg02OQj1OTg02P@j6PTg02Pkl;<Tg02Qfj6DTg02RQj6RTg02SBR2j6STg01L@l:[Tg004Mj6ZTg02T=j4YTg02U0l9WTg02UXl:XTp-0R3g02VCR4f1R5f0R6CYp=8g00[MR7g00cCR8f2R9P5g01O9R:g02V\R;g02W9R<P6g02WVR=M9Wp=JP7P8P9P5P:P;P<P6P=g02X?M:Xp=Ng00b^R=#1R<#1#1R;#1#1#1R:#C#=%C;#=R;#G[%\;R>f4R?,5;#6R@f3RA5?7P7f5RB,5;#6RCf7RD,08f8RE/25%7<%7:'ER:'0P>f6R<PBPCP?DBRCp,4segsRFf;RGPDP<C4RH12E</0G12G?/0E';PFf=f<RI#:;9Gf9RJPEC4[[[[[X27108<15;<#6R8,2DRK/0:P>PBP?P@PADBP3P3^63R@P4P3P3P4P3P3P3P1CVR:C3RLP1P@\3P3P3\3P4P3P3P4P4C3RMC3P1P2P3P@P4PLC3g00^1P3P@P4P41U34R@PMPLP3P3P4P4P@P4P:P3P41T65X03X43g02XfCQG@G@FMPHg02Y\9L34R4/8H12DBRHf:R3'0R:15;J#6,23/0DR;';R@PF%:G=9I3PEPDC4RL[10K3RM/;;R2PL[P@P2P:PMPHPKP7P7^07%7=R=P7P7P5P6P7P7P5P91I56RK#71>56n011000003001010310103P7P7P5P91>65%HKn011000003001010310103n011010003001010210102X07X47RKA?756X37X=7R93J,K7RHP7P7AF>D<RMPHC3P0AN=K9PD1A7DPBP8P7PM%O7P8PBP6EPM;<P3P31A73EDP;P;184;ERPF%:3=9GJPDP<C4RJPJ184JESM;<X>CP6PFP3P<PBC4PFPIPEPDPGP3P5P?PAP6M:[X92W7O2W1W:W8P?P6EZW1X37X@>X57X27W<X;7W?o"). Qed.
Lemma u8ro_frame_s : forall m a bs (n : Z) A (xs : list byte) (s : Z),
  Z.of_nat (length bs) = n -> 0 <= a -> a + n <= 2^64 -> zsize A xs (Z.of_nat (length xs)) s ->
  u8ro segs m A xs -> (A + s <= a \/ a + n <= A) -> u8ro segs (write_to_mem m (wa a) bs) A xs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01yi001yh12H0h21nh31sh41xi011xh51Ah61Bh71Hh82Hah92Hdh:2Hlh;1ah<2bsh=1eh>5lemmah?1mh@2xsi022x'i032y'p;1p;2p;3p;5p;4p;8p;7p;6p;;p;:p;9g00ONj11Tg017Nj1CTg017lj1=Tg0089j1GTg00LFj1\Tg018Oj25Tg018oj16Tg00V1j3?Tg007]j20Tg00;mR0j22Tg016Sj17Tg0171j2ETg02G0j5Bj3FTg01T0j44Tg00Cej2;Tg01=ij1:Tg01??j39Tg001?j4VTg02HJj43Tg02I1j2UTg02I^R1j2TTg02J<j4QTg02J^j8@Tg02KQj7MTg02L@j3LTg02M6j2ITg02MWj2>Tg00f4j1HTg02N8j2KTg02Nej2ATg02OQj1OTg02P@j6PTg02Pkl;<Tg02Qfj6DTg02RQj6RTg02SBR2j6STg01UHl:[Tg004Mj6ZTg02T=j4YTg02U0l9WTg02UXl:XTp-0R3g02VCR4f1R5f0R6CYp=8g00[MR7g00cCR8f2R9P5g01O9R:g02V\R;g02W9R<P6g02WVR=M9Wp=JP7P8P9P5P:P;P<P6P=g02X?M:Xp=Ng00b^R=#1R<#1#1R;#1#1#1R:#C#=%C;#=R;#G[%\;R>f4R?,5;#6R@f3RA5?7P7f5RB,5;#6RCf7RD,08f8RE/25%7<%7:'ER:'0P>f6R<PBPCP?DBRCp,4segsRFf;RGPDP<C4RH12E</0G12G?/0E';PFf=f<RI#:;9Gf9RJPEC4[[[[[X27108<15;<#6R8,2DRK/0:P>PBP?P@PADBP3P3^63R@P4P3P3P4P3P3P3P1CVR:C3RLP1P@\3P3P3\3P4P3P3P4P4C3RMC3P1P2P3P@P4PLC3g00^1P3P@P4P41U34R@PMPLP3P3P4P4P@P4P:P3P41T65X03X43g02XfCQG@G@FMPHg02Y\9L34R4/8H12DBRHf:R3'0R:15;J#6,23/0DR;';R@PF%:G=9I3PEPDC4RL[10K3RM/;;R2PL[P@P2P:PMPHPKP7P7^07%7=R=P7P7P5P6P7P7P5P91I56RK#71>56n011000003001010310103P7P7P5P91>65%HKn011000003001010310103n011010003001010210102X07X47RKA?756X37X=7R93J,K7RHP7P7AF>D<RMPHC3P0AN=K9PD1A7DPBP8P7PM%O7P8PBP6EPM;<P3P31A73EDP;P;184;ERPF%:3=9GJPDP<C4RJPJ184JESM;<X>CP6PFP3P<PBC4PFPIPEPDPGP3P5P?PAP6M:[X92W7O2W1W:W8P?P6EZW1X37X@>X57X27W<X;7W?o"). Qed.
Lemma u32arr_frame_s : forall m a bs (n : Z) A (ws : list word) (s : Z),
  Z.of_nat (length bs) = n -> 0 <= a -> a + n <= 2^64 -> zsize A ws (4 * Z.of_nat (length ws)) s ->
  u32arr segs m A ws -> (A + s <= a \/ a + n <= A) -> u32arr segs (write_to_mem m (wa a) bs) A ws.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01yi001yh12H0h21nh31sh41xi011xh51Ah61Bh71Hh82Hah92Hdh:2Hlh;1ah<2bsh=1eh>5lemmah?1mh@2wsi022x'i032y'p;1p;2p;3p;5p;4p;8p;7p;6p;;p;:p;9g00ONj14Tg017Nj1BTg017lj1>Tg0089j1ITg00LFj1DTg018Oj22Tg018oj13Tg00V1j3ATg007]j20Tg00;mR0j21Tg016Sj17Tg0171j2GTg01O9R1j2:Tg02G0j5Ej3LTg01M_j45Tg00Cej2<Tg01=ij1;Tg01??j38Tg001?j4WTg02HJj46Tg02I1j2VTg02I^R2j2UTg02J<j4STg02J^j8=Tg02KQj7RTg02L@j3OTg02M6j2NTg02MWj2?Tg00f4j1JTg02N8j2HTg02Nej2@Tg02OQj1PTg02P@j6QTg02Pkl;CTg02Qfj6FTg02RQj6TTg02SBR3j6]Tg01OVl:\Tg004Mj6[Tg02T=j4ZTg02U0l9YTg02UXl:XTp-0R4g02VCR5f1R6f0R7CZp=9g00[MR8g00cCR9f2R:P6P1g02V\R;g02W9R<P7g02WVR=M9Yp=KP8P9P:P6P1P;P<P7P=g02X?M:Xp=Mg00b^R=#4R<#4R;#4R1#4#4#4R>#B#>R?%B1#>R1#I[%D1%D?R@f4RA,21#3f3RB5A8P8f5RC,21#3f7RD,09f8RE/16%7<%7>'GR>'0P@f6R<PC%7;R;12?C#3':PADERFp,4segsRGf;RHPDP<C5RI11E</0H11HA/0E'<PGf=f<RJ#;;8Hf9RKPEC5[[[[[X28109<121<#3,1D/0>P@PCPA12?A#3,:;PBDEP4P4^64R>P5P4P4P5P4P4P4P2CWR9C6RLP2P>\4P4P4\4P5P4P4P5P5C6RMC6P2P3P4P>P5PLC6g00^1P4P>P5P51V45R>PMPLP4P4P5P5P>P5P9P4P51U76X04X44g02XfCSG=G=FRPIg02Y\9O45R5/9I11DCRIf:R4'0R9121K#3,14/0DR1'<R>PG%;H=8J4PEPDC5RL[12?<#3,:;R;,1DR?/04RM/<1R3PL[P>P3P9PMPIP?P8P8^08%7=R=P8P8P6P7P8P8P6P:1N67R?#71?67n011000003001010310103P8P8P6P:1?76%J?n011000003001010310103n011010003001010210102X08X48R?AA867X38X=8R:3K,H8RIP8P8AL@D<R@PIC6P0AM=?:PD1@8DPCP;P8P@%P8P;PCP7EQM;CP4P41@84EFP1P11951ETPG%;4=8HKPDP<C5RKPK195KE]M;CX>FP7PGP4P<PCC5PGPJPEPDPHP4P6PAPBP7M:\X93W7O2W1W:W8PAP7E[W1X38W@X58X28W<X;8W?o"). Qed.
Lemma u64arr_frame_s : forall m a bs (n : Z) A (ws : list word) (s : Z),
  Z.of_nat (length bs) = n -> 0 <= a -> a + n <= 2^64 -> zsize A ws (8 * Z.of_nat (length ws)) s ->
  u64arr segs m A ws -> (A + s <= a \/ a + n <= A) -> u64arr segs (write_to_mem m (wa a) bs) A ws.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "p'0h01yi001yh12H0h21nh31sh41xi011xh51Ah61Bh71Hh82Hah92Hdh:2Hlh;1ah<2bsh=1eh>5lemmah?1mh@2wsi022x'i032y'p;1p;2p;3p;5p;4p;8p;7p;6p;;p;:p;9g00ONj14Tg017Nj1BTg017lj1>Tg0089j1ITg00LFj1DTg018Oj22Tg018oj13Tg00V1j3ATg007]j20Tg00;mR0j21Tg016Sj17Tg0171j2GTg01O9R1j2:Tg02G0j5Ej3LTg01Q6j45Tg00Cej2<Tg01=ij1;Tg01??j38Tg001?j4WTg02HJj46Tg02I1j2VTg02I^R2j2UTg02J<j4STg02J^j8=Tg02KQj7RTg02L@j3OTg02M6j2NTg02MWj2?Tg00f4j1JTg02N8j2HTg02Nej2@Tg02OQj1PTg02P@j6QTg02Pkl;CTg02Qfj6FTg02RQj6TTg02SBR3j6]Tg01RPl:\Tg004Mj6[Tg02T=j4ZTg02U0l9YTg02UXl:XTp-0R4g02VCR5f1R6f0R7CZp=9g00[MR8g00cCR9f2R:P6P1g02V\R;g02W9R<P7g02WVR=M9Yp=KP8P9P:P6P1P;P<P7P=g02X?M:Xp=Mg00b^R=#4R<#4#4R;#4#4#4R1#B#>R>%B;#>R?#I[%D?%D>R@f4RA,2?#3f3RB5A8P8f5RC,2?#3f7RD,09f8RE/16%7<%71'GR1'0P@f6R<PC%7;R;12>C#3':PADERFp,4segsRGf;RHPDP<C5RI11E</0H11HA/0E'<PGf=f<RJ#;;8Hf9RKPEC5[[[[[X28109<12?<#3,1D/01P@PCPA12>A#3,:;PBDEP4P4^64R1P5P4P4P5P4P4P4P2CWR9C6RLP2P1\4P4P4\4P5P4P4P5P5C6RMC6P2P3P4P1P5PLC6g00^1P4P1P5P51V45R1PMPLP4P4P5P5P1P5P9P4P51U76X04X44g02XfCSG=G=FRPIg02Y\9O45R5/9I11DCRIf:R4'0R912?K#3,14/0DR?'<R1PG%;H=8J4PEPDC5RL[12><#3,:;R;,1DR>/04RM/<?R3PL[P1P3P9PMPIP>P8P8^08%7=R=P8P8P6P7P8P8P6P:1N67R>#71?67n011000003001010310103P8P8P6P:1?76%J>n011000003001010310103n011010003001010210102X08X48R>AA867X38X=8R:3K,H8RIP8P8AL@D<R@PIC6P0AM=>:PD1@8DPCP;P8P@%P8P;PCP7EQM;CP4P41@84EFP?P?195?ETPG%;4=8HKPDP<C5RKPK195KE]M;CX>FP7PGP4P<PCC5PGPJPEPDPHP4P6PAPBP7M:\X93W7O2W1W:W8PAP7E[W1X38W@X58X28W<X;8W?o"). Qed.

Lemma rw_cells_transport_s : forall W m m' A cs (s : Z),
  munch W m m' -> wmono segs m m' -> zsize A cs (Z.of_nat (cells_size cs)) s ->
  rw_cells segs m A cs -> zdis W A s -> rw_cells segs m' A cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Ah11Bh21Hh32H0h42Hdh52MUh61Wh72WMh82csh95lemmah:1mh;2m'h<1sh=2s2h>1xh?1yp;1p;3p;5p;4p;2p;8p;7p;6p;;p;:g00LFj1@Tg00ONj11Tg017Nj19Tg017lj1?Tg0089j1PTg01Y^j3LTg01[9j3ITg01<Ij14Tg018oj15Tg02G0j5=j3GTg001?j4CTg02HJj40Tg02I1j2ATg02I^R0j2OTg02J<j4NTg02J^j8>Tg02KQj7KTg01:lj42Tg02L@j37Tg02T=j4;Tg02ZLR1j36j1FTg00V1j18Tg02[dj43Tg02\[j4ETg02Nej2:Tg02Pkj8Hl;<Tg02OQj1DTg02P@j6JTg02SBR2j6BTg01cPl:MTg011]#@R3g00b^#1#1#1R4#1#1#1#9#?%94#?#P[R4g00[MR5g01Af#@R6f5R7f4R8f3R93Lp,4segsR:?I78P6P8P9%49#5f2D=P6P7P8%48#5P9D=p-0R;P;^1;R<g02VCR=P;P;P=P;P;P;P0CCR>C0R?P0P<\;P;P;\;P=P;P;P=P=C0R@C0P0P2P;P<P=P?C0g00^1P;P<P=P=1A;=R<P@P?P;P;P=P=P<P=P>P;P=f0R>f1R<'OX?;X>;g02XfCNG>G>FKP:f8R?f6R@P7C2R2P;P=g02Y\R097;=RAP2C;f9R2?6@8RBP:P?f7RCP@C2RD[%47#5RE962@RFPD[PBPFP5P;^=5RB%85RDP5P;AG6@7R6P=C0RG%F2P3PB\5RH%83RIP5PBPDPGC0RDP1PH\3RJP3PHPIPDC0RIP3PHPDP5PBPGP5P;P=P0C3C3C397JIP1CEP21:32GHP@1:5@P8PEP5P6%D5PEP8P>EJM;<P:PCP@P7C2REPEP;P=PAPEC;EBM;<W9P>P:PCP7P8C2P:f:P2P?PCP@P<P8P9P>M:MX4FW2O2W3W7W5X<5W8W0X;4W:W6o"). Qed.
Lemma ro_cells_transport_s : forall W m m' A cs (s : Z),
  munch W m m' -> wmono segs m m' -> zsize A cs (Z.of_nat (cells_size cs)) s ->
  ro_cells segs m A cs -> zdis W A s -> ro_cells segs m' A cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Ah11Bh21Hh32H0h42Hdh52MUh61Wh72WMh82csh95lemmah:1mh;2m'h<1sh=2s2h>1xh?1yp;1p;3p;5p;4p;2p;8p;7p;6p;;p;9g00LFj1@Tg00ONj11Tg017Nj19Tg017lj1?Tg0089j1PTg01Y^j3LTg01[9j3ITg01<Ij14Tg018oj15Tg02G0j5=j3GTg001?j4CTg02HJj40Tg02I1j2ATg02I^R0j2OTg02J<j4NTg02J^j8>Tg02KQj7KTg01Dcj42Tg02L@j37Tg02T=j4;Tg02ZLR1j36j1FTg00V1j18Tg02[dj43Tg02\[j4ETg02Nej2:Tg02Pkj8Hl;<Tg02OQj1DTg02P@j6JTg02SBR2j6BTg01e8l9MTg011]#@R3g00b^#1#1#1R4#1#1#1#9#?%94#?#P[R4g00[MR5g01Af#@R6f5R7f4R8f3R93Lp,4segsR:?I78P6P8P9%49#5f2D=P6P7P8%48#5P9D=p-0R9P9^19R;g02VCR<P9P9P<P9P9P9P0CCR=C0R>P0P;\9P9P9\9P<P9P9P<P<C0R?C0P0P2P9P;P<P>C0g00^1P9P;P<P<1A9<R;P?P>P9P9P<P<P;P<P=P9P<f0R=f1R;'OX?9X>9g02XfCNG>G>FKP:f8R>f6R?P7C2R2P9P<g02Y\R0979<R@P2C;f9R2?6?8RAP:P>f7RBP?C2RC[%47#5RD962?REPC[PAPEP5P9^=5RA%85RCP5P9AG6?7R6P<C0RF%F2P3PA\5RG%83RHP5PAPCPFC0RCP1PG\3RIP3PGPHPCC0RHP3PGPCP5PAPFP5P9P<P0C3C3C397IHP1CEP21:32GHP?1:5?P8PDP5P6%D5PDP8P=EJM;<P:PBP?P7C2RDPDP9P<P@PDC;EBM;<W9P=P:PBP7P8C2P:f:P2P>PBP?P;P8P=M9MX4EW2O2W3W7W5X<5W8W0X;4W:W6o"). Qed.
Lemma bytes_at_transport_s : forall W m m' A (cs : list byte) (s : Z),
  munch W m m' -> wmono segs m m' -> zsize A cs (Z.of_nat (length cs)) s ->
  bytes_at segs m A cs -> zdis W A s -> bytes_at segs m' A cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Ah11Bh21Hh32H0h42Hdh52MUh61Wh72WMh82csh95lemmah:1mh;2m'h<1sh=2s2h>1xh?1yp;1p;3p;2p;5p;4p;8p;7p;6p;;p;9g00LFj1@Tg00ONj11Tg017Nj19Tg017lj1?Tg0089j1PTg01Y^j3LTg01[9j3ITg018Oj24Tg018oj15Tg02G0j5=j3GTg001?j4CTg02HJj40Tg02I1j2ATg02I^R0j2OTg02J<j4NTg02J^j8>Tg02KQj7KTg01Gcj42Tg02L@j37Tg02T=j4;Tg02ZLR1j36j1FTg00V1j18Tg02[dj43Tg02\[j4ETg02Nej2:Tg02Pkj8Hl;<Tg02OQj1DTg02P@j6JTg02SBR2j6BTg01_ll9MTg011]#@R3g00b^#1#1#1R4#1#1#1#9#?%94#?R4#P[R5g00[MR6%@4R7f5R8f4R9f3R:3Lp,4segsR;?I89P7P9P:144:#5f2D=P7P8P91449#5P:D=p-0R:P:^1:R<g02VCR=P:P:P=P:P:P:P0CCR>C0R?P0P<\:P:P:\:P=P:P:P=P=C0R@C0P0P2P:P<P=P?C0g00^1P:P<P=P=1A:=R<P@P?P:P:P=P=P<P=P>P:P=f0R>f1R<'OX?:X>:g02XfCNG>G>FKP;f8R?f6R@P8C2R2P:P=g02Y\R097:=RAP2C;f9R2?6@9RBP;P?f7RCP@C2RD[1448#5R4962@REPD[PBPEP6P:^=6RB%86RDP6P:AG7@8R7P=C0RF%F2P3PB\6RG%83RHP6PBPDPFC0RDP1PG\3RIP3PGPHPDC0RHP3PGPDP6PBPFP6P:P=P0C3C3C397IHP1CEP21:32GHP@1:6@P9P4P6P7%D6P4P9P>EJM;<P;PCP@P8C2R4P4P:P=PAP4C;EBM;<W9P>P;PCP8P9C2P;f:P2P?PCP@P<P9P>M9MX4EW2O2W3W7W5X<6W8W0X;5W:W6o"). Qed.
Lemma u8arr_transport_s : forall W m m' A (xs : list byte) (s : Z),
  munch W m m' -> wmono segs m m' -> zsize A xs (Z.of_nat (length xs)) s ->
  u8arr segs m A xs -> zdis W A s -> u8arr segs m' A xs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Ah11Bh21Hh32H0h42Hdh52MUh61Wh72WMh85lemmah91mh:2m'h;1sh<2s2h=1xh>2xsh?1yp;1p;3p;2p;5p;4p;8p;7p;6p;;p;:g00LFj1@Tg00ONj11Tg017Nj19Tg017lj1?Tg0089j1PTg01Y^j3LTg01[9j3ITg018Oj24Tg018oj15Tg02G0j5=j3GTg001?j4CTg02HJj40Tg02I1j2ATg02I^R0j2OTg02J<j4NTg02J^j8>Tg02KQj7KTg01Jgj42Tg02L@j37Tg02T=j4;Tg02ZLR1j36j1FTg00V1j18Tg02[dj43Tg02\[j4ETg02Nej2:Tg02Pkj8Hl;<Tg02OQj1DTg02P@j6JTg02SBR2j6BTg01f`l:MTg011]#@R3g00b^#1#1#1R4#1#1#1#9#?%94#?R4#P[R5g00[MR6%@4R7f5R8f4R9f3R:3Lp,4segsR;?I89P7P9P:144:#5f2D=P7P8P91449#5P:D=p-0R<P<^1<R=g02VCR>P<P<P>P<P<P<P0CCR?C0R@P0P=\<P<P<\<P>P<P<P>P>C0RAC0P0P2P<P=P>P@C0g00^1P<P=P>P>1A<>R=PAP@P<P<P>P>P=P>P?P<P>f0R?f1R='OX?<X=<g02XfCNG>G>FKP;f8R@f6RAP8C2R2P<P>g02Y\R097<>RBP2C;f9R2?6A9RCP;P@f7RDPAC2RE[1448#5R4962ARFPE[PCPFP6P<^<6RC%86REP6P<AG7A8R7P>C0RG%F2P3PC\6RH%83RIP6PCPEPGC0REP1PH\3RJP3PHPIPEC0RIP3PHPEP6PCPGP6P<P>P0C3C3C397JIP1CEP21:32GHPA1:6AP9P4P6P7%D6P4P9P?EJM;<P;PDPAP8C2R4P4P<P>PBP4C;EBM;<W8P?P;PDP8P9C2P;f:P2P@PDPAP=P9P:P?M:MX4FW2O2W3W7W5X;6W>W0X:5W9W6o"). Qed.
Lemma u8ro_transport_s : forall W m m' A (xs : list byte) (s : Z),
  munch W m m' -> wmono segs m m' -> zsize A xs (Z.of_nat (length xs)) s ->
  u8ro segs m A xs -> zdis W A s -> u8ro segs m' A xs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Ah11Bh21Hh32H0h42Hdh52MUh61Wh72WMh85lemmah91mh:2m'h;1sh<2s2h=1xh>2xsh?1yp;1p;3p;2p;5p;4p;8p;7p;6p;;p;9g00LFj1@Tg00ONj11Tg017Nj19Tg017lj1?Tg0089j1PTg01Y^j3LTg01[9j3ITg018Oj24Tg018oj15Tg02G0j5=j3GTg001?j4CTg02HJj40Tg02I1j2ATg02I^R0j2OTg02J<j4NTg02J^j8>Tg02KQj7KTg01T0j42Tg02L@j37Tg02T=j4;Tg02ZLR1j36j1FTg00V1j18Tg02[dj43Tg02\[j4ETg02Nej2:Tg02Pkj8Hl;<Tg02OQj1DTg02P@j6JTg02SBR2j6BTg01kKl9MTg011]#@R3g00b^#1#1#1R4#1#1#1#9#?%94#?R4#P[R5g00[MR6%@4R7f5R8f4R9f3R:3Lp,4segsR;?I89P7P9P:144:#5f2D=P7P8P91449#5P:D=p-0R:P:^1:R<g02VCR=P:P:P=P:P:P:P0CCR>C0R?P0P<\:P:P:\:P=P:P:P=P=C0R@C0P0P2P:P<P=P?C0g00^1P:P<P=P=1A:=R<P@P?P:P:P=P=P<P=P>P:P=f0R>f1R<'OX?:X=:g02XfCNG>G>FKP;f8R?f6R@P8C2R2P:P=g02Y\R097:=RAP2C;f9R2?6@9RBP;P?f7RCP@C2RD[1448#5R4962@REPD[PBPEP6P:^<6RB%86RDP6P:AG7@8R7P=C0RF%F2P3PB\6RG%83RHP6PBPDPFC0RDP1PG\3RIP3PGPHPDC0RHP3PGPDP6PBPFP6P:P=P0C3C3C397IHP1CEP21:32GHP@1:6@P9P4P6P7%D6P4P9P>EJM;<P;PCP@P8C2R4P4P:P=PAP4C;EBM;<W8P>P;PCP8P9C2P;f:P2P?PCP@P<P9P>M9MX4EW2O2W3W7W5X;6W>W0X:5W9W6o"). Qed.
Lemma u32arr_transport_s : forall W m m' A (ws : list word) (s : Z),
  munch W m m' -> wmono segs m m' -> zsize A ws (4 * Z.of_nat (length ws)) s ->
  u32arr segs m A ws -> zdis W A s -> u32arr segs m' A ws.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Ah11Bh21Hh32H0h42Hdh52MUh61Wh72WMh85lemmah91mh:2m'h;1sh<2s2h=2wsh>1xh?1yp;1p;3p;2p;5p;4p;8p;7p;6p;;p;:g00LFj1ATg00ONj11Tg017Nj18Tg017lj1<Tg0089j1RTg01Y^j3OTg01[9j3LTg016Sj1JTg018Oj24Tg018oj15Tg01O9j26Tg02G0j5@j3ITg001?j4BTg02HJj40Tg02I1j2QTg02I^R0j2PTg02J<j4NTg02J^j8=Tg02KQj7MTg01M_j42Tg02L@j3;Tg02T=j47Tg02ZLR1j3:j1GTg00V1j19Tg02[dj43Tg02\[j4HTg02Nej2?Tg02Pkj8Fl;>Tg02OQj1KTg02P@j6ETg02SBR2j6DTg01hCl:CTg011]#AR3g00b^#1#1R4#1R5#1#1#1#8#<R6%85#<#R[R5g00[MR7%A6R8f5R9f4R:f3R;3Op,4segsR<?L9:P8P:P;%J4R4146;#5'6f2D@P8P9P:146:#5,64P;D@p-0R=P=^1=R>g02VCR?P=P=P?P=P=P=P0CBR@C0RAP0P>\=P=P=\=P?P=P=P?P?C0RBC0P0P2P=P>P?PAC0g00^1P=P>P?P?1Q=?R>PBPAP=P=P?P?P>P?P@P=P?f0R@f1R>'PX?=X>=g02XfCNG=G=FMP<f8RAf6RBP9C2R2P=P?g02Y\R09;=?RCP2C7f9R2?:B:RDP<PAf7REPBC2RF[1469#5,64R49:2BR6PF[PDP6P7P=^<7RD%97RFP7P=AI8B9R8P?C0RG%G2P3PD\7RH%93RIP7PDPFPGC0RFP1PH\3RJP3PHPIPFC0RIP3PHPFP7PDPGP7P=P?P0C3C3C39;JIP1CHP21?32GFPB1?7BP:P4P7P8%K7P4P:P@EEM;>P<PEPBP9C2R4P4P=P?PCP4C7EDM;>W8P@P<PEP9P:C2P<f:P2PAPEPBP>P:P;P@M:CX46W2O2W3W7W5X;7W=W0X:5W9W6o"). Qed.
Lemma u64arr_transport_s : forall W m m' A (ws : list word) (s : Z),
  munch W m m' -> wmono segs m m' -> zsize A ws (8 * Z.of_nat (length ws)) s ->
  u64arr segs m A ws -> zdis W A s -> u64arr segs m' A ws.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) ["WithSegs"] "h01Ah11Bh21Hh32H0h42Hdh52MUh61Wh72WMh85lemmah91mh:2m'h;1sh<2s2h=2wsh>1xh?1yp;1p;3p;2p;5p;4p;8p;7p;6p;;p;:g00LFj1ATg00ONj11Tg017Nj18Tg017lj1<Tg0089j1RTg01Y^j3OTg01[9j3LTg016Sj1JTg018Oj24Tg018oj15Tg01O9j26Tg02G0j5@j3ITg001?j4BTg02HJj40Tg02I1j2QTg02I^R0j2PTg02J<j4NTg02J^j8=Tg02KQj7MTg01Q6j42Tg02L@j3;Tg02T=j47Tg02ZLR1j3:j1GTg00V1j19Tg02[dj43Tg02\[j4HTg02Nej2?Tg02Pkj8Fl;>Tg02OQj1KTg02P@j6ETg02SBR2j6DTg01igl:CTg011]#AR3g00b^#1#1#1R4#1#1#1#8#<R5%84#<#R[R6g00[MR7%A5R8f5R9f4R:f3R;3Op,4segsR<?L9:P8P:P;%J4R4145;#5'6f2D@P8P9P:145:#5,64P;D@p-0R=P=^1=R>g02VCR?P=P=P?P=P=P=P0CBR@C0RAP0P>\=P=P=\=P?P=P=P?P?C0RBC0P0P2P=P>P?PAC0g00^1P=P>P?P?1Q=?R>PBPAP=P=P?P?P>P?P@P=P?f0R@f1R>'PX?=X>=g02XfCNG=G=FMP<f8RAf6RBP9C2R2P=P?g02Y\R09;=?RCP2C7f9R2?:B:RDP<PAf7REPBC2RF[1459#5,64R49:2BR5PF[PDP5P7P=^<7RD%97RFP7P=AI8B9R8P?C0RG%G2P3PD\7RH%93RIP7PDPFPGC0RFP1PH\3RJP3PHPIPFC0RIP3PHPFP7PDPGP7P=P?P0C3C3C39;JIP1CHP21?32GFPB1?7BP:P4P7P8%K7P4P:P@EEM;>P<PEPBP9C2R4P4P=P?PCP4C7EDM;>W8P@P<PEP9P:C2P<f:P2PAPEPBP>P:P;P@M:CX45W2O2W3W7W5X;7W=W0X:6W9W6o"). Qed.

End WithSegs.

Ltac zh_trace_new H := idtac.
Ltac zh_trace_hit H := idtac.

Ltac zh_settle D :=
  let T := type of D in
  first [ match goal with
          | X : _ |- _ => lazymatch constr:(X) with D => fail | _ => idtac end;
                        lazymatch T with context [X] => move D before X end
          end
        | move D at top
        | idtac ].

Ltac zh_worthy p := lazymatch p with (_ :: _) => idtac end.

Ltac zh_szC p := constr:(Z.of_nat (cells_size p)).
Ltac zh_szB p := constr:(Z.of_nat (@length byte p)).
Ltac zh_sz4 p := constr:((4 * Z.of_nat (@length word p))%Z).
Ltac zh_sz8 p := constr:((8 * Z.of_nat (@length word p))%Z).

Ltac zh_clear_stale A :=
  repeat match goal with
  | S : zsize A ?L _ _ |- _ => clear S; try clear L
  end.

Ltac zh_get sz A p H k :=
  let r := zh_find A p in
  lazymatch r with
  | (?L, ?S, ?s) => k L S s
  | tt =>
      let ep := sz p in let s := size_lit ep in
      zh_clear_stale A;
      let L := fresh "zhL" in let S := fresh "zhS" in
      pose (L := zhandle p); move L after H; zh_trace_new H;
      let e := sz L in
      assert (S : zsize A L e s) by (exact (@eq_refl Z s));
      move S after H;
      k L S s
  end.

Ltac zh_succ A L body s H' k :=
  let L' := fresh "zhL" in let S' := fresh "zhS" in
  pose (L' := zhandle body); move L' after H';
  assert (S' : zsize A L' (Z.of_nat (cells_size L')) s) by (exact (@eq_refl Z s));
  move S' after H';

  repeat match goal with S : zsize A L _ _ |- _ => clear S end;
  k L' S'.

Ltac zh_bound bound_lem segs m K A p L H k :=
  lazymatch goal with
  | B : dfact (0 <= A /\ A + Z.of_nat ?sn <= 2 ^ 64)%Z |- _ => k B sn
  | _ => let sn := eval cbv beta iota zeta delta [cells_size csize Nat.add] in (cells_size p) in
         lazymatch sn with O => idtac | S _ => idtac end;
         let B := fresh "zhB" in
         change (K segs m A L) in H;
         assert (B : dfact (0 <= A /\ A + Z.of_nat sn <= 2 ^ 64)%Z) by (exact (bound_lem segs m A L H));
         change (K segs m A p) in H;
         move B after H;
         k B sn
  end.

Ltac zh_live A :=
  match goal with
  | _ : rw_cells _ _ A _ |- _ => idtac
  | _ : ro_cells _ _ A _ |- _ => idtac
  | _ : bytes_at _ _ A _ |- _ => idtac
  | _ : u8arr _ _ A _ |- _ => idtac
  | _ : u8ro _ _ A _ |- _ => idtac
  | _ : u32arr _ _ A _ |- _ => idtac
  | _ : u64arr _ _ A _ |- _ => idtac
  end.
Ltac zh_gc :=
  repeat match goal with
  | S : zsize ?A ?L _ _ |- _ => tryif zh_live A then fail else (clear S; try clear L)
  end;
  repeat match goal with
  | B : dfact (0 <= ?A /\ ?A + Z.of_nat _ <= 2 ^ 64)%Z |- _ => tryif zh_live A then fail else clear B
  end.

Ltac zh_drop_all_tac :=
  repeat match goal with
  | B : dfact _ |- _ => clear B
  | D : zsep _ _ _ _ |- _ => clear D
  | D : zins _ _ _ |- _ => clear D
  | D : zdis _ _ _ |- _ => clear D
  end;
  zh_drop_all.

Ltac zh_drop_defs :=
  repeat match goal with S : zsize _ _ _ _ |- _ => clear S end;
  repeat match goal with L := @zhandle _ _ |- _ => clear L end.

Tactic Notation "clear" ne_hyp_list(hs) := first [ clear hs | zh_drop_all_tac; clear hs ].
Tactic Notation "revert" ne_hyp_list(hs) := first [ revert hs | zh_drop_all_tac; revert hs ].
Tactic Notation "generalize" "dependent" constr(c) := zh_drop_all_tac; generalize dependent c.

Ltac zh_tgt := lazymatch goal with T : ztgt ?A ?sT ?kz |- _ => constr:((A, sT, kz)) | _ => constr:(tt) end.

Ltac zt_sep A sT A2 s2 k kfail :=
  lazymatch goal with
  | D : zsep A sT A2 s2 |- _ => k D
  | _ : znot (zsep A sT A2 s2) |- _ => kfail
  | _ => let D := fresh "zhD" in
         tryif assert (D : zsep A sT A2 s2) by (unfold zsep; first [ lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ])
         then (zh_settle D; k D)
         else (let N := fresh "zhN" in assert (N : znot (zsep A sT A2 s2)) by exact I; zh_settle N; kfail)
  end.

Ltac zt_go K lem segs m a bs n A2 L s Ha Hl S H p side :=
  first [ apply (lem segs m a bs n A2 L s (@eq_refl Z n) Ha Hl S) in H;
          [ change (K segs (write_to_mem m (wa a) bs) A2 p) in H; zh_trace_hit H
          | side ]
        | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ].
Ltac zt_store1 K lem sz segs m a bs SC tgt H A2 p :=
  zh_worthy p;
  zh_get sz A2 p H ltac:(fun L S s =>
    let n := len_term bs in
    let Ha := constr:(proj1 SC) in let Hl := constr:(proj1 (proj2 SC)) in
    change (K segs m A2 L) in H;
    lazymatch tgt with
    | (?A, ?sT, ?kz) =>
        zt_sep A sT A2 s
          ltac:(fun D => zt_go K lem segs m a bs n A2 L s Ha Hl S H p
                           ltac:(first [ exact (zsep_store A sT A2 s kz n D (@eq_refl bool true))
                                       | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]))
          ltac:(zt_go K lem segs m a bs n A2 L s Ha Hl S H p
                  ltac:(first [ lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]))
    | tt => zt_go K lem segs m a bs n A2 L s Ha Hl S H p
              ltac:(first [ lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ])
    end).

Ltac zt_ins Wq A sT k kfail :=
  lazymatch goal with
  | I : zins Wq A sT |- _ => k I
  | _ : znot (zins Wq A sT) |- _ => kfail
  | _ => let I := fresh "zhI" in
         tryif assert (I : zins Wq A sT) by (unfold zins; first [ lia | simpl_sizes; slia | cbn [inside]; simpl_sizes; slia ])
         then (zh_settle I; k I)
         else (let N := fresh "zhN" in assert (N : znot (zins Wq A sT)) by exact I; zh_settle N; kfail)
  end.

Ltac zt_dis W A2 s2 k kfail :=
  lazymatch goal with
  | D : zdis W A2 s2 |- _ => k D
  | _ : znot (zdis W A2 s2) |- _ => kfail
  | _ => let D := fresh "zhW" in
         tryif assert (D : zdis W A2 s2) by (unfold zdis; cbn [disjoint_from]; simpl_sizes; first [ slia | simpl_arr_sizes; slia ])
         then (zh_settle D; k D)
         else (let N := fresh "zhN" in assert (N : znot (zdis W A2 s2)) by exact I; zh_settle N; kfail)
  end.
Ltac zt_call1 K lem sz segs W m m' MU WM H A2 p :=
  zh_worthy p;
  zh_get sz A2 p H ltac:(fun L S s =>
    change (K segs m A2 L) in H;
    first [ zt_dis W A2 s
              ltac:(fun D => apply (lem segs W m m' A2 L s MU WM S) in H;
                             [ change (K segs m' A2 p) in H; zh_trace_hit H | exact D ])
              ltac:(fail)
          | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]).

Local Open Scope bv_scope.

Ltac transport_chunks_sc segs m a bs SC X b :=
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ zt_store1 bytes_at bytes_at_write_other_s zh_szB segs m a bs SC ltac:(zh_tgt) H A2 bs2
            | tr_lit H (bytes_at_write_other_lit segs m a bs X b A2 bs2 SC) b A2 constr:(Z.of_nat (@length byte bs2))
            | tr_sb H (bytes_at_write_other_sb segs m a bs X b) (bytes_at_write_other_sb0 segs m a bs X b) chk_sb b X A2 constr:(Z.of_nat (@length byte bs2))
            | apply (bytes_at_write_other_h segs m a bs X b A2 bs2 SC) in H; [ | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_write segs m A2 n2 (wa a) bs) in H
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ zt_store1 rw_cells rw_cells_frame_s zh_szC segs m a bs SC ltac:(zh_tgt) H A2 cs2
            | tr_lit H (rw_cells_frame_lit segs m a bs X b A2 cs2 SC) b A2 constr:(Z.of_nat (cells_size cs2))
            | tr_sb H (rw_cells_frame_sb segs m a bs X b) (rw_cells_frame_sb0 segs m a bs X b) chk_sb b X A2 constr:(Z.of_nat (cells_size cs2))
            | apply (rw_cells_frame_h segs m a bs X b A2 cs2 SC) in H; [ | simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ zt_store1 ro_cells ro_cells_frame_s zh_szC segs m a bs SC ltac:(zh_tgt) H A2 cs2
            | tr_lit H (ro_cells_frame_lit segs m a bs X b A2 cs2 SC) b A2 constr:(Z.of_nat (cells_size cs2))
            | tr_sb H (ro_cells_frame_sb segs m a bs X b) (ro_cells_frame_sb0 segs m a bs X b) chk_sb b X A2 constr:(Z.of_nat (cells_size cs2))
            | apply (ro_cells_frame_h segs m a bs X b A2 cs2 SC) in H; [ | simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ zt_store1 u8arr u8arr_frame_s zh_szB segs m a bs SC ltac:(zh_tgt) H A2 xs
            | tr_lit H (u8arr_frame_lit segs m a bs X b A2 xs SC) b A2 constr:(Z.of_nat (@length byte xs))
            | tr_sb H (u8arr_frame_sb segs m a bs X b) (u8arr_frame_sb0 segs m a bs X b) chk_sb b X A2 constr:(Z.of_nat (@length byte xs))
            | apply (u8arr_frame_h segs m a bs X b A2 xs SC) in H; [ | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u32arr segs m ?A2 ?ws |- _ =>
      first [ zt_store1 u32arr u32arr_frame_s zh_sz4 segs m a bs SC ltac:(zh_tgt) H A2 ws
            | tr_lit H (u32arr_frame_lit segs m a bs X b A2 ws SC) b A2 constr:((4 * Z.of_nat (@length word ws))%Z)
            | tr_sb H (u32arr_frame_sb segs m a bs X b) (u32arr_frame_sb0 segs m a bs X b) chk_sb b X A2 constr:((4 * Z.of_nat (@length word ws))%Z)
            | apply (u32arr_frame_h segs m a bs X b A2 ws SC) in H; [ | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u64arr segs m ?A2 ?ws |- _ =>
      first [ zt_store1 u64arr u64arr_frame_s zh_sz8 segs m a bs SC ltac:(zh_tgt) H A2 ws
            | tr_lit H (u64arr_frame_lit segs m a bs X b A2 ws SC) b A2 constr:((8 * Z.of_nat (@length word ws))%Z)
            | tr_sb H (u64arr_frame_sb segs m a bs X b) (u64arr_frame_sb0 segs m a bs X b) chk_sb b X A2 constr:((8 * Z.of_nat (@length word ws))%Z)
            | apply (u64arr_frame_h segs m a bs X b A2 ws SC) in H; [ | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ zt_store1 u8ro u8ro_frame_s zh_szB segs m a bs SC ltac:(zh_tgt) H A2 xs
            | tr_lit H (u8ro_frame_lit segs m a bs X b A2 xs SC) b A2 constr:(Z.of_nat (@length byte xs))
            | tr_sb H (u8ro_frame_sb segs m a bs X b) (u8ro_frame_sb0 segs m a bs X b) chk_sb b X A2 constr:(Z.of_nat (@length byte xs))
            | apply (u8ro_frame_h segs m a bs X b A2 xs SC) in H; [ | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  end.

Ltac transport_chunks_orig segs m a bs :=
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_write_other segs m a bs A2 bs2) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_write segs m A2 n2 (wa a) bs) in H
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_frame segs m A2 cs2 a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_frame segs m A2 cs2 a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_frame segs m A2 xs a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_frame segs m A2 xs a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_frame segs m A2 xs a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_frame segs m A2 xs a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  end.
Ltac footprint_after_store_orig segs m a bs :=
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_write Wq mq m a bs) in MU; [ | lia | simpl_sizes; slia | cbn [inside]; simpl_sizes; slia ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_write segs m loq hiq a bs) in STq; [ | lia | simpl_sizes; slia ]
            | fail 100 "cannot transport stk hypothesis" STq ]
  end.

Ltac wd_off X e :=
  match e with
  | X => constr:(@Some Z 0%Z)
  | Z.add X ?c => let c' := zlit_of c in constr:(@Some Z c')
  | Z.sub X ?c => let c' := zlit_of c in let v := eval vm_compute in (- c')%Z in constr:(@Some Z v)
  | _ => constr:(@None Z)
  end.
Ltac wd_lit e := match e with _ => let v := zlit_of e in constr:(@Some Z v) | _ => constr:(@None Z) end.
Ltac wdesc_of X W :=
  lazymatch W with
  | nil => constr:(@nil wdesc)
  | cons (?lo, ?hi) ?W' =>
      let l := wd_off X lo in let h := wd_off X hi in
      let vlo := wd_lit lo in let vhi := wd_lit hi in
      let D' := wdesc_of X W' in constr:(@cons wdesc (WD l h vlo vhi) D')
  end.

Ltac footprint_after_store_sc segs m a bs SC X b :=
  let tgt := zh_tgt in
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ lazymatch tgt with (?A, ?sT, ?kz) =>
                let n := len_term bs in
                zt_ins Wq A sT
                  ltac:(fun I => apply (munch_write_h Wq mq m a bs X b SC) in MU;
                                 [ | exact (zins_store Wq A sT kz n I (@eq_refl bool true)) ])
                  ltac:(fail)
              end
            | let D := wdesc_of X Wq in
              let n := size_lit constr:(Z.of_nat (@length byte bs)) in
              lazymatch eval vm_compute in (chk_inside D b n) with true => idtac end;
              let WDH := fresh "dWD" in
              assert (WDH : wds_ok X Wq D) by
                (cbv beta iota delta [wds_ok wd_ok opt_holds wd_l wd_h wd_lo wd_hi];
                 repeat match goal with |- _ /\ _ => split end;
                 first [ exact I | reflexivity | symmetry; apply Z.add_0_r ]);
              apply (munch_write_wd Wq mq m a bs X b D SC WDH) in MU; [ | exact (@eq_refl bool true) ];
              clear WDH
            | apply (munch_write_h Wq mq m a bs X b SC) in MU; [ | cbn [inside]; simpl_sizes; slia ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ => apply (stk_write_h segs m loq hiq a bs X b SC) in STq
  end.

Ltac transport_chunks segs m a bs ::=
  zh_gc;
  lazymatch goal with
  | SC : store_ctx a _ ?X ?b |- _ => transport_chunks_sc segs m a bs SC X b
  | _ => store_ctx_pose true a bs ltac:(fun SC X b => transport_chunks_sc segs m a bs SC X b)
                                ltac:(transport_chunks_orig segs m a bs)
  end.
Ltac footprint_after_store segs m a bs :=
  lazymatch goal with
  | SC : store_ctx a _ ?X ?b |- _ => footprint_after_store_sc segs m a bs SC X b
  | _ => store_ctx_pose true a bs ltac:(fun SC X b => footprint_after_store_sc segs m a bs SC X b)
                                ltac:(footprint_after_store_orig segs m a bs)
  end.

Ltac mem_after_store ::=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F ?pc ?fc ?rv (write_to_mem ?m (wa (?A + Z.of_nat ?kn)) ?bs) ?ro) =>
    let c' := cell_of_bytes bs in
    let n := eval cbv in (csize c') in
    lazymatch goal with
    | H : rw_cells segs m A ?cs0 |- _ =>
        zh_gc;
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with rw_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          let HB := fresh "HB" in
          let kz := eval cbv in (Z.of_nat kn) in
          first
          [
            zh_worthy cs;
            zh_get zh_szC A cs H ltac:(fun L S s =>
            zh_bound rw_cells_bound segs m rw_cells A cs L H ltac:(fun B sn =>
              pose proof (B : (0 <= A /\ A + Z.of_nat sn <= 2 ^ 64)%Z) as HB;
              change (rw_cells segs m A L) in H;
              try lazymatch goal with
              | HI : mem_inv segs m |- _ =>
                  apply (mem_inv_store_cbytes segs m (wa (A + Z.of_nat kn)) c') in HI;
                  [ | exact I
                    | apply (rw_cells_store_ok segs m A L kn c0 _ H); [ exact (@eq_refl (option cell) (Some c0)) | reflexivity ] ]
              end;
              change bs with (cbytes c');
              let H' := fresh "CH" in
              pose proof (rw_cells_write segs m A L kn c0 c' H (@eq_refl (option cell) (Some c0)) (@eq_refl nat n) I) as H';
              clear H;
              let cs' := eval cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.sub] in (cell_upd cs kn c') in
              zh_succ A L constr:(cell_upd L kn c') s H' ltac:(fun L' S' =>
                change (rw_cells segs (write_to_mem m (wa (A + Z.of_nat kn)) (cbytes c')) A cs') in H';
                let T := fresh "zhT" in
                pose proof (I : ztgt A s kz) as T;
                store_ctx_pose true (A + Z.of_nat kn)%Z (cbytes c')
                  ltac:(fun _ _ _ => transport_chunks segs m (A + Z.of_nat kn)%Z (cbytes c');
                                     footprint_after_store segs m (A + Z.of_nat kn)%Z (cbytes c'))
                  ltac:(transport_chunks segs m (A + Z.of_nat kn)%Z (cbytes c');
                        footprint_after_store segs m (A + Z.of_nat kn)%Z (cbytes c'));
                clear T;
                let m' := fresh "m" in
                gen_mem (write_to_mem m (wa (A + Z.of_nat kn)) (cbytes c')) m';
                clear HB; try clear m; try rename H' into H)))
          |
            pose proof (rw_cells_bound segs m A cs H) as HB; cbn [cells_size csize Nat.add] in HB;
            try lazymatch goal with
            | HI : mem_inv segs m |- _ =>
                apply (mem_inv_store_cbytes segs m (wa (A + Z.of_nat kn)) c') in HI;
                [ | exact I | apply (rw_cells_store_ok segs m A cs kn c0 _ H); [cells_cbv; reflexivity | reflexivity] ]
            end;
            change bs with (cbytes c');
            let H' := fresh "CH" in
            pose proof (rw_cells_write segs m A cs kn c0 c' H ltac:(cells_cbv; reflexivity) ltac:(reflexivity) I) as H';
            clear H;
            cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.sub] in H';
            store_ctx_pose true (A + Z.of_nat kn)%Z (cbytes c')
              ltac:(fun _ _ _ => transport_chunks segs m (A + Z.of_nat kn)%Z (cbytes c');
                                 footprint_after_store segs m (A + Z.of_nat kn)%Z (cbytes c'))
              ltac:(transport_chunks segs m (A + Z.of_nat kn)%Z (cbytes c');
                    footprint_after_store segs m (A + Z.of_nat kn)%Z (cbytes c'));
            let m' := fresh "m" in
            gen_mem (write_to_mem m (wa (A + Z.of_nat kn)) (cbytes c')) m';
            clear HB; try clear m; try rename H' into H ]
        end
    end
  end.

Ltac ib_of_call X lo hi PQ :=
  let l := wd_off X lo in let h := wd_off X hi in
  let L := wd_lit lo in let U := wd_lit hi in
  constr:(IB l h L U PQ).

Ltac ivl_is_lit lo hi := is_zlit_term lo; is_zlit_term hi.

Ltac ibs_of_call X W hv prover k :=
  lazymatch W with
  | nil => k constr:(@nil ibnd) ltac:(idtac)
  | cons (?lo, ?hi) ?W' =>
      let Hn := fresh "dCPQ" in
      (lazymatch hv with
       | Some (?smin, ?emax) =>
           first [ ivl_is_lit lo hi | assert (Hn : dfact (hi <= smin \/ emax <= lo)%Z) by (unfold dfact; prover) | idtac ]
       | None => idtac
       end);
      let PQ := lazymatch hv with
                | Some (?smin, ?emax) =>
                    lazymatch goal with
                    | _ : dfact (hi <= smin \/ emax <= lo)%Z |- _ => constr:(@Some (Z * Z) (smin, emax))
                    | _ => constr:(@None (Z * Z))
                    end
                | None => constr:(@None (Z * Z))
                end in
      let b := ib_of_call X lo hi PQ in
      ibs_of_call X W' hv prover ltac:(fun B' kc => k constr:(@cons ibnd b B') ltac:(kc; try clear Hn))
  end.

Ltac base_of_ivls W :=
  lazymatch W with
  | nil => constr:(0%Z)
  | cons (?lo, ?hi) ?W' =>
      match constr:(tt) with
      | _ => let t := match constr:(tt) with _ => is_zlit_term lo end in
             match constr:(tt) with
             | _ => let t' := match constr:(tt) with _ => is_zlit_term hi end in base_of_ivls W'
             | _ => sb_split hi ltac:(fun X d pf => X)
             end
      | _ => sb_split lo ltac:(fun X d pf => X)
      end
  end.

Ltac call_ctx_pose segs m m' MU WM prover k kfail :=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  match constr:(tt) with
  | _ =>
    let X := base_of_ivls W in
    diet_hull ltac:(fun hv =>
      ibs_of_call X W hv prover ltac:(fun B kclear =>
        let CC := fresh "dCC" in
        tryif (assert (CC : call_ctx segs m m' X B);
               [ apply (call_ctx_intro segs W m m' X B MU WM);
                 cbv beta iota delta [ibs_ok ib_ok opt_holds ib_l ib_h ib_L ib_U ib_PQ];
                 repeat match goal with |- _ /\ _ => split end;
                 first [ exact I
                       | lazymatch goal with |- ?G => lazymatch goal with Hf : dfact G |- _ => exact Hf end end
                       | reflexivity | apply Z.le_refl | symmetry; apply Z.add_0_r ]
               | ])
        then (k CC X B; clear CC; kclear)
        else (kclear; kfail)))
  | _ => kfail
  end.

Ltac transport_after_call_orig segs m m' MU WM :=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ unfold sub_fp; cbn [outside]; intros; slia | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.

Ltac transport_after_call_cc segs m m' MU WM CC X B :=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ zt_call1 bytes_at bytes_at_transport_s zh_szB segs W m m' MU WM H A2 bs2
            | tr_lits H (bytes_at_transport_lit segs m m' X B A2 bs2 CC) B A2 constr:(Z.of_nat (@length byte bs2))
            | tr_sb H (bytes_at_transport_sb segs m m' X B) (bytes_at_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (@length byte bs2))
            | apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ zt_call1 rw_cells rw_cells_transport_s zh_szC segs W m m' MU WM H A2 cs2
            | tr_lits H (rw_cells_transport_lit segs m m' X B A2 cs2 CC) B A2 constr:(Z.of_nat (cells_size cs2))
            | tr_sb H (rw_cells_transport_sb segs m m' X B) (rw_cells_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (cells_size cs2))
            | apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ zt_call1 ro_cells ro_cells_transport_s zh_szC segs W m m' MU WM H A2 cs2
            | tr_lits H (ro_cells_transport_lit segs m m' X B A2 cs2 CC) B A2 constr:(Z.of_nat (cells_size cs2))
            | tr_sb H (ro_cells_transport_sb segs m m' X B) (ro_cells_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (cells_size cs2))
            | apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ zt_call1 u8arr u8arr_transport_s zh_szB segs W m m' MU WM H A2 xs
            | tr_lits H (u8arr_transport_lit segs m m' X B A2 xs CC) B A2 constr:(Z.of_nat (@length byte xs))
            | tr_sb H (u8arr_transport_sb segs m m' X B) (u8arr_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (@length byte xs))
            | apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ zt_call1 u32arr u32arr_transport_s zh_sz4 segs W m m' MU WM H A2 xs
            | tr_lits H (u32arr_transport_lit segs m m' X B A2 xs CC) B A2 constr:((4 * Z.of_nat (@length word xs))%Z)
            | tr_sb H (u32arr_transport_sb segs m m' X B) (u32arr_transport_sb0 segs m m' X B) chks_sb B X A2 constr:((4 * Z.of_nat (@length word xs))%Z)
            | apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ zt_call1 u64arr u64arr_transport_s zh_sz8 segs W m m' MU WM H A2 xs
            | tr_lits H (u64arr_transport_lit segs m m' X B A2 xs CC) B A2 constr:((8 * Z.of_nat (@length word xs))%Z)
            | tr_sb H (u64arr_transport_sb segs m m' X B) (u64arr_transport_sb0 segs m m' X B) chks_sb B X A2 constr:((8 * Z.of_nat (@length word xs))%Z)
            | apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ zt_call1 u8ro u8ro_transport_s zh_szB segs W m m' MU WM H A2 xs
            | tr_lits H (u8ro_transport_lit segs m m' X B A2 xs CC) B A2 constr:(Z.of_nat (@length byte xs))
            | tr_sb H (u8ro_transport_sb segs m m' X B) (u8ro_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (@length byte xs))
            | apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ unfold sub_fp; cbn [outside]; intros; slia | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.

Ltac transport_after_call segs m m' MU WM :=
  zh_gc;
  call_ctx_pose segs m m' MU WM ltac:(lia)
    ltac:(fun CC X B => transport_after_call_cc segs m m' MU WM CC X B)
    ltac:(transport_after_call_orig segs m m' MU WM).

Ltac mem_after_store_opt ::=
  lazymatch goal with
  | |- evt ?segs _ (MS _ _ _ _ _ (write_to_mem ?m (wa (?A + Z.of_nat _)) _) _) =>
      match goal with
      | H : rw_cells segs m A _ |- _ => mem_after_store
      | _ => idtac
      end
  | _ => idtac
  end.

Ltac fstep := step.

Ltac fsteps n :=
  lazymatch n with
  | O => idtac
  | S ?n' =>
      lazymatch goal with
      | |- evt _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => step; fsteps n'
      | _ => idtac
      end
  end.

Ltac destruct_exs PO :=
  let T := type of PO in let T' := eval hnf in T in
  lazymatch T' with
  | ex _ => let x := fresh "x" in destruct PO as [x PO]; destruct_exs PO
  | _ => idtac
  end.

Ltac destruct_ands PO :=
  lazymatch type of PO with
  | _ /\ _ => let H := fresh "PC" in destruct PO as [H PO]; destruct_ands PO
  | _ => idtac
  end.

Ltac post_call segs m :=
  let ms' := fresh "ms'" in let PO := fresh "POST" in
  intros ms' PO;
  destruct_exs PO;
  let E := fresh "E" in let MUc := fresh "MUc" in let WMc := fresh "WMc" in let MIc := fresh "MI" in
  destruct PO as [E [MUc [WMc PO]]];
  first [ destruct PO as [MIc PO] | rename PO into MIc ];
  subst ms';
  lazymatch type of MUc with
  | munch _ m ?m' =>
      transport_after_call segs m m' MUc WMc;
      clear MUc WMc;
      try match goal with H : mem_inv segs m |- _ => clear H end;
      try clear m
  end;
  try destruct_ands PO;

  try (lazymatch goal with
  | |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      lazymatch eval vm_compute in (andb (Z.leb 0 n) (Z.ltb n 18446744073709551616)) with
      | true => replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (apply bv_eq; vm_compute; reflexivity)
      | false => replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ])
      end
  end).

Tactic Notation "call" uconstr(SPEC) :=
  lazymatch goal with
  | |- evt ?segs _ (MS _ _ _ _ _ ?m _) => zh_drop_defs; eapply evt_cut; [ eapply SPEC | post_call segs m ]
  end.

Ltac carve_frame n ST :=
  lazymatch type of ST with
  | stk ?segs ?m ?lo ?hi =>
      let junk := fresh "junk" in let FR := fresh "FR" in let ST' := fresh "ST" in
      destruct (stk_carve segs m lo hi n ST ltac:(lia)) as [ST' [junk FR]];
      clear ST; rename ST' into ST;
      let z := eval vm_compute in (Z.of_nat n) in
      change (Z.of_nat n) with z in ST, FR;

      repeat match type of FR with
      | context [Z.sub (Z.add ?b ?c) ?d] => is_Zlit c; is_Zlit d; let v := eval vm_compute in (c - d)%Z in
           replace (Z.sub (Z.add b c) d) with (Z.add b v) in * by lia
      | context [Z.sub ?b ?d] => is_Zlit d; let v := eval vm_compute in (- d)%Z in
           replace (Z.sub b d) with (Z.add b v) in * by lia
      end
  end.

Fixpoint mk_CB_cells (sizes : list nat) (bs : list byte) : list cell :=
  match sizes with
  | [] => []
  | s :: sizes' => CB s (firstn s bs) :: mk_CB_cells sizes' (skipn s bs)
  end.

Fixpoint sum_nat (l : list nat) : nat := match l with [] => 0 | x :: l' => x + sum_nat l' end.

Lemma mk_CB_cells_wf : forall sizes bs, length bs = sum_nat sizes -> cells_wf (mk_CB_cells sizes bs).
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) [] "h04__p1h14__x1h24__x2h34__x3h44__x4h52bsh61nh75sizesh81Hh92H0h:2H2h;7__arithh<4__ffh=8__varmaph>5__with?4cstrh@5cstr0hA5cstr1hB2z2hC2IHhD1mhE1shF1xhG1yp&0p;1p;2p;3p;4p;6p;5p;Bp;<p;7p;8g00LFj1OTg00ONj1QTg017Nj1iTg017lj1`Tg018Oj27Tg02]Hj1:Tg02^cj2DTg02`Bj1ITg00KFj1STg00Kfj3KTg02a`j3^Tg02b?j3\Tg02b]k204Tg018oR0j10Tg02c4R1j2JTg00V1j1Wj3?Tg02cQj2wTg02d4j3qTg00R?j2ETg02dQj2gTg00;mR2j2MTg02dhj4cTg02eOj1PTg007]j25Tg02f4j2aTg020Rj2BTg00U5j26Tg00Cej2ATg00f4j1_Tg00fRj2]Tg00IRj1@Tg00J1j2>Tg00g3j3RTg00Lfj2[Tg00MDk103Tg00W4j4ZTg00Mbk102Tg00N@k101Tg00Xaj6~Tg00Nkj2HTg00PVj1yTg00Q;j1xTg00icj2vTg00P3j3VTg00Q]j2pTg00RYj2oTg00SEj3mTg00Sdj4lTg02fVj4TTg02gAj3kTg02gcj6UTg02hAj2nTg02V\j2<Tg02hXj2GTg02i5j2rTg02iWj3sTg02j:j3tTg010@j4fTg010[j5uTg02j[lBLTg02kAl<dTg00VKj3zTg00JZj2{Tg00WRj4YTg00X=j7|Tg02?ij7}Tg00YEj7bTg00Yik800Tg02kfR3f1R4f0R53?p=3g00[MR6??45p=1P3P3P3P6P6P6g02lEP0P0P0P1g02lef5R1f4R7f3R8f2R9P4P5MBLp=jP3P6P5P0P4P9P8P7P1f6R:f7f8R;M<dp=NP3P3P3P6P6P6g02mHP0P0P0P2g02mhP1P7P8P9P4P5MBLp=eAz645p=2g00b2,{5p=8g00`gR2?K45p=9P6P4g00g\P5CYp==P4g00[kR<g00\JR=P=g00\jR>P5g00^1F|p=4P9P<P=P=P>P4P5F}p=FP6P4g00]JP5CYp=CP9P<P=P=P>P4P5Fbp=XP8P<P=P=P>P9P4P5L00p=;P3P3P3P6P6P6g02nKP0P0P0P:g02nkP1P7P8P9P4P5MBLp=h%O3R0P3g00b^R?#QR@#QRA#Q#i#`RB#ORC17B5RD%:4'31D94#I[]5REX70%S3RF#:,3Dg00d>1DF4#IeW8X5CAK389#:,3DA^B74,7BRD/37A\B74RF,D8#IP317B4RG-047RH1351X6313H7%07RI%0GRJ'JRK/1I%W3RL%W6RM%04%05'113451w453qXG3XF3RNPHPKP7PI1E6IRKPGPJ1E6JRHEjP7PIPKM9N%:8RO,g7RP,3G%0ORQ,MIRR,1JRSPLPMPNPGPJPHPPPRP7PIPKPOPQ1E6QRREeM9NP5CcRPPS17B9RT#PRUg00cCRV%0T'5RT%P:RW%0:,5VRX%::RY#PRZ%0Y,5VRY%0;R[17B1#0R\'a1B[\1J[\R]/1['615\[11]\'6'Af9#0R]17B:#0R^'JP6p-0R_%_?,]6R`g00aSRa#@Rb#@Rc#@Rd,>6Re5R6Rf1>6cRc1>6bRb9R6`1>6aRa'2R`'2'2#8%@d,>6Rd12ea'2#812fa#8%S2Rg'9'9'9%O2R2P6P61[67P9&036CZP41[68CZRh&026Ri&016RjPjP<P=P=P>P:E~R<1H6?Rk1H6@R@'=,4jRl5Fj%y?,H6R?/C@,4j1=k?,4j5Fj5Xj%x=R=Pj1v6VRm1H6ARA'C,4jP=PjAV6@A,=?,4jP=PlC;C;C;1pj>R>P5P9g00ZMRng00ZmRo'E1o59=?nodAm6V4ClRob<b=b>X16X26X36X46W01154,6715941159'6'A15V71M81,171187Rn[[[^16^26^36^46^0_P5f;#0Rp17B;#0R;'Bf:#:#0RqP;PpP4P9P8P:O8b;bBb:bAb@b?b9CTPDAkB74EUP9PFP31nG7RD%:7,35X6313DO1<JI,GVRr/1QPLPMPNPDPr1<45,GVXD6X66PGPJPHP7PIPKFhPOPQPRM9NPPPSPUPTPWPXPZPY1<\[R\,rV1BV\1GV\R[/1\'615\VA?6[V'6'A1<^],GVP612f`R`,2d#812ca,2e#812ba,2e#8%8`/9g'9'9'9P2PhPiPjAs6?ARi,=k,4j9Fj<1Cim,4j1=km,4j5Fj5XjP=Pj1Cm@,4jP=PjAV6A@,=?,4jP=PlC;C;C;P>Pob<b=b>X16X26X36X46X0_1<98Ro,15,6715oVA?65V'6'A15V91M18,17Pn[[[^16^26^36^46^0_P51<;p,BVPpP;PqP4P9P8P:O8b;bBb:bAb@b?b9CT17BFAtB74EUO2CfAK378/D4#IeW8X5CXCEX70XE3P5DuW7o"). Qed.

Lemma mk_CB_cells_bytes : forall sizes bs, length bs = sum_nat sizes -> cells_bytes (mk_CB_cells sizes bs) = bs.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) [] "p'0h01Hh14__p1h24__x1h32bsh45sizesh52H0h67__arithh74__ffh88__varmaph95__with:4__x2h;4__x3h<4__x4h=4cstrh>1nh?1xh@2H2hA2IHhB1bi001bhC5cstr0hD5cstr1hE1li011lhF1mhG1shH1yhI2z2p&0p;1p;2p;3p;<p;4p;7p;6p;5p;8p;Bg00LFR0j1NTg00ONj1MTg017Nj1jTg017lj1_Tg018Oj22Tg02]Hj19Tg02^cj2ATg02oRj1BTg00V1j31j1VTg00KFj1JTg00R?j2;Tg00Kfj34Tg00IRR1j1@Tg018oR2j10Tg016Sj1wTg00;mR3j2<Tg02cQj2kTg02d4j3iTg02kAl<\Tg02dhj4[Tg02eOj1LTg007]j27Tg00Lfj2KTg00Mbj1aTg00N@j1`Tg00icj2QTg00Nkj2HTg00Q;j1^Tg00P3j3PTg00Q]k203Tg00RYk202Tg00SEk301Tg00Sdk400Tg02b?j3~Tg02a`j3}Tg0313j3{Tg031Pj3zTg02hAj2yTg02V\j2:Tg02hXj2GTg02dQj2uTg02i5j2oTg020Rj2XTg00U5j2FTg00Cej2WTg00J1j2=Tg00f4j1mTg00fRj2lTg00g3j3UTg00JZj2CTg00MDj1nTg00W4j4TTg00PVj1hTg02iWj3pTg00YEj7qTg02fVj4rTg02j:j3sTg02gcj6ZTg010[j5fTg0321l<xTg00WRj4RTg00X=j7eTg00Xaj6dTg00Yij8cTg02j[lB]Tg00VKj3|Tg02?ij7bTg02kfR4f1R5f0R631p=5g00aSR79146p=Eg00[MR8g00cCR9716p=DA1856p=8P4P4P8P8P1P2P2f3R1g032Vf2R:P5P6M<xp=gP8P5g00]JP6CRp=IP5g00[kR;g00\JR<P<g00\jR=P6g00^1Fep=3P8P5g00g\P6CRp=?P5P;P<P<P=P6Edp=OP1P;P<P<P=P:P5P6Gcp=>P4P4P4P8P8P8g02nKP2P2P2f6R>g02nkf5R?f4R@P1P:P5P6MB]p=vP4P8P6P2P5P:P1P@P?P>f7f8RAM<\p=YP4P4P4P8P8P8g02mHP2P2P2P3g02mhP?P@P1P:P5P6MB]p=tA|856p=6P:P;P<P<P=P5P6Fbp=S%N4R3P4g00b^RB#MRC#MRD#M#j#_RE#NRF12E6RG%95'51A:5#B=1F5[]3RHX43%J4RI#9,5GP0PE%EG%JER0=1F5]0P512E0#E1;F0W0A4E56,2E#E12E5RJ#@RK#E%0JRL%wBRM'<#DRNP4P8%V4ROP2%V8R2%05%06'815561k563iXH4X?4RPPK1<6MX?8RKPLO1PKPJPL1;8LRKCgP7P91;89M<\P6C[PN12E:RN#LRQ%0N,79RNp-0RRg00`gRS#JRT%NSRU1K85%a8RV%`8RW1Q89RX1H8BRY'I,3W%^<RZPW1Q8M9P8Y/?X,3WPZ1OW1C>C>203W=R[P6P:g00ZMR\g00ZmR]';2026:=1\]dB01895H00R]b7b8b9X28W117961<5M#DP1[[^28^1RP6A4E?@91F012E@#0P5P:O4b6b=b5W0X3FXBEP5P6O2n10110100020021100101P6O11AI5#B=1F5eW0X3FA441:#9,5GPFA~E@5RGA}E?:={E6=1F:XEFAzE@51A1G#BP:PGP41yJ@RI%9@,56X>4%91R0,5I%0@RM,:L,G9R\%00R^'8POP2PPPIP\1:56,G9XF8X>8PJPLPKP@PM1;8MR\FvP0P^1;8^RIM9Y1u@0R_,5J1<M^R`,8LRaPOP2PPPJPLPKP_P`P@PMP\P0P^PIEtM9YP6C[PaPQPN%L>%0>,79%9>RN#L%0N,7912E?#0%0A':RN,o91X9N1G9NRQ/8N'F17N9%DQ'F'W12E>#0f9#0':,G9P8%@7RQ#@RN#@Ra#@,=8%mB,l8RI1=8aRa5U81=8QRQ9U8I1=87R7'6'6RI'6g00b2R^'C1=8N/67,6a/C^16Q7,6a/C^1CI^=4ST54S54S54SPUP8P81K8@P:%n8CTP51K81CTPVPWPWP;P<P<P=1OW>%hB,H8RB1H8DRD5p8R=,?Y,3W5SW1I=X,3W1?YX,3W5SWFqPZPW1H8CRC,IX,3WPZPWAP8DC,?B,3WPZ1?YC,3WC>C>C>P[P]b7b8b9X28X:8X;8X<8X1R1::1R],86,F@17]9%D6'F'W179:1<?1,8@181@[[[^28^:8^;8^<8^1RP612EA#0RAf;#0RR':,X9PRPAf:#9#0P5P:P1P>O8b6bIb@bDbCb=b5Cr12EGAsE@5EZO2EZA44@1/A5#B=1F5eW0X3FXAHX43XG4P6DfW4o"). Qed.

Lemma mk_CB_cells_size : forall sizes bs, cells_size (mk_CB_cells sizes bs) = sum_nat sizes.
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) [] "h02bsh15sizesh27IHsizesh31ah41np;1p;2p;3p;6p;5g00LFj17Tg00ONj15Tg017Nj1<Tg017lj18Tg02^cj21Tg01<Ij13Tg02]Hj10Tg00V1j32Tg00R?j26Tg00KFj1;Tg02dQj24Tg02b?j39Tg02gcj6:Tg00Kfj3>Tg010[j5=Tg02kfR0#7R1P0g00b^#5#5#5#<#8R2#7R3f1R4f0R5'1#3%04520]0R6X11g00aS,60%;0R7/15#3%07520eX03P0f2R7#0R8f4R9/45f3R:#0,49520X4014:8,60A92:5R2,17#3P4P2O1E:A>0:7R:/15#3%0:520eX03X26X11X30P5D=W1o"). Qed.

Lemma rw_cells_split_CB : forall segs m A pre n junk post sizes,
  rw_cells segs m A (pre ++ CB n junk :: post) -> sum_nat sizes = n ->
  rw_cells segs m A (pre ++ mk_CB_cells sizes junk ++ post).
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) [] "h01Hh11ah21bh31nh41lh52Hbh62Hwh73Hwfh84__x1h94__x2h:4__x3h;1Ah<2H0h=2H1h>2H2h?2H3h@2HshA3Hs0hB1LhC7__arithhD4__ffhE8__varmaphF5__withG4cstrhH5cstr0hI5cstr1hJ4junkhK1mhL4posthM3prehN4segshO5sizeshP1xhQ1yp;1p;4p;2p;3p;6p;<p;7p;8g00LFj1BTg00ONj1=Tg017Nj1]Tg017lj1XTg0089j1wTg01:lj4ATg033:j4PTg01<Ij13Tg018oR0j11Tg034Xj46Tg02]Hj1:Tg02^cj2;Tg02`Bj10Tg02oRj14Tg01Gcj49Tg00U5R1j2ETg0361j2jTg037Sj2DTg038oj1^Tg018Oj2HTg00V1j1Zj3QTg02cQj2cTg02d4j3bTg00R?j2>Tg02dhj4YTg02eOj1LTg007]j2NTg00f4j1aTg00fRj2`Tg00IRj1WTg00J1j2JTg00g3j3VTg00VKj3CTg00JZj2UTg00KFj1vTg00Kfj3ITg00Lfj2_Tg00W4j4uTg00Mbj1tTg00N@j1sTg00Nkj2STg00PVj1qTg00Q;j1pTg00Q]j2oTg00RYj2nTg00SEj3mTg00Sdj4lTg02fVj4kTg03:Lj3iTg010@j4FTg0313j35Tg03;nj2KTg004Mj6[Tg03=Sj3hTg02gcj68Tg02dQj2@Tg03?8j2OTg03@\j2gTg02kAl<fTg00WRj4eTg00X=j7dTg00Yij8rTg01AfR2f3R3f2R4f1R5'Df0R65I235p=7g02kfR7?Q56p=<A5256p=21D45=I26p=Gg00[MR8?Q56p=?P7P8P6P0P5P4P3f4R0f5R9f6R:f7R;f8R<M<fp=MP8P5g00g\P6Cep=TP5g00[kR=g00\JR>P>g00\jR?P6g00^1Fdp=RP3P=P>P>P?P4P5P6Grp=\g03B@#Bg00b^R=#=R@#=#=RA#=#=#=#]#X%]A#XRA#w[%B2R2%BARB%B7P;P:P9P0P3P4P5C7CAP1P<P;P:P9P0P3P4C7RCCPP<P;P:%3C#1C6%:4/<9f:RCf9RDP<1;39/20,2;CA[P6PCPDP<P;P:P9P0C7CPP1P<P;P:P9C7RE#0f;RFPCPD%4EC9f<REPFPCPDP<P;P:C7#3#1C6%::/<Df>R:f=RGPE1;;D/2<,2FCA[[P6PCPDP<P;C7#0P:PGPEPFPCPDP<C7#4C9f?R<P:PGPEPFPCPDC7#3#1C6%:D/<EP11256#0%04RD%05RF'ERH[RI%06,EF1245#0RF[RJ%03/ED\F1j56RFP5n2001000000120000000X22X12PI^22^12P6P<AG:GERDP0O3%0<%0D'EP1f@RD#0AG<:G#0fDRKfCRLfBRMfARN1;G</2:'2CAP6%0MAGMND#0P11DLM#^%0NfHRDfGR:fFR<fERO1;NL/2M'2CAP61DOK#^%0K1HA<RM%:KRK'<RN%1MRL%1KRP'?%Z7RQ%Z8RR%15%16RS'?1<561c563bXQ7XP7RTPMPL1>8LPKPP1>8PRLM9M1<K:%1:RM,?PRUPQPRPTPKPPPLP:PM1>8MM9MPCCYPU1HA:RU/<D%1URC%1DRM'?RLPQPRPTPUPC1>8CPDPM1>8MM9MP4CYPLfIRL#Lg00cCRM%1L'N1HALRC#L%1C,NM%:DRC#L%1C,NMg00`gRC%a=,`8RUg00aSRT#WRR#W,J8RQ5V81J8RRR1J8TRT5C85C8g00b2RP'UAV8UR=C8T9C8Q/UP%vC5IC3I%BCP81_84P51_83Cu%t8%s8RC1S8=RP%q=,S8R='T,RC%p>R>PC1S8@R@/T=,RCP>1TP@,RCC\C\1oC?P6P4g00ZMRCg00ZmR?'>1n64=QC?dAm8M5ClbDbEbFX88X98X:81?641?43RMPM[[^88^98^:8P6fMRM#1fJR?#:#1fLRC,HA#1P0P9O5bCbIbHbGb<bACkPNPCfKRNP?1;O:/2<RO,2LR9CPPCPNP?%39R0#1C6%09PCPNP?%49R9C9P1PIPJ1234#0\HPFP6n2001000000120000000X22X12RFPJ^22^12RJP6P?1;<DRH/2:RI%0?%0IP;PFPJP61;:LRJPD%0J%0DAi:L4P3CFO3b0CFO3b0PB%4LR3%4O55APMPCPNP6C9X4BR4PBAGD:<RJ,2LRF#4P4PG%4J95A3R31KLJE[PCPNP?P3C9PB%4HR3%4:55AfNRGPMPC%4NR4=5A6C9X4BPBPDPGPMPC%4D95A695A4C9X4BP6P3Ah<D5E8%4I1KH:E8b5P91KLOE8CFP7%3LR9%3O'@PMPCPNPSC6X37RSP7%3FPSPE%3J,@9R91OLJE[PCPNP?%19C6P7%3HR9%3:'@PGPMPC%3NRN/@6#1C6X37P7%:<R?PGPMPC%3D,@6,@N#1C6X37RNP7PLPNP6P?PEE8P91g<DE8%3I1OH:E8b6P01OLOE8CFbBW?W>P5P6O2n2001000000121000000W0W=P5P6O2n2001000000121000000b7b0W@W6W5W7P5P6O2n2001000000121000000W0P5P6O2n2001000000121000000W0WOXL2WJX37WMX;8WKWNo"). Qed.

Lemma rw_cells_merge : forall segs m A pre mid post,
  rw_cells segs m A (pre ++ mid ++ post) ->
  rw_cells segs m A (pre ++ CB (cells_size mid) (cells_bytes mid) :: post).
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) [] "h01Hh11ah21bh32Hbh42Hwh53H23h63Hwfh71lh81nh91Ah:2H1h;2H2h<2H3h=1mh>3midh?4posth@3prehA4segsp;1p;4p;2p;3p;6g00LFj1BTg00ONj1:Tg017Nj1DTg017lj1CTg0089j1MTg01:lj4;Tg033:j4?Tg01<Ij12Tg02oRj13Tg037Sj26Tg02`Bj11Tg01Gcj45Tg00U5R0j2<Tg0361j2LTg018Oj2KTg00V1j3JTg03C?j2HTg010@j4=Tg0313j37Tg03;nj2@Tg004Mj6>Tg02gcj6ETg02dQj29Tg03?8j2ATg018oj1GTg034Xj4FTg00Kfj3ITg01AfR1f1R2f0R337p=0f3R4f2R5P2%G3CFp=4AI123p=8g03B@#Bg00b^#:#:#:R6#:#:#:#D#C%D6#CR6#M[g00[M%B1R1f5R7f4R8P41023R9,05C;P0f6R:P7P81052R;,04R<C?P:P7P8%2<C4f7R<P:P7%24%34'6/85,08C;P3f8R=P<P:1084,07C?P01078,0:R8#1f9R>P=P<%38C5f:R8P>P=10:7,0<#2C4f;R7P8P>%2<%3<'6/8:,0=C;[P310<:,0=#1f<R:P7P810=<,0>#3C5f=R<P:P710>=,08#2C4P0%19%15R9%12R>'<R?[R@%13,<>%1;R;[R>%14/<9\;1L23R;P2n2001000000120000000X21X11R9P@^21^11RAP3P:1078R8P4O3%1:%18'<P0%1<10:7#1fAR7f@R8f?RBf>RC%2<%3<'6/8:'0C;P3%1B10BC#1P9PAP3P7P8P2O3%17R7%18'<P0fBR8#1P7fGR7fFRAfER9fDRCfCRB#2%3B'6/88'0C;P3%1CRCfJR8fIRBfHRD%2ARE%3ARF'6/89RG,07RHC?P8PBPD%2HRIC4%1HP8PBPD%3HRHC5P0P@P>1045#1\?P;P3n2001000000120000000X21X11P>^21^11P3PD%27R>%37R;'6/8AR?%1D%1?R?P=g02kfR=1K6;;J>%1A1H75P2C=P?eC=O3b0%B6R?%3G976;fKR5P8PBP3C5X7?R4P?10A9R9,07R@#3P4P<%39976;R<1@79E>P8PBPDP<C5P?107AR<#3fLR4P5P8%3BR0=763C5X7?P3A76;FR;1@7AE>P5P8PB%3DRF=76;C5P3P4P5P8%2DR;/6F/87RF#39760C5eb3b3PH1@7GEEC=P=%2G,9>P5P8PBP3C4X8=RHP=%2@PHP:%29,9>R:1A79E>P8PBPDP:C4P=%2<P4P5P8%2BR</93C4X8=P319>ER>1A7AE>P5P8PB19;>C4P3P4P5P8%2F,9<C4eb4b4PI1A7GEEC=X<CW;P2P3O2n2001000000121000000b5b0W5W:P2P3O2n2001000000121000000b6b0W4W3W6P2P3O2n2001000000121000000W0P2P3O2n2001000000121000000W0X?1X>1W@W9W=WAo"). Qed.

Lemma rw_cells_forget : forall segs m A cs,
  rw_cells segs m A cs -> exists junk, rw_cells segs m A [CB (cells_size cs) junk].
Proof.
ltac2:(KReplay.run1 (kr_t_Tac ()) [] "h01Mh11Ah21Hh32csh44junkh51lh61mh74segsp;1p;4p;2p;3p;6g00LFj17Tg00ONj12Tg017Nj19Tg017lj18Tg0089j1@Tg01:lj40Tg01<Ij16Tg037Sj24Tg00KFj1;Tg00Kfj33Tg02oRj15Tg03Dgj6:Tg03FIj2?Tg004Mj6>Tg01\Tj4=Tg0313j3<Tg01AfR0f1R1f0R23<p=1g03B@#7g00b^#2#2#2R3#2#2#2#9#8%93#8R3#@[g00[M%70R4f3R5f2R6P1P2C0%73R3f5R7f4R8P5%66R9/42%;0R:530C0X43%51P8P5P6P:P1P:E:P8P5P6111:,1:C0P7P8P5%56,49=30:,1:C0[P4116:f6R9P7P811:2C0f7P9P7%68%58'4=30:,1:C0[X54P2P61?06E>P7P8P511:6C0P9P7P8%65%55'4=30:,1:C0[P2P6O1b0b0C=W2W3W1W6W7o"). Qed.

Ltac finish :=
  apply evt_done;
  lazymatch goal with |- ?P ?ms => try unfold P end;
  hnf;
  repeat (lazymatch goal with |- ex _ => eexists end);
  lazymatch goal with
  | |- _ = _ /\ _ => split; [ reflexivity | ]
  | |- _ = _ => reflexivity
  end;
  repeat match goal with |- _ /\ _ => split end; try assumption.

Ltac release_frame FR ST hi :=
  eapply stk_release in FR; [ | exact ST | lia ];
  clear ST; rename FR into ST;
  cbn [cells_size csize Nat.add] in ST;
  lazymatch type of ST with
  | stk ?segs ?m ?lo ?hi' => replace hi' with hi in ST by lia
  end.

Ltac store_done :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F ?pc ?fc ?rv (write_to_mem ?m ?a ?bs) ?ro) =>
    let E := addr_expr a in
    (lazymatch a with
     | wa _ => idtac
     | Z_to_bv 64 _ => change (write_to_mem m a bs) with (write_to_mem m (wa E) bs)
     | _ => replace (write_to_mem m a bs) with (write_to_mem m (wa E) bs) by (f_equal; addr_eq_tac)
     end);

    try (lazymatch goal with
    | HI : mem_inv segs m, HS : store_ok segs m ?a' ?n = true |- _ =>
        apply (mem_inv_store segs m (wa E) bs) in HI;
        [ | first [ exact HS
                  | replace (wa E) with a' by (first [reflexivity | addr_eq_tac | symmetry; addr_eq_tac]);
                    first [ exact HS | simpl_sizes; exact HS ] ] ]
    end);

    let HBa := fresh "HBarr" in
    try (let X := lazymatch E with Z.add (Z.add ?X _) _ => X | Z.add ?X _ => X | _ => E end in
         first [ lazymatch goal with
                 | H : u32arr segs m X ?xs |- _ => pose proof (u32arr_bound segs m X xs H) as HBa
                 | H : u8arr segs m X ?xs |- _ => pose proof (u8arr_bound segs m X xs H) as HBa
                 | H : u64arr segs m X ?xs |- _ => pose proof (u64arr_bound segs m X xs H) as HBa
                 end
               | lazymatch E with Z.add (Z.add ?X2 _) _ =>
                   lazymatch goal with
                   | H : u32arr segs m X2 ?xs |- _ => pose proof (u32arr_bound segs m X2 xs H) as HBa
                   | H : u8arr segs m X2 ?xs |- _ => pose proof (u8arr_bound segs m X2 xs H) as HBa
                   | H : u64arr segs m X2 ?xs |- _ => pose proof (u64arr_bound segs m X2 xs H) as HBa
                   end
                 end ]);
    store_ctx_pose true E bs
      ltac:(fun _ _ _ => transport_chunks segs m E bs; footprint_after_store segs m E bs)
      ltac:(transport_chunks segs m E bs; footprint_after_store segs m E bs);
    try clear HBa;
    let m' := fresh "m" in
    gen_mem (write_to_mem m (wa E) bs) m';
    repeat match goal with
    | H : store_ok segs m _ _ = true |- _ => clear H
    | H : ov_read_bytes segs m _ _ = Some _ |- _ => clear H
    end;
    try clear m
  end.
