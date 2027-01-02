(* reloc-zl14c 71b21482ab3db5a091e5acd7559a6b23 *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_example_large_fuzzer_asan.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import PropExec StoreOk AgentLib AsanAcct AsanAcctImages AxSymExec3 AsanPlan AsanPlanSound AsanHexScan AsanHexZero AsanTablesA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AsanNodesMmLib.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AsanPlanImages () := "C:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:AxSymExec33AX2=mk_itab_soundc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>AsanPlanImages5ASEGSC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanTablesA>ASAN_A_TEXT_LOC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanTablesA=ASAN_A_TEXT_NC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>AsanAcctImages>Asan_wx_nowrapI47Corelib4Init9Datatypes4list00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>AsanPlanImages>segs_in_hull_bC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic2or00I47Corelib4Init9Datatypes6option00K47Corelib7Numbers7BinNums1Z02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<find_segmentK47Corelib4Init9Datatypes6option02I47Corelib4Init5Logic2eq00K47Corelib4Init9Datatypes4list01K47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list02C47Corelib4Init9Datatypes4andbI47Corelib4Init5Logic3and00C46Stdlib4Bool4Bool=andb_true_iffC56Stdlib6ZArith6BinInt1Z3lebC4ELinuxProcessSemantics?LinuxProcessSem<MemImageType8seg_sizeC46Stdlib5Lists4List7forallbC56Stdlib6ZArith6BinInt1Z6leb_leC46Stdlib4Bool4Bool>andb_false_iffC56Stdlib6ZArith6BinInt1Z6leb_gtC4ELinuxProcessSemantics?LinuxProcessSem<MemImageType8seg_baseC56Stdlib6ZArith6BinInt1Z4of_NC56Stdlib6ZArith4Znat3N2Z9is_nonnegK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2or01C56Stdlib6ZArith6BinInt1Z3addK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init5Logic2or02C47Corelib4Init5Logic6eq_symK47Corelib4Init9Datatypes6option01C47Corelib4Init5Logic6eq_indC47Corelib4Init9Datatypes8list_indK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes4bool02I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op205C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01C:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP6img_loC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP6img_hiC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanTablesA6ASAN_AK47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C45stdpp9bitvector;definitions;bv_unsignedC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=AsanPlanSound3APS7in_hullC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_gec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>AsanPlanImagesJfind_segment1_none_outsidec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>AsanPlanImagesAasan_segs_in_hullC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=AsanPlanSound3APS:res_len_okI47Corelib4Init9Datatypes3nat00I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C4ELinuxProcessSemantics?LinuxProcessSem3RunAsegments_reservedC45stdpp9bitvector;definitions7Z_to_bvC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndI47Corelib5Lists7ListDef6Forall00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AgentLib7u64_litK47Corelib4Init5Logic3and01K47Corelib5Lists7ListDef6Forall01K47Corelib5Lists7ListDef6Forall02C47Corelib4Init5Logic8eq_ind_rC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01K46Stdlib9micromega5Tauto8GFormula05I47Corelib4Init5Logic4True00C46Stdlib5Lists4List2InI47Corelib4Init5Logic2ex00C46Stdlib6ZArith:ZArith_dec;Z_lt_le_decI47Corelib4Init6Specif7sumbool00K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>AsanNodesMmLib:hull_coverC56Stdlib6ZArith6BinInt1Z6moduloC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=AsanPlanSound3APS7hull_okC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP3KHIC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP:shadow_offC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=AsanPlanSound3APS9shadow_okC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=AsanPlanSound3APS9sum_sizesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanHexScan5scanNC69OSSVerify4zlibDexample_large_fuzzer6images4AsanBAsan_seg_bytes_002K47Corelib7Numbers7BinNums1N01C67Corelib7Numbers6Cyclic5Int63<Uint63Axioms4of_ZC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanHexZero4zwinC56Stdlib6NArith6BinNat1N3mulC56Stdlib6NArith6BinNat1N3subC47Corelib4Init5Logic9False_indC56Stdlib6NArith6BinNat1N2leC67Corelib7Numbers6Cyclic5Int63<Uint63Axioms4to_ZC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanHexZeroAscanN_prefix_zwinC69OSSVerify4zlibDexample_large_fuzzer6images4AsanBAsan_seg_bytes_003I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init9Datatypes:comparison03I47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01C47Corelib7Strings:PrimString:max_lengthC47Corelib7Strings:PrimString6lengthC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z4to_NI47Corelib7Numbers7BinNums1N00C69OSSVerify4zlibDexample_large_fuzzer6images4Asan@Asan_segment_000C69OSSVerify4zlibDexample_large_fuzzer6images4Asan@Asan_segment_001C69OSSVerify4zlibDexample_large_fuzzer6images4Asan@Asan_segment_002C69OSSVerify4zlibDexample_large_fuzzer6images4Asan@Asan_segment_003C:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP9ph_addr_zC4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7ph_addrC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP8ph_ent_zC4ELinuxProcessSemantics?LinuxProcessSem<MemImageType6ph_entC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP8ph_num_zC4ELinuxProcessSemantics?LinuxProcessSem<MemImageType6ph_numC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr05C4ELinuxProcessSemantics?LinuxProcessSem5State<reserved_topC56Stdlib6ZArith6BinInt1Z3subC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>AsanPlanImages>asan_rw_windowC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP5rw_loC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP6rw_lenK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanInit9img_facts01K46Stdlib9micromega=RingMicromega3Op201c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>AsanPlanImages3APHc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>AsanPlanImages=asan_res_hullc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>AsanPlanImages>asan_res_sizesc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>AsanPlanImages>asan_shadow_ok".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AP.
Open Scope Z_scope.

Definition ASEGS := Tgt_example_large_fuzzer_asan.M.loaded_segments.
Definition AITAB : itab := mk_itab ASEGS ASAN_A_TEXT_LO ASAN_A_TEXT_N.

Lemma asan_IT_ok : itab_sound ASEGS AITAB.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanPlanImages ()) [] "p;3g0000j30Tg001_g003Fg005330o"). Qed.

Lemma asan_wx : wx_segs_nowrap ASEGS.
Proof. exact Asan_wx_nowrap. Qed.

Definition segs_in_hull_b (segs : list Segment) (lo hi : Z) : bool :=
  forallb (fun seg => (lo <=? Z.of_N (seg_base seg)) && (Z.of_N (seg_base seg) + Z.of_N (seg_size seg) <=? hi))%bool segs.

Lemma find_segment1_none_outside : forall segs lo hi x,
  segs_in_hull_b segs lo hi = true -> (x < lo \/ hi <= x) -> find_segment segs x 1 = None.
Proof.
  induction segs as [|s l IH]; intros lo hi x Hb Hx; [reflexivity|].
  cbn [segs_in_hull_b forallb] in Hb. apply andb_true_iff in Hb as [Hs Hl].
  apply andb_true_iff in Hs as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  cbn [find_segment].
  replace (Z.leb (Z.of_N (seg_base s)) x && Z.leb (x + 1) (Z.of_N (seg_base s) + Z.of_N (seg_size s)))%bool with false.
  - exact (IH lo hi x Hl Hx).
  - symmetry. apply andb_false_iff. destruct Hx as [Hx|Hx]; [left | right]; apply Z.leb_gt; lia.
Qed.

Lemma asan_segs_in_hull : segs_in_hull_b ASEGS (img_lo ASAN_A) (img_hi ASAN_A) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma asan_in_hull : forall a : word,
  APS.in_hull ASAN_A (bv_unsigned a) = false -> find_segment ASEGS (bv_unsigned a) 1 = None.
Proof.
  intros a H. apply (find_segment1_none_outside ASEGS (img_lo ASAN_A) (img_hi ASAN_A)); [exact asan_segs_in_hull|].
  unfold APS.in_hull in H. apply andb_false_iff in H as [H|H]; [apply Z.leb_gt in H; left | apply Z.ltb_ge in H; right]; lia.
Qed.

Lemma asan_res_len : APS.res_len_ok ASEGS ASAN_A.
Proof. vm_compute. reflexivity. Qed.

Lemma asan_res_hull : Forall (fun iv => img_lo ASAN_A <= bv_unsigned (fst iv) /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= img_hi ASAN_A) (segments_reserved ASEGS).
Proof.
  assert (E : segments_reserved ASEGS = [(Z_to_bv 64 0x10000, Z_to_bv 64 0x24000); (Z_to_bv 64 0x34000, Z_to_bv 64 0x87000);
                                         (Z_to_bv 64 0xbb000, Z_to_bv 64 0x2000); (Z_to_bv 64 0xbd000, Z_to_bv 64 0x55d000)])
    by (vm_compute; reflexivity).
  rewrite E. cbn [img_lo img_hi ASAN_A].
  repeat constructor; cbn [fst snd]; rewrite ?u64_lit by lia; lia.
Qed.

Lemma asan_hull_cover : AsanNodesMmLib.hull_cover ASEGS ASAN_A.
Proof.
  assert (E : segments_reserved ASEGS = [(Z_to_bv 64 0x10000, Z_to_bv 64 0x24000); (Z_to_bv 64 0x34000, Z_to_bv 64 0x87000);
                                         (Z_to_bv 64 0xbb000, Z_to_bv 64 0x2000); (Z_to_bv 64 0xbd000, Z_to_bv 64 0x55d000)])
    by (vm_compute; reflexivity).
  unfold AsanNodesMmLib.hull_cover. rewrite E. cbn [img_lo img_hi ASAN_A]. split; [lia|]. intros z Hz.
  destruct (Z_lt_le_dec z 0x34000); [exists (Z_to_bv 64 0x10000, Z_to_bv 64 0x24000); split; [left; reflexivity|]|].
  { cbn [fst snd]. rewrite !u64_lit by lia. lia. }
  destruct (Z_lt_le_dec z 0xbb000); [exists (Z_to_bv 64 0x34000, Z_to_bv 64 0x87000); split; [right; left; reflexivity|]|].
  { cbn [fst snd]. rewrite !u64_lit by lia. lia. }
  destruct (Z_lt_le_dec z 0xbd000); [exists (Z_to_bv 64 0xbb000, Z_to_bv 64 0x2000); split; [right; right; left; reflexivity|]|].
  { cbn [fst snd]. rewrite !u64_lit by lia. lia. }
  exists (Z_to_bv 64 0xbd000, Z_to_bv 64 0x55d000). split; [right; right; right; left; reflexivity|].
  cbn [fst snd]. rewrite !u64_lit by lia. lia.
Qed.

Lemma asan_hull_ok : APS.hull_ok ASAN_A.
Proof. unfold APS.hull_ok. cbn [img_lo img_hi ASAN_A]. unfold KHI. repeat split; reflexivity || lia. Qed.

Lemma asan_shadow_ok : APS.shadow_ok ASAN_A.
Proof. unfold APS.shadow_ok. cbn [shadow_off ASAN_A]. lia. Qed.

Lemma asan_res_sizes : APS.sum_sizes (segments_reserved ASEGS) = 0x60a000.
Proof. vm_compute. reflexivity. Qed.

Lemma asan_hex2 : scanN Tgt_example_large_fuzzer_asan_seg_bytes_002 64 0 8192 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma asan_hex3 : scanN Tgt_example_large_fuzzer_asan_seg_bytes_003 64 0 5623808 = true.
Proof.
  apply (scanN_prefix_zwin Tgt_example_large_fuzzer_asan_seg_bytes_003 20480 5623808 (Uint63.of_Z 40960) (Uint63.of_Z 11206656)).
  - vm_cast_no_check (eq_refl true).
  - vm_cast_no_check (eq_refl true).
  - reflexivity.
  - reflexivity.
  - vm_compute. discriminate.
  - vm_compute. discriminate.
Qed.
Lemma asan_len2 : Z.to_N (Uint63.to_Z (PrimString.length Tgt_example_large_fuzzer_asan_seg_bytes_002) / 2) = 8192%N.
Proof. vm_compute. reflexivity. Qed.
Lemma asan_len3 : Z.to_N (Uint63.to_Z (PrimString.length Tgt_example_large_fuzzer_asan_seg_bytes_003) / 2) = 5623808%N.
Proof. vm_compute. reflexivity. Qed.

Lemma asan_segs_eq : ASEGS = [Tgt_example_large_fuzzer_asan_segment_000; Tgt_example_large_fuzzer_asan_segment_001;
                              Tgt_example_large_fuzzer_asan_segment_002; Tgt_example_large_fuzzer_asan_segment_003].
Proof. reflexivity. Qed.

Lemma asan_rw_window : forall m (x : word),
  0xbb000 <= bv_unsigned x < 0x61a000 -> wview ASEGS m x <> None.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [discriminate|].
  destruct (find_segment ASEGS (bv_unsigned x) 1) as [seg|] eqn:Hf.
  - apply find_segment_some_spec in Hf as (Hin & Hb & Ht).
    rewrite asan_segs_eq in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]];
      cbn [seg_base seg_size seg_writable seg_perms seg_bytes string_has Ascii.eqb
           Tgt_example_large_fuzzer_asan_segment_000 Tgt_example_large_fuzzer_asan_segment_001
           Tgt_example_large_fuzzer_asan_segment_002 Tgt_example_large_fuzzer_asan_segment_003] in Hb, Ht |- *.
    + exfalso. lia.
    + exfalso. lia.
    + cbn -[segment_byte_at]. apply (segment_byte_at_some1 _ 8192); [exact asan_hex2 | rewrite asan_len2; lia | rewrite Z2N.id by lia; cbn in Hb, Ht; lia].
    + cbn -[segment_byte_at]. apply (segment_byte_at_some1 _ 5623808); [exact asan_hex3 | rewrite asan_len3; lia | rewrite Z2N.id by lia; cbn in Hb, Ht; lia].
  - exfalso. destruct (Z.lt_ge_cases (bv_unsigned x) 0xbd000) as [Hl|Hl].
    + apply (find_segment_none_spec _ _ _ Hf Tgt_example_large_fuzzer_asan_segment_002);
        [rewrite asan_segs_eq; cbn; tauto | cbn; lia].
    + apply (find_segment_none_spec _ _ _ Hf Tgt_example_large_fuzzer_asan_segment_003);
        [rewrite asan_segs_eq; cbn; tauto | cbn; lia].
Qed.

From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanInit.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.

Definition APH : PhdrInfo := Tgt_example_large_fuzzer_asan.M.phdrs.

Lemma asan_img_facts : img_facts ASEGS ASAN_A APH.
Proof.
  constructor.
  - repeat split; reflexivity.
  - cbn [img_lo img_hi ASAN_A]. lia.
  - vm_compute. reflexivity.
  - exact asan_res_hull.
  - rewrite asan_res_sizes. reflexivity.
  - cbn [rw_lo rw_len ASAN_A]. split; [lia|]. intros m x Hx. apply asan_rw_window. lia.
  - exact asan_shadow_ok.
  -
    split; apply Nat.leb_le; vm_compute; reflexivity.
Qed.
