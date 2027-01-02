(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: placement_ok and placement_ok_b are the model's Linux placement search for a null hint (linux_place, linux_place_b) in place of the bottom-up floor and no-higher-fit test, placement_policy is proved (placement_policy_holds), placement_ok_thp, topdown_search_window and placement_ok_window are added and the floor lemmas removed, as LPS 727298f3's theories/Common/AsanCeil.v has them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/cjson/cjson_read_fuzzer/proofs/lib/AS/AsanCeil.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 30 of its 135 lines of code are new or changed and 355 lines of the source are left out. *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State StackLayout Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Syscall Uapi.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import Placement.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import PlacementSearch.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_AsanCeil () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02K47Corelib4Init5Logic2eq01K47Corelib7Numbers7BinNums8positive01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03C47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib7Classes?RelationClasses;reflexivityC47Corelib7Program6Basics4flipC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic2eq00K47Corelib7Numbers7BinNums1N02C4ELinuxProcessSemantics?LinuxProcessSem5State<vm_mmap_baseC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions;bv_unsignedC45stdpp9bitvector;definitions:bv_modulusI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z3lebI45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4prod00C4ELinuxProcessSemantics?LinuxProcessSem5State;vm_reservedC4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?PlacementSearch<higher_fit_bC47Corelib4Init9Datatypes4negbC47Corelib4Init9Datatypes3orbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?PlacementSearch=no_higher_fitI47Corelib4Init5Logic2or00C47Corelib4Init5Logic3iffC46Stdlib4Bool4Bool<orb_true_iffC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9MorphismsFreflexive_proper_proxyC47Corelib7Classes>Morphisms_Prop?or_iff_morphismC56Stdlib6ZArith6BinInt1Z6leb_leC47Corelib7Classes9Morphisms:respectfulC46Stdlib4Bool4Bool=negb_true_iffC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?PlacementSearchAno_higher_fit_iffc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanCeil>placement_ok_bc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanCeil<placement_okC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C47Corelib7Classes?RelationClasses>iff_TransitiveI4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps00K47Corelib7Numbers7BinNums1Z01C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizec99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanCeil>bottomup_floorC4ELinuxProcessSemantics?LinuxProcessSem5State:two_pow_64C47Corelib7Classes?RelationClasses=iff_ReflexiveK47Corelib4Init9Datatypes4bool02C47Corelib4Init5Logic5proj2C47Corelib4Init5Logic8eq_ind_rC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall5w_is0c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanCeilGplacement_ok_b_of_floorc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanCeilChint_placement_ok_bc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanCeil:init_sp_okK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3subC4ELinuxProcessSemantics?LinuxProcessSem5State:vm_init_spC4ELinuxProcessSemantics?LinuxProcessSem5State9alloc_topK46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanCeil=alloc_ceilingc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanCeilJalloc_ceiling_le_alloc_topK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t03K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01C4ELinuxProcessSemantics?LinuxProcessSem3Run8valid_spC4ELinuxProcessSemantics?LinuxProcessSem5State:init_modelC4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsI4ELinuxProcessSemantics?LinuxProcessSem5State9ProcInput00C4ELinuxProcessSemantics?LinuxProcessSem5State<sp_window_loC4ELinuxProcessSemantics?LinuxProcessSem5State<sp_window_hiK4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps01K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3addC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega7EnvRing5PExpr03C4ELinuxProcessSemantics?LinuxProcessSem5State?page_round_up_ZK46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00K46Stdlib9micromega=RingMicromega3Op205C45stdpp9bitvector;definitions7Z_to_bvC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapBmmap_off_aligned_bC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap?mmap_flags_coreC56Stdlib6ZArith6BinInt1Z7testbitC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7eqb_neqC56Stdlib6ZArith6BinInt1Z9land_specC47Corelib4Init9Datatypes4andbC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z6bits_0C56Stdlib6ZArith6BinInt1Z:ldiff_specC56Stdlib6ZArith6BinInt1Z5ldiffC47Corelib4Init5Logic9False_indC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap;mmap_anon_bC5ELinuxProcessSemantics?LinuxProcessSem3Sys4Uapi=MAP_ANONYMOUSC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap=MAP_NORESERVEI47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C46Stdlib6ZArith4Zdiv:Z_mod_multC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?PlacementSearchBpage_round_up_Z_geC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem;StackLayout?at_random_bytesC47Corelib5Lists7ListDef6repeatC47Corelib4Init9Datatypes6lengthC47Corelib4Init5Peano2ltC47Corelib5Lists7ListDef5skipnC47Corelib5Lists7ListDef6firstnC47Corelib5Lists7ListDef3nthC56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega;ZifyClasses;rew_iff_revC47Corelib4Init9Datatypes8list_indC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses5mkappI47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith4Znat5Nat2Z6inj_ltC56Stdlib6ZArith4Znat5Nat2Z8inj_succ".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition alloc_ceiling : Z := 0x7fff7f800000.
Lemma alloc_ceiling_val : alloc_ceiling = 0x7fff7f800000.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanCeil ()) [] "p;1p;2g0000j10Tg000Uj16Tg0013j25Tg001Mj11Tf0R0#1#1p=7%10#1#1#1p=2%00#0p=4%00#0#0#0p=3g0022g002P#7#2#2#2#0#2#2#0#4#3#3#3#3#3#6'5o"). Qed.

Definition bottomup_floor : Z := 0x2aaaaaaab000.
Lemma bottomup_floor_val : bottomup_floor = 0x2aaaaaaab000.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanCeil ()) [] "p;1p;2g001Mj13Tg000Uj14Tg0013j25Tg0000j12Tf0R0#2#3#2#3p=0%20#2p=1g0022g002P#0#0#0#0#0#0#0#0#3#1#1#1#1#1#1#4'5o"). Qed.

Definition placement_ok (h : VmMaps) (aZ nZ : Z) : Prop :=
  exists thp : bool, linux_place h thp (Z_to_bv 64 0) nZ aZ.

Definition placement_ok_b (h : VmMaps) (aZ nZ : Z) : bool :=
  (match linux_place_b h true (Z_to_bv 64 0) nZ with
   | Some x => (x =? aZ)%Z | None => false end)
  || (match linux_place_b h false (Z_to_bv 64 0) nZ with
      | Some x => (x =? aZ)%Z | None => false end).

Lemma placement_ok_b_iff : forall h aZ nZ,
  0 < nZ -> nZ mod page_size = 0 ->
  (placement_ok_b h aZ nZ = true <-> placement_ok h aZ nZ).
Proof.
  intros h aZ nZ HnPos HnAl. unfold placement_ok_b, placement_ok.
  assert (K : forall thp,
    (match linux_place_b h thp (Z_to_bv 64 0) nZ with
     | Some x => (x =? aZ)%Z | None => false end) = true
    <-> linux_place h thp (Z_to_bv 64 0) nZ aZ).
  { intro thp.
    destruct (linux_place_b_spec h thp (Z_to_bv 64 0) nZ HnPos HnAl)
      as [Hsome Hnone].
    destruct (linux_place_b h thp (Z_to_bv 64 0) nZ) as [x|] eqn:Hb.
    - split.
      + intro E. apply Z.eqb_eq in E. subst x. now apply Hsome.
      + intro Hp. apply Z.eqb_eq.
        exact (linux_place_unique _ _ _ _ _ _ (proj1 (Hsome x) eq_refl) Hp).
    - split; [discriminate|]. intro Hp. exfalso.
      exact (proj1 Hnone eq_refl aZ Hp). }
  rewrite orb_true_iff, (K true), (K false).
  split; [intros [H|H]; [now exists true | now exists false]
         | intros ([|] & H); [now left | now right]].
Qed.

Lemma placement_ok_thp : forall h thp aZ nZ,
  linux_place h thp (Z_to_bv 64 0) nZ aZ -> placement_ok h aZ nZ.
Proof. intros h thp aZ nZ H. now exists thp. Qed.

Definition hint_placement_ok_b (addr : word) (h : VmMaps) (aZ nZ : Z) : bool :=
  if w_is0 addr then placement_ok_b h aZ nZ else true.

Lemma hint_placement_ok_b_nonnull : forall addr h aZ nZ,
  w_is0 addr = false -> hint_placement_ok_b addr h aZ nZ = true.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanCeil ()) [] "h01Hh12aZh24addrh31bh41hh52nZp;1p;3p;2p;6p;4g0000j10Tg007Yj18Tg00<0j13Tg00Vdj12Tg007?j31Tg00JHj37Tg0013j26Tg00VFj64Tg00YHj45Tg002P#0#0#0#0#0#0#8#3g00P4g0022R0g00NCR1f3R2#2g00UKR331P1P3P1P1f0R3f4R4f2R5772g00NcR6n0100000020000=116X311616%24P3E4P4P2P5f1C5=116eW0X50W1W4W2o"). Qed.

Lemma topdown_search_window : forall h nZ a,
  topdown_search h nZ a -> (a + nZ <= mmap_top h)%Z \/ (task_unmapped_base <= a)%Z.
Proof.
  intros h nZ a H. unfold topdown_search in H. cbv zeta in H.
  destruct H as [[(_ & _ & Hhi & _) _] | [_ [(_ & Hlo & _ & _) _]]];
    [now left | now right].
Qed.

Lemma placement_ok_window : forall h aZ nZ,
  placement_ok h aZ nZ ->
  (aZ + nZ <= mmap_top h)%Z \/ (task_unmapped_base <= aZ)%Z.
Proof.
  intros h aZ nZ (thp & Hpl).
  unfold linux_place in Hpl. cbv zeta in Hpl.
  assert (Hg : hint_address (Z_to_bv 64 0) = 0) by (vm_compute; reflexivity).
  rewrite Hg, Z.eqb_refl in Hpl. cbv iota in Hpl.
  pose proof pmd_size_pos as Hpmd.
  destruct (thp && (nZ mod pmd_size =? 0)%Z)%bool.
  - destruct Hpl as [(ret & Hret & ->)|[_ Hts]].
    + pose proof (thp_align_bounds ret) as [Hb1 Hb2].
      destruct (topdown_search_window _ _ _ Hret) as [Hhi|Hlo];
        [left|right]; lia.
    + exact (topdown_search_window _ _ _ Hts).
  - exact (topdown_search_window _ _ _ Hpl).
Qed.

Definition placement_policy : Prop :=
  forall (h : VmMaps) (thp : bool) (a : word) (nZ : Z),
    0 < nZ -> nZ mod page_size = 0 ->
    linux_place h thp (Z_to_bv 64 0) nZ (bv_unsigned a) ->
    placement_ok_b h (bv_unsigned a) nZ = true.

Theorem placement_policy_holds : placement_policy.
Proof.
  intros h thp a nZ HnPos HnAl Hpl.
  apply (placement_ok_b_iff h (bv_unsigned a) nZ HnPos HnAl).
  now exists thp.
Qed.

Definition init_sp_ok (h : VmMaps) : Prop := sp_window_lo <= bv_unsigned (vm_init_sp h).

Lemma alloc_ceiling_le_alloc_top : forall h, init_sp_ok h -> alloc_ceiling <= alloc_top h.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanCeil ()) [] "h04__x1h11Hh27__arithh34__ffh48__varmaph55__with61hp;1p;2p;4p;3p;8p;7g00Znj1STg00\Kj1RTg00\kj1CTg00]Kj2?Tg00]ij1QTg00^Gj1LTg001Mj11Tg0000j10Tg000Uj15Tg00_2j26Tg00_Uj2PTg00`8j4<Tg00`cj1KTg00aEj3:Tg00ahj3ITg00bKj8HTg00boj2BTg0013j2DTg00cQj2ETg007?j3ATg00d=j3FTg00d\j4GTg005gj27Tg00eNj2;Tg00ekj2@Tg007Yj1>Tg00fHj1MTg009ej2NTg00gAj1=Tg00h9j7OTf0R0#1#1p=J%10#1#1#1p=2%00#0p=4%00#0#0#0p=8%00#0#0#0#0#0#0#0p=3f1R1g00h]R2g00i<R3P3g00i\R4P0g00j<FOp=9g00P4%S0g0022R5g00j\R6#R%C61?51%Q5%L5R6P2P3P3P4P5g002PR2#J#2#2#2R7#1#0#4#8#3#3#3#5R8,65g00kHR91P52R:C<,96%K3P5%07#2#2#0#4#8#3#3#5R7,65P9%02#4R2#5R9,65%02#4R2#8#5R3,65R;5:5=:5;9I5:C<,96GH1B64P0f2R6g00NCR4g00NcR:'D1E06=A4:dg00Pk=F51CGb3b4b5W017801;93/;3,@1,77[^05P0%>2%M6'NP1O2b2g00ko%=1'7eW1W6o"). Qed.

Lemma alloc_top_ge_of_ceiling : forall h z, init_sp_ok h -> z <= alloc_ceiling -> z <= alloc_top h.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanCeil ()) [] "h04__x1h14__x2h24__x3h31Hh42H0h52Hzh67__arithh74__ffh88__varmaph95__with:1hh;1zp;1p;2p;3p;4p;7p;8g00Znj1NTg005gj20Tg00mOj2?Tg00gAj15Tg00o<j19Tg00o[j23Tg010Dj38Tg010mj2>Tg00\Kj1=Tg011Yj3<Tg00\kj1;Tg00]Kj27Tg0129j4:Tg00]ij1MTg00^Gj1LTg001Mj1KTg00_Uj24Tg0000j1ATg00`cj1@Tg00boj2BTg0013j2CTg00cQj2DTg007?j3ETg00d=j3FTg00d\j4GTg00`8j4HTg00h9j7ITg00bKj8JTg0022R0f1R1g00kHf0R2CHp=1P1g00h]R3g00i<R4P4g00i\R5P2g00j<FIp=2f3R6P3P4P4P5f2R3P1P2GJp=6g00P4%N1g00koR7,011?61%56,07g00j\R8g012WR9#9R:#9,30130:1309580580g0136'>%=83<%;8P01703P11706C:%M0%L0R8g002PR9#K,40R:%A9,40R;'1,28%@4R4P81409R9/1:,28P4119;,28C6C61B85P2P3g00NCR8g00NcR5'C1D23=E85dg00Pk=F01CGb7b8b9X00X10X20103110161036[[^00^10^20P2P7f5#5f4P1P3O5b6b4W5W3X;0W:o"). Qed.

Lemma init_sp_ok_init_model : forall reserved brk0 mbase sp lim inp,
  valid_sp sp -> init_sp_ok (m_vmmaps (init_model reserved brk0 mbase sp lim inp)).
Proof.
ltac2:(KReplay.run1 (kr_t_AsanCeil ()) [] "h01Hh13Hloh22_Hh33_H0h44brk0h53inph63limh75mbaseh88reservedh92spp;1p;2p;6p;3g0000j12Tg007Yj1@Tg00<0j1;Tg00<Sj29Tg00\kj1?Tg013bj1<Tg009ej20Tg005gj21Tg000Uj1:Tg006_j24Tg00;8R0j28Tg014Wj65Tg015Pj17Tg00Znj16Tg00fHj1>Tg007?j3=Tg0022R1f0R2g00Pk3=p=3g002P#2#2#2#2R3#2#2#@R4#;R5/95#?g016Gf2R6#<P0g017AR7f3R8,04R9'1g018<R:,19%:3R3,49#3'8f7R9f6R;f5R<f4P8P6E5#7#6P2104<,17104;R6/1:1463#3'8P01049R0/1:1403#3f;R0f:R6f9R8f8P9P;E5#7#6P21048/1:1046/43#3P<f>f=f<P0P6P8E5#7R8#>,04,17e%68eW3W2f1R8P2O2n2001000000120000000W0W1P8P2O2n2001000000120000000W0W5X61X95X75X45W8o"). Qed.

Lemma init_sp_ok_same : forall h h', vm_init_sp h' = vm_init_sp h -> init_sp_ok h -> init_sp_ok h'.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanCeil ()) [] "h01Eh11Hh21bh31hh42h'p;1p;3p;2p;6g0000j10Tg007Yj18Tg00<0j12Tg00fHj11Tg007?j37Tg00Znj16Tg009ej23Tg005gj24Tg00VFj65Tg00P4R0g002P#0#0#0#0#0#0#8R1#2R2f0R3#1f1R4#137f2R5#6R6P2f3#1g017A1313'4X22P3%15P4E5P6eW1W0X40W3o"). Qed.

Lemma init_sp_ok_mkVmMapsFull : forall h r m na sb b l mb,
  init_sp_ok h -> init_sp_ok (mkVmMapsFull r m na sb b l mb (vm_init_sp h)).
Proof.
ltac2:(KReplay.run1 (kr_t_AsanCeil ()) [] "h01bh11hh21lh31mh42mbh52nah61rh72sbp;1p;2p;8g0000j10Tg007Yj19Tg00<0j14Tg00<Sj23Tg00\kj18Tg00Znj12Tg00fHj11Tg0197j85Tg009ej26Tg005gj27Tg00P4g002P#0#0#0#0#0#0#9R0#4R1/31#8R2g0022f7R3#2f0g017AP3f6f5f4f3f2f1f8#1G5R3#1,60'7e%23eUX41W2X01X71X52X32W6W1o"). Qed.

Lemma page_round_up_Z_ge_all : forall z, z <= page_round_up_Z z.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanCeil ()) [] "h07__arithh14__ffh28__varmaph35__with42H0h52H1h62H2h72H3h82H4h94__p1h:6__sat0h;6__sat1h<4__x1h=4__x2h>4__x3h?1qh@1rhA1HhB2H5hC2H6hD2HrhE1zp;1p;2p;4p;6p;3p;7p;8g0000j1>Tg000Uj1ITg00\Kj1jTg00\kj1\Tg019nj1XTg00]ij1UTg00^Gj1TTg00_2j2@Tg00`8j49Tg01:Lj6RTg00boj2iTg0013j2gTg00cQj2`Tg007?j3BTg00d=j3ZTg00d\j4YTg01;0j3Vj2KTg01;Qj24Tg00eNj25Tg006_j22Tg01;nj2:Tg01<Kj2GTg01=<j2FTg01=mj1STg01>Fj2Ej3QTg006Cj23Tg00;8R0j28Tg01>mj2DTg005gj27Tg01?Tj2HTg01@:j2JTg00o<j1NTg00o[j2CTg010Dj3PTg010mj2hTg011Yj3fTg00]Kj2OTg0129j4eTg00`cj1_Tg01@`j6^Tg001Mj1]Tg00_Uj2?Tg01ADj7[Tg01Ahj3LTg00ahj3aTg00aEj3MTg01BKj1bTg00ekj2cTg00h9j7dTg00bKj8WTf0R1#>#>p=;f2R2f1R3':/c1p=1P3g00h]R4g00i<R5P5g00i\R6P1g00j<Fdp=<g0022R7g00PkR87B1p=AAB731p=61781p=0f3R9P4P5P5P6P2P3P1GWp==g002PR:#>R;#>#;#;#;#;#;#IR<%I:R=511R>g00j\R?#jR@%\?RA%X7RB%U7RC%T7RDP4P5P5P6P71@7<REg01CIRF1@78RGC9,<DERRH1iD6RIP1P2g00NCRJg00NcRK'g1`12=BJKdAZ783CYRKb1b2b3%A<RJg01D0[RLP1b07V<14><,5<12><':,6>A13<=R>1G><%0>%0<RMA19<=RN/2<#0[[A12<=RO/F<%0ORPf4RQ?1<=RR/4<RS#0\M[1KN<%SJRT15<S12R<RS':,6R[1ER<138<RUf5RV?1<=RW/2<RX#013X<'8[1DW<13<8RYf6RZ?1<=R[/2<R\,3<17\8'8[1H[<f7?1<=R]/4<#A\J1J]<f8?1<=R^/2</6^\J14^<R_P7f9R`?1<=Ra/2<RbP7P@PAPBPCP7PGg01DMRGPEC9,<DRBPIPKb1b2b3PUP1b0b@b?b8b7b6b5b4b:b;7Q<12><R>#013><'81GO<%0S\M\P1FN<%0N14W<RN#0\M[1KR<15<N/:X,6W\T1EW<%0\13\<'8\U1D[<12]<R[,3<17[8'8\Y1H]<%A_\J1J^<16ba\J14a<P7f:Ra?1<=/2<P7P0%01131<f<152<'7P`%02139<R`p-0R0g012WRJ#NRb#N,C71C7b1C7J5P75P7g0136'h=f?@PAP71O72P31O79CePCPDPDPB%_5RBPDP4P5P5P6PDP4P5P5P6PVE^P7%]:,?7R6PGPEC9,<DF[C=PBPDPDPHPBP71?7:R:=L7E1@7=5a7PF1?7;R;9M7E=L76C9,<DC=PBP7P:g00kHAM7;EC9,<DC=C=PIPKb1b2b3X<7X=7X>7W918Q`\U15<9/:Q,6O\L159<,72[[^<7^=7^>7^90P1%0VPVPZf@Paf;O6b0WCWBP3P1O2n2001000000121000000b@b?b8b7b6b5b4b:b;bDbA%b1,71eXE7o"). Qed.

Lemma mmap_off_aligned_b_0 : mmap_off_aligned_b (Z_to_bv 64 0) = true.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanCeil ()) [] "p;2p;1p;3g0013j25Tg0000j10Tg007Yj12Tg01E4j21Tg01EZj14Tg007?j33Tg00NCR0g00NcR1'5g002P#0#0#0#0#0#0#2g00Pk'1#4=301do"). Qed.

Lemma mmap_anon_b_of_core : forall flags c,
  mmap_flags_core flags = c -> Z.testbit c 5 = true -> mmap_anon_b flags = true.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanCeil ()) [] "p'0h02HDh12HLh21bi001bh31Hh41eh51xh61yh71zh82H0h92Hbh:2Hch;1ch<5flagsp;1p;3p;2p;6g0000j16Tg007Yj1KTg00<0j1DTg01Faj1ATg007?j33Tg001Mj1JTg000Uj1FTg01Gej20Tg00@fj19Tg00H<j1@Tg009ej22Tg01HFj2=Tg01Hdj2<Tg01=mj1>Tg01IAj2ITg01Ibj3HTg01JEj21Tg01Jcj65Tg01K?j1ETg01K_j3CTg01LCj2?Tg01Lbj2BTg01MAj1GTg00NCR0f0R1g00NcR233p=8g00UKR39301p=7f1R4=301p=4A3031p=:A3021p=;g002P#6R5#6#6#6#6#6#KR6#Dg0022R7%A4=371%J5#FR5,04#8g00;8R8%91#8%74R9[%71%94#8[R:f2R;#9#8\9%@1P1n2001000000120000000X20P:^20P1f4R:,26g01NAR9'=g00PkR<'<P81<41#7A37;4#>R8[A3741#>1<;4#7[R=f3R>/<;#7\81I41P1n2001000000120000000X67X57P=^67^57P1f5,26/=9R=P<A37=<R=f6,26R8?H951=89/0510851095R8'1'4P7f7,26R;/=91015R9f8R?,26/05/18R@'4X77P1P<P4E510<5R<10;5/18'4P0P<f9R<,26R;/05RA/18,41X20P1P3%E5E5%:@g01O@R@=C;51?;@/0510@5#9R;,1A'4P7f:RA,26R8/?@f;,26/05/1;R@,49X77P1P<P?E510<51085/1;'4P010A5f<,26/05R5/1;,41X20P1P2P?E5%;@P5P0P01112#:%93R5,14#;g01D0R@]0]1P11122R?#:1125#;P0P3P0p-0R;P1P@g01PBR6n0110000020000X40g01P^RAP?P4E5P@1B@1R?b3W0W11132#:1135R5#;P0P2P0P;P1P6P@n0110000020000X40PAP5P1E5P@P?b3W0W1n0110000020000P:P4O2b2b0b0b0b1b1b1W8%>=eO3b3O2b3%G>#8eW9W:W;W<o"). Qed.

Lemma page_round_up_Z_aligned' : forall z, page_round_up_Z z mod page_size = 0.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanCeil ()) [] "h01zp;2p;1p;3g01;nj27Tg000Uj16Tg00ekj20Tg01;Qj21Tg01Q:j25Tg01BKj12Tg006_j23Tg007?j34Tg0022R0f0R1g00QIR2'7g002P#6'0/12/52%21/32g00Pk540eW0o"). Qed.
Lemma page_round_up_Z_pos' : forall z, 0 < z -> 0 < page_round_up_Z z.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanCeil ()) [] "h04__x1h14__x2h21Hh32Hzh47__arithh54__ffh68__varmaph75__with81zp;2p;1p;3p;4p;7p;8g006Cj25Tg01QZj1NTg01BKj16Tg005gj23Tg00o<j19Tg00o[j20Tg010Dj34Tg010mj2@Tg00\Kj1>Tg011Yj3=Tg00\kj1<Tg00]Kj2;Tg019nj1:Tg0129j4MTg00]ij1LTg00^Gj1KTg0000j1CTg00_Uj27Tg00`8j42Tg00`cj1ATg00_2j2BTg00boj2?Tg0013j2DTg00cQj2ETg007?j3FTg00d=j3GTg00d\j4HTg00h9j7ITg00bKj8JTf1R0g00h]R1g00i<R2P2g00i\R3f0R4g00j<FIp=1f3R5P1P2P2P3f2R1P0P4GJp=8g0022R6g00PkR7/54%N0%60,30g00j\R8g012WR9#9R:#9,06106:1069546546g0136'@%>83=%<8P61;61P0%:6CM%L6%K6R8P6g002PR9#C,76R:g00kH1769R9C2,18%A2R2P8P61B67R;g01DMR<P:C2,18P2P6P;P<P9C2,18C8C81?83P4P1g00NCR8g00NcR3'D1E41=F83dAG670CHb5b6b7X06X1613041571R7P7[[^06^16P4P5%65P0P1O4b4b2W3W8o"). Qed.

Definition zero_random_draw (rdraw : bv 128) : Prop := rdraw = Z_to_bv 128 0.

Lemma at_random_bytes_zero : at_random_bytes (Z_to_bv 128 0) = repeat (Z_to_bv 8 0) 16.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanCeil ()) [] "p;1p;2p;3g0000j12Tg007Yj16Tg00<0j1;Tg00\kj17Tg01SFj2?Tg01T9j3=Tg00\Kj1<Tg0013j2:Tg01E4j23Tg01T\j18Tg01U`j39Tg007?j3>Tg011Yj34Tg00o<j15Tf4f3f2f1f0R03434p=0%50#5p=1g002P#2#2#2R0#6R1#;R2#7R3P2g00PkR41?145=1R5P2P5P2P5P2P5P2P5P2P5P2P5P2P5P2P5P2P5P2P5P2P5P2P5P2P5P2P5P2P5%<2D0D0D0D0D0D0D0D0':%20#2#2#2#6/34#81314g012W#1#1#1#1#1#1#1#15925>3do"). Qed.

Lemma firstn1_skipn_nth : forall (l : list byte) (i : nat) (d : byte),
  (i < length l)%nat -> firstn 1 (skipn i l) = [nth i l d].
Proof.
ltac2:(KReplay.run1 (kr_t_AsanCeil ()) [] "p'0h02Hih14__x1h21ih31dh41lh53Hi0h67__arithh74__ffh84__p1h98__varmaph:5__with;4__x2h<4cstrh=1xh>2IHh?5cstr0i001np;1p;2p;3p;4p;6p;5p;<p;7p;8g0000j1ATg007Yj1_Tg00<0j1VTg00\kj1BTg01V?j21Tg01V_R0j22Tg00o<R1j13Tg01W7j39Tg01WUj38Tg01X4j4:Tg00\Kj1CTg011Yj30Tg007?j35Tg01XPR2j14Tg006CR3j27Tg0013j26Tg01Y0j4JTg01YWj1@Tg005gj2;Tg00]Kj2ITg00]ij1WTg00^Gj1UTg00_2j2HTg00_Uj2GTg00`8j4DTg00`cj1TTg01@`j6STg00boj2QTg00cQj2PTg00d=j3OTg00d\j4NTg000Uj1RTg01;nj2<Tg019nj1MTg0129j4^Tg01Ahj3LTg01Z<j4]Tg01Zgj5\Tg01[Il<KTg00h9j7[Tg00bKj8YTg01[nl<ZTg01\SR4g0022R5P0P2P3g01]2R6f3R7f2R8f1R9g012WR:g00PkR;f0R<M<Kp=XP9g00h]R=g00i<R>P>g00i\R?P<g00j<F[p==P5P9g01DMP<CDp=?P7P=P>P>P?P8P9P<GYp=>P4P5P0P2P3P6f5R6f4R3P7P8P9P<M<Kp=FP4P4P5P5P1P2P2P7g01]TP8P9P<M<Zp=Eg002PR2#AR1#A#A#_#VR0#BR@P01108,29%3:RAA9087580P0P8P7P9C:%C0RB50055@[^30^24RCX4@110B,29128:%48RD/7;REP8PD165D165;CXP<CJPE%@7%47,;;p-0REg00j\RF#CRG%BFRF1I59%W5RH%U5RIP51H5;RJg00kH1G52RKCD,=I%T>RLPI1?KJ,=IPLPIP=P>P>P?P7ESC>C>1QI?R?P<P8g00NCR>g00NcR='61P<8=5>=dAO5;9CNR=b7b9b:X15W81;;<179;P7[[^15^8EP<A906B980AP0P6PBP3C:=00B55@%46REP9P8O4b6b<b5W0X30X24A0037,10,29P41106#3,2<f7R>f6RJ500RM9909980AP0P9PMP7C:=00B55@]0P81103#3,2:A00JB,6@A00J6R6990:980AP0P:P6P8C:=00B55@eW0%3<110J#3'2PJP9P3110>RJ,29%49R6%4JR:'7P9P61656RMPJP:165:RNEF%39RO%3JRP'2%R2R2,<61<:2'7RQPO1<<2RRX=5RSP6O1PSP9P6PMCEPPPSP:O1PSPJP:PNCEEFP<CJPQ%@81;;Df9,10RD#@%4D,;;PGPFP51I58P9%M5C^PHPI1H52RH9L5K1G51R1=L5H'?,=IPL1?K1,=IC>P?P=b7b9b:X15X;51<92,7R1798[^15^;5P<f;,10#4PEP7O3b6b?b<b5C]O3f8=00>R>990O980AP0POP>P3C:=00B55@eW0X24P<O1n0110000020011100P<O1W0X30X24X>CX4@X=0P<D\W4o"). Qed.
