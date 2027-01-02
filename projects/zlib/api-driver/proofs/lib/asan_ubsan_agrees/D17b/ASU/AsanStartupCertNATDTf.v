(* SPDX-License-Identifier: MIT *)
(* This text of the T-limit start-up certificate of stage D on the ASan+UBSan image for CONFIG_RSEQ = false (startup_plan_segC), checked in the kernel piece by piece:
   every piece state is a plain Definition and every piece lemma is about the piece's own constant, so each piece is
   computed once; the pieces are joined by StartupHSMach.cut_step / check_split_*, AsanStartupCertNCm.split_both_c,
   StartupHSRunCut.rcut_prun_step, AsanStartupCertN2k.leaf_ok and AsanStartupCertNAk's check_drop / drop_ok, case2_both
   and brk2_ok. The table is forced once. certDT_f joins the paths. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require AxSymExec3B.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanPlanImages. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesWJoin.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlanAsan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHoleStates. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHSChains. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanStartupCertNA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanLimitT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartup.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require StartupHSMach StartupHSRunCut AsanStartupCertNCm AsanStartupCertN2k AsanStartupCertNAk.
Import ListNotations. Import AX2. Import AP. Import AHS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_AsanStartupCertNATDTf () := KReplay.lz_vm "##BbC:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3ASUEAsanStartupCertNATDTf6napc12I47Corelib4Init5Logic2eq00I;!tG_2AS8AsanPlan2AP4cres00!uC~r_12K!u%u2K!v?+7Numbers7BinNums1Z!sD?8positive!sKI3!u2qplan0KC!szc=!w0&HSMach3HSM2HZ!x3{7nast_12!u+v8cut_step!u2e>!w,'Images5ASEGS!u%a!s}+HoleStates3AHS4ITDnC!y,pBOTHK!~P19Datatypes3nat!zk/!sE71!v_a2AS:AsanLimitT7LIMIT_T!szd!v[$NodesWJoin3XNS!xWe;!zc-3XE0!sxsB0!yLe<!yL$SChains3AHC3HSD!x0<4bool0!|nw5BFUEL!tG<6option02!#9Jo7loopctx!#9M|!#4@%1!#:U}q!t,~4nahz!u2~ln1!#352!#>~+1I!#3O?0!#5/o5check!{?v4rest".
Open Scope Z_scope.

Local Notation HZ := StartupHSMach.HSM.HZ.
Local Notation ITv := ITDn.
Local Notation HSr := (AHC.HSD false).
(* chk's step budget (AsanHoleStates.chk's bfuel, a nat count, not an address), StartupHSMach's named constant *)
Local Notation BF := StartupHSMach.HSM.BFUEL.
Local Notation CK F cs p := (check ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF F None cs p).

Definition nawt_0 : bool := Eval vm_compute in AsanStartupCertNCm.NCM.is_some (itab_lookup ITv 0).
Lemma nahz : HSr HZ = None.
Proof. vm_cast_no_check (@eq_refl (option acs) None). Qed.

Definition nast_0 : acs := AHC.stD false.
Local Strategy expand [nast_0].
Definition naq_0 : plan := startup_plan_segC.
Local Strategy expand [naq_0].
Definition naE_1 : expr := AsanStartupCertNCm.NCM.sp_e naq_0.
Local Strategy expand [naE_1].
Definition naM_1 : Z := AsanStartupCertNCm.NCM.sp_mid naq_0.
Local Strategy expand [naM_1].
Definition naer_1 : option (Z * Z) := erange (kn nast_0) naE_1.
Local Strategy expand [naer_1].
Definition naqa_1 : plan := AsanStartupCertNCm.NCM.sp_k1 naq_0.
Local Strategy expand [naqa_1].
Definition naqb_1 : plan := AsanStartupCertNCm.NCM.sp_k2 naq_0.
Local Strategy expand [naqb_1].
Lemma nasq1 : naq_0 = PSplit naE_1 naM_1 naqa_1 naqb_1.
Proof. vm_cast_no_check (@eq_refl plan naq_0). Qed.
Lemma nasv1 : expr_vars_lt 394 naE_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nasr1 : erange (kn nast_0) naE_1 = Some ((AsanStartupCertNCm.NCM.lo_of naer_1), (AsanStartupCertNCm.NCM.hi_of naer_1)).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z)) naer_1). Qed.
Definition nasa_1 : acs := set_kn nast_0 (KRange naE_1 (AsanStartupCertNCm.NCM.lo_of naer_1) naM_1 :: kn nast_0).
Local Strategy expand [nasa_1].
Definition nasb_1 : acs := set_kn nast_0 (KRange naE_1 (naM_1 + 1) (AsanStartupCertNCm.NCM.hi_of naer_1) :: kn nast_0).
Local Strategy expand [nasb_1].
Lemma nasm1 : (Z.leb (AsanStartupCertNCm.NCM.lo_of naer_1) naM_1 && Z.ltb naM_1 (AsanStartupCertNCm.NCM.hi_of naer_1))%bool = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nasp1 : CK 3000 nast_0 naq_0 = AsanStartupCertNCm.NCM.comb naE_1 naM_1 (CK 2999 nasa_1 naqa_1) (CK 2999 nasb_1 naqb_1).
Proof. refine (eq_trans (f_equal (fun p => CK 3000 nast_0 p) nasq1) _). refine (eq_trans (AsanStartupCertNCm.NCM.split_both_c ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2999 None nast_0 naE_1 naM_1 naqa_1 naqb_1 (AsanStartupCertNCm.NCM.lo_of naer_1) (AsanStartupCertNCm.NCM.hi_of naer_1) eq_refl nasv1 nasr1 nasm1) _). unfold nasa_1, nasb_1. reflexivity. Qed.
Definition nar_1 : cres := CK 2999 nasa_1 (StartupHSMach.HSM.cutl HZ 1 naqa_1).
Local Strategy expand [nar_1].
Definition nast_1 : acs := StartupHSMach.HSM.hole_st nar_1 nasa_1.
Local Strategy expand [nast_1].
Definition naq_1 : plan := StartupHSMach.HSM.rest 1 naqa_1.
Local Strategy expand [naq_1].
Lemma napc1 : nar_1 = CErr 4 (PHandoff HZ) nast_1.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_1)). Qed.
Lemma naln1 : StartupHSMach.HSM.lin 1 naqa_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae1 : CK 2999 nasa_1 naqa_1 = CK 2998 nast_1 naq_1.
Proof. pose proof napc1 as H0. unfold nar_1 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2998 2999 None nasa_1 naqa_1 nast_1 nahz naln1 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naqa_1) with naq_1 in H. exact H. Qed.
Definition nar_2 : cres := CK 2998 nast_1 (StartupHSMach.HSM.cutl HZ 1 naq_1).
Local Strategy expand [nar_2].
Definition nast_2 : acs := StartupHSMach.HSM.hole_st nar_2 nast_1.
Local Strategy expand [nast_2].
Definition naq_2 : plan := StartupHSMach.HSM.rest 1 naq_1.
Local Strategy expand [naq_2].
Lemma napc2 : nar_2 = CErr 4 (PHandoff HZ) nast_2.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_2)). Qed.
Lemma naln2 : StartupHSMach.HSM.lin 1 naq_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae2 : CK 2998 nast_1 naq_1 = CK 2997 nast_2 naq_2.
Proof. pose proof napc2 as H0. unfold nar_2 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2997 2998 None nast_1 naq_1 nast_2 nahz naln2 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_1) with naq_2 in H. exact H. Qed.
Definition nar_3 : cres := CK 2997 nast_2 (StartupHSMach.HSM.cutl HZ 1 naq_2).
Local Strategy expand [nar_3].
Definition nast_3 : acs := StartupHSMach.HSM.hole_st nar_3 nast_2.
Local Strategy expand [nast_3].
Definition naq_3 : plan := StartupHSMach.HSM.rest 1 naq_2.
Local Strategy expand [naq_3].
Lemma napc3 : nar_3 = CErr 4 (PHandoff HZ) nast_3.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_3)). Qed.
Lemma naln3 : StartupHSMach.HSM.lin 1 naq_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae3 : CK 2997 nast_2 naq_2 = CK 2996 nast_3 naq_3.
Proof. pose proof napc3 as H0. unfold nar_3 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2996 2997 None nast_2 naq_2 nast_3 nahz naln3 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_2) with naq_3 in H. exact H. Qed.
Definition nar_4 : cres := CK 2996 nast_3 (StartupHSMach.HSM.cutl HZ 1 naq_3).
Local Strategy expand [nar_4].
Definition nast_4 : acs := StartupHSMach.HSM.hole_st nar_4 nast_3.
Local Strategy expand [nast_4].
Definition naq_4 : plan := StartupHSMach.HSM.rest 1 naq_3.
Local Strategy expand [naq_4].
Lemma napc4 : nar_4 = CErr 4 (PHandoff HZ) nast_4.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_4)). Qed.
Lemma naln4 : StartupHSMach.HSM.lin 1 naq_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae4 : CK 2996 nast_3 naq_3 = CK 2995 nast_4 naq_4.
Proof. pose proof napc4 as H0. unfold nar_4 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2995 2996 None nast_3 naq_3 nast_4 nahz naln4 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_3) with naq_4 in H. exact H. Qed.
Definition nar_5 : cres := CK 2995 nast_4 (StartupHSMach.HSM.cutl HZ 1 naq_4).
Local Strategy expand [nar_5].
Definition nast_5 : acs := StartupHSMach.HSM.hole_st nar_5 nast_4.
Local Strategy expand [nast_5].
Definition naq_5 : plan := StartupHSMach.HSM.rest 1 naq_4.
Local Strategy expand [naq_5].
Lemma napc5 : nar_5 = CErr 4 (PHandoff HZ) nast_5.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_5)). Qed.
Lemma naln5 : StartupHSMach.HSM.lin 1 naq_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae5 : CK 2995 nast_4 naq_4 = CK 2994 nast_5 naq_5.
Proof. pose proof napc5 as H0. unfold nar_5 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2994 2995 None nast_4 naq_4 nast_5 nahz naln5 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_4) with naq_5 in H. exact H. Qed.
Definition nabo_2 : option (acs * acs) := node_brk2 BOTH LIMIT_T nast_5.
Local Strategy expand [nabo_2].
Lemma nawo2 : StartupHSMach.HSM.warm_opt nabo_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naba_2 : acs := StartupHSMach.HSM.brk_a nabo_2 nast_5.
Local Strategy expand [naba_2].
Definition nabb_2 : acs := StartupHSMach.HSM.brk_b nabo_2 nast_5.
Local Strategy expand [nabb_2].
Definition nabka_2 : plan := AsanStartupCertNAk.NAK.b2_k1 naq_5.
Local Strategy expand [nabka_2].
Definition nabkb_2 : plan := AsanStartupCertNAk.NAK.b2_k2 naq_5.
Local Strategy expand [nabkb_2].
Lemma nabq2 : naq_5 = PBrk2 nabka_2 nabkb_2.
Proof. vm_cast_no_check (@eq_refl plan naq_5). Qed.
Lemma nabe2 : is_ecall_at ASEGS nast_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nabn2 : node_brk2 BOTH LIMIT_T nast_5 = Some (naba_2, nabb_2).
Proof. vm_cast_no_check (@eq_refl (option (acs * acs)) (Some (naba_2, nabb_2))). Qed.
Definition nar_6 : cres := CK 2993 naba_2 (StartupHSMach.HSM.cutl HZ 1 nabka_2).
Local Strategy expand [nar_6].
Definition nast_6 : acs := StartupHSMach.HSM.hole_st nar_6 naba_2.
Local Strategy expand [nast_6].
Definition naq_6 : plan := StartupHSMach.HSM.rest 1 nabka_2.
Local Strategy expand [naq_6].
Lemma napc6 : nar_6 = CErr 4 (PHandoff HZ) nast_6.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_6)). Qed.
Lemma naln6 : StartupHSMach.HSM.lin 1 nabka_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae6 : CK 2993 naba_2 nabka_2 = CK 2992 nast_6 naq_6.
Proof. pose proof napc6 as H0. unfold nar_6 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2992 2993 None naba_2 nabka_2 nast_6 nahz naln6 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 nabka_2) with naq_6 in H. exact H. Qed.
Definition nar_7 : cres := CK 2992 nast_6 (StartupHSMach.HSM.cutl HZ 1 naq_6).
Local Strategy expand [nar_7].
Definition nast_7 : acs := StartupHSMach.HSM.hole_st nar_7 nast_6.
Local Strategy expand [nast_7].
Definition naq_7 : plan := StartupHSMach.HSM.rest 1 naq_6.
Local Strategy expand [naq_7].
Lemma napc7 : nar_7 = CErr 4 (PHandoff HZ) nast_7.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_7)). Qed.
Lemma naln7 : StartupHSMach.HSM.lin 1 naq_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae7 : CK 2992 nast_6 naq_6 = CK 2991 nast_7 naq_7.
Proof. pose proof napc7 as H0. unfold nar_7 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2991 2992 None nast_6 naq_6 nast_7 nahz naln7 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_6) with naq_7 in H. exact H. Qed.
Definition nar_8 : cres := CK 2991 nast_7 (StartupHSMach.HSM.cutl HZ 1 naq_7).
Local Strategy expand [nar_8].
Definition nast_8 : acs := StartupHSMach.HSM.hole_st nar_8 nast_7.
Local Strategy expand [nast_8].
Definition naq_8 : plan := StartupHSMach.HSM.rest 1 naq_7.
Local Strategy expand [naq_8].
Lemma napc8 : nar_8 = CErr 4 (PHandoff HZ) nast_8.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_8)). Qed.
Lemma naln8 : StartupHSMach.HSM.lin 1 naq_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae8 : CK 2991 nast_7 naq_7 = CK 2990 nast_8 naq_8.
Proof. pose proof napc8 as H0. unfold nar_8 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2990 2991 None nast_7 naq_7 nast_8 nahz naln8 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_7) with naq_8 in H. exact H. Qed.
Definition nar_9 : cres := CK 2990 nast_8 (StartupHSMach.HSM.cutl HZ 1 naq_8).
Local Strategy expand [nar_9].
Definition nast_9 : acs := StartupHSMach.HSM.hole_st nar_9 nast_8.
Local Strategy expand [nast_9].
Definition naq_9 : plan := StartupHSMach.HSM.rest 1 naq_8.
Local Strategy expand [naq_9].
Lemma napc9 : nar_9 = CErr 4 (PHandoff HZ) nast_9.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_9)). Qed.
Lemma naln9 : StartupHSMach.HSM.lin 1 naq_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae9 : CK 2990 nast_8 naq_8 = CK 2989 nast_9 naq_9.
Proof. pose proof napc9 as H0. unfold nar_9 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2989 2990 None nast_8 naq_8 nast_9 nahz naln9 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_8) with naq_9 in H. exact H. Qed.
Definition nar_10 : cres := CK 2989 nast_9 (StartupHSMach.HSM.cutl HZ 1 naq_9).
Local Strategy expand [nar_10].
Definition nast_10 : acs := StartupHSMach.HSM.hole_st nar_10 nast_9.
Local Strategy expand [nast_10].
Definition naq_10 : plan := StartupHSMach.HSM.rest 1 naq_9.
Local Strategy expand [naq_10].
Lemma napc10 : nar_10 = CErr 4 (PHandoff HZ) nast_10.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_10)). Qed.
Lemma naln10 : StartupHSMach.HSM.lin 1 naq_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae10 : CK 2989 nast_9 naq_9 = CK 2988 nast_10 naq_10.
Proof. pose proof napc10 as H0. unfold nar_10 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2988 2989 None nast_9 naq_9 nast_10 nahz naln10 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_9) with naq_10 in H. exact H. Qed.
Definition nabc_11 := StartupHSRunCut.RCUT.rcut_bc nast_10.
Local Strategy expand [nabc_11].
Definition nakx_11 := StartupHSRunCut.RCUT.rcut_kx nast_10.
Local Strategy expand [nakx_11].
Definition nal_11_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_11 nakx_11 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_10 ++ STOPS BOTH) 200 (StartupHSRunCut.RCUT.rcut_start nast_10).
Local Strategy expand [nal_11_1].
Lemma naw11_1 : AsanStartupCertNCm.NCM.warm_rcl nal_11_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_11_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_11 nakx_11 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_10 ++ STOPS BOTH) 200 nal_11_1.
Local Strategy expand [nal_11_2].
Lemma naw11_2 : AsanStartupCertNCm.NCM.warm_rcl nal_11_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_11_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_11 nakx_11 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_10 ++ STOPS BOTH) 200 nal_11_2.
Local Strategy expand [nal_11_3].
Lemma naw11_3 : AsanStartupCertNCm.NCM.warm_rcl nal_11_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_11_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_11 nakx_11 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_10 ++ STOPS BOTH) 200 nal_11_3.
Local Strategy expand [nal_11_4].
Lemma naw11_4 : AsanStartupCertNCm.NCM.warm_rcl nal_11_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_11_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_11 nakx_11 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_10 ++ STOPS BOTH) 200 nal_11_4.
Local Strategy expand [nal_11_5].
Lemma naw11_5 : AsanStartupCertNCm.NCM.warm_rcl nal_11_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_11 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_11 nakx_11 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_10 ++ STOPS BOTH) (BF - (200 + (200 + (200 + (200 + (200)))))%nat) nal_11_5.
Local Strategy expand [nafs_11].
Lemma nawf11 : StartupHSMach.HSM.warm_ss nafs_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_11 : list sentry := StartupHSMach.HSM.cl_log nafs_11.
Local Strategy expand [nalg_11].
Lemma nawg11 : StartupHSMach.HSM.warm_list nalg_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_11_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_11_8].
Definition naxc_11_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_11 (StartupHSMach.HSM.win nalg_11 7 8 (length nalg_11)) naxc_11_8.
Local Strategy expand [naxc_11_7].
Lemma nawx11_7 : StartupHSMach.HSM.warm_pair naxc_11_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_11_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_11 (StartupHSMach.HSM.win nalg_11 6 8 (length nalg_11)) naxc_11_7.
Local Strategy expand [naxc_11_6].
Lemma nawx11_6 : StartupHSMach.HSM.warm_pair naxc_11_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_11_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_11 (StartupHSMach.HSM.win nalg_11 5 8 (length nalg_11)) naxc_11_6.
Local Strategy expand [naxc_11_5].
Lemma nawx11_5 : StartupHSMach.HSM.warm_pair naxc_11_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_11_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_11 (StartupHSMach.HSM.win nalg_11 4 8 (length nalg_11)) naxc_11_5.
Local Strategy expand [naxc_11_4].
Lemma nawx11_4 : StartupHSMach.HSM.warm_pair naxc_11_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_11_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_11 (StartupHSMach.HSM.win nalg_11 3 8 (length nalg_11)) naxc_11_4.
Local Strategy expand [naxc_11_3].
Lemma nawx11_3 : StartupHSMach.HSM.warm_pair naxc_11_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_11_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_11 (StartupHSMach.HSM.win nalg_11 2 8 (length nalg_11)) naxc_11_3.
Local Strategy expand [naxc_11_2].
Lemma nawx11_2 : StartupHSMach.HSM.warm_pair naxc_11_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_11_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_11 (StartupHSMach.HSM.win nalg_11 1 8 (length nalg_11)) naxc_11_2.
Local Strategy expand [naxc_11_1].
Lemma nawx11_1 : StartupHSMach.HSM.warm_pair naxc_11_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_11_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_11 (StartupHSMach.HSM.win nalg_11 0 8 (length nalg_11)) naxc_11_1.
Local Strategy expand [naxc_11_0].
Lemma nawx11_0 : StartupHSMach.HSM.warm_pair naxc_11_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE11 : AxSymExec3B.AX2B.mk_stxs nabc_11 nalg_11 AxSymExec3B.AX2B.nt_empty = naxc_11_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_11 nalg_11 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_11 := StartupHSMach.HSM.cl_scan nabc_11 nafs_11 naxc_11_0.
Local Strategy expand [nasc_11].
Lemma naws11 : StartupHSMach.HSM.warm_pair nasc_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_11 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_11)) (fst naxc_11_0).
Local Strategy expand [nagl_11].
Lemma nawl11 : AsanStartupCertN2k.N2K.warm_pt nagl_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_11_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_11 (fst naxc_11_0) nagl_11 (StartupHSMach.HSM.win (s_know nafs_11) 0 4 (length (s_know nafs_11))) (StartupHSMach.HSM.win (fst (fst nasc_11)) 0 4 (length (s_know nafs_11))).
Local Strategy expand [naen_11_0].
Lemma nawe11_0 : StartupHSMach.HSM.warm_list naen_11_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_11_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_11 (fst naxc_11_0) nagl_11 (StartupHSMach.HSM.win (s_know nafs_11) 1 4 (length (s_know nafs_11))) (StartupHSMach.HSM.win (fst (fst nasc_11)) 1 4 (length (s_know nafs_11))).
Local Strategy expand [naen_11_1].
Lemma nawe11_1 : StartupHSMach.HSM.warm_list naen_11_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_11_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_11 (fst naxc_11_0) nagl_11 (StartupHSMach.HSM.win (s_know nafs_11) 2 4 (length (s_know nafs_11))) (StartupHSMach.HSM.win (fst (fst nasc_11)) 2 4 (length (s_know nafs_11))).
Local Strategy expand [naen_11_2].
Lemma nawe11_2 : StartupHSMach.HSM.warm_list naen_11_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_11_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_11 (fst naxc_11_0) nagl_11 (StartupHSMach.HSM.win (s_know nafs_11) 3 4 (length (s_know nafs_11))) (StartupHSMach.HSM.win (fst (fst nasc_11)) 3 4 (length (s_know nafs_11))).
Local Strategy expand [naen_11_3].
Lemma nawe11_3 : StartupHSMach.HSM.warm_list naen_11_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_11 : list kentry := concat [naen_11_0; naen_11_1; naen_11_2; naen_11_3].
Local Strategy expand [naen_11].
Lemma naeE11 : AxSymExec3B.AX2B.entriesG nabc_11 (fst naxc_11_0) nagl_11 (s_know nafs_11) (fst (fst nasc_11)) = naen_11.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_11 (fst naxc_11_0) nagl_11 (s_know nafs_11) (fst (fst nasc_11)) 4 eq_refl). reflexivity. Qed.
Definition nast_11 : acs := StartupHSMach.HSM.cl_mk 394 nast_10 nafs_11 (StartupHSMach.HSM.cl_kn nafs_11 nalg_11 (StartupHSMach.HSM.cl_sp nabc_11 naxc_11_0) naen_11).
Local Strategy expand [nast_11].
Lemma nawa11 : StartupHSMach.HSM.warm_acs nast_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_11 : plan := StartupHSMach.HSM.rest 1 naq_10.
Local Strategy expand [naq_11].
Lemma nagE11 : StartupHSMach.HSM.cl_log nafs_11 = nalg_11.
Proof. exact eq_refl. Qed.
Lemma naxF11 : StartupHSMach.HSM.cl_stx nabc_11 nalg_11 = naxc_11_0.
Proof. exact naxE11. Qed.
Lemma nasE11 : StartupHSMach.HSM.cl_scan nabc_11 nafs_11 naxc_11_0 = nasc_11.
Proof. exact eq_refl. Qed.
Lemma nalE11 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_11)) (fst naxc_11_0) = nagl_11.
Proof. exact eq_refl. Qed.
Lemma naeF11 : StartupHSMach.HSM.cl_en nabc_11 nafs_11 naxc_11_0 (StartupHSMach.HSM.cl_scan nabc_11 nafs_11 naxc_11_0) = naen_11.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE11. rewrite nalE11. exact naeE11. Qed.
Lemma nacc11 : StartupHSRunCut.RCUT.rcut_close 394 nabc_11 nast_10 nafs_11 = Some nast_11.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 394 nabc_11 nast_10 nafs_11). rewrite nagE11. rewrite naxF11. rewrite naeF11. exact eq_refl. Qed.
Lemma nara11 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_11 nakx_11 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_10 ++ STOPS BOTH) (200 + (200 + (200 + (200 + (200)))))%nat (StartupHSRunCut.RCUT.rcut_start nast_10) = nal_11_5.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_11_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_11_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_11_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_11_4; reflexivity|]. unfold nal_11_5; reflexivity. Qed.
Lemma nabk11 : StartupHSRunCut.RCUT.rcut_bc nast_10 = nabc_11.
Proof. unfold nabc_11. reflexivity. Qed.
Lemma nakk11 : StartupHSRunCut.RCUT.rcut_kx nast_10 = nakx_11.
Proof. unfold nakx_11. reflexivity. Qed.
Lemma naqr11 : naq_10 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_10) (AsanStartupCertNCm.NCM.pr_k naq_10).
Proof. vm_cast_no_check (@eq_refl plan naq_10). Qed.
Lemma nafk11 : fresh_ok 394 nast_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq11 : Nat.leb (200 + (200 + (200 + (200 + (200)))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae11 : CK 2988 nast_10 naq_10 = CK 2987 nast_11 naq_11.
Proof. pose proof nacc11 as H0. unfold nafs_11 in H0. refine (eq_trans (f_equal (fun p => CK 2988 nast_10 p) naqr11) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2987 nast_10 (AsanStartupCertNCm.NCM.pr_stops naq_10) (AsanStartupCertNCm.NCM.pr_k naq_10) (200 + (200 + (200 + (200 + (200)))))%nat nabc_11 nakx_11 nal_11_5 nast_11 nabk11 nakk11 nafk11 nalq11 nara11 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_10) with naq_11 in H. exact H. Qed.
Definition nar_12 : cres := CK 2987 nast_11 (StartupHSMach.HSM.cutl HZ 1 naq_11).
Local Strategy expand [nar_12].
Definition nast_12 : acs := StartupHSMach.HSM.hole_st nar_12 nast_11.
Local Strategy expand [nast_12].
Definition naq_12 : plan := StartupHSMach.HSM.rest 1 naq_11.
Local Strategy expand [naq_12].
Lemma napc12 : nar_12 = CErr 4 (PHandoff HZ) nast_12.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_12)). Qed.
Lemma naln12 : StartupHSMach.HSM.lin 1 naq_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae12 : CK 2987 nast_11 naq_11 = CK 2986 nast_12 naq_12.
Proof. ltac2:(KReplay.run1z (kr_t_AsanStartupCertNATDTf ()) [] "#$~0p%1p'2g0000g001OS1!s-$iS11g003=g004\g0060g006NS12Q12g0073O1O1O1g007Xg008lS13!s5$:BS14O3O3g00;bg00=>S15g00>US16g00?oS17g00AAS18Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%yg00A`S19!#5?$!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$YS1:g00B?S1;g00CSQ15Q17Q1:Q1;O4S1<g00DgS1=g00F9S1>g00GKS1?g00HbS1@O1Q19g00IBS1AQ13!}%$9O1!}[S!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%9:!$$lD!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$9S1BQ18Q1BO1S1Cg00J[S1Dg00K=S1EO1g00LTS1Fg00N4S1GQ14g00OSg00Q0g00ROg00RiQ1CO2f0OGQ10Q11g00SHS1HQ15Q16!$d;'Q1<Q1=Q1>Q1?Q!$c}%Q1AQ1CQ1DQ1EO1Q1FQ1GO?Q!sbMB!sb,4g00T[!uF$9O1Q1GO2O?O3f0i201HpB2120i212H0!s2$1o").
Qed.
Definition nar_13 : cres := CK 2986 nast_12 (StartupHSMach.HSM.cutl HZ 1 naq_12).
Local Strategy expand [nar_13].
Definition nast_13 : acs := StartupHSMach.HSM.hole_st nar_13 nast_12.
Local Strategy expand [nast_13].
Definition naq_13 : plan := StartupHSMach.HSM.rest 1 naq_12.
Local Strategy expand [naq_13].
Lemma napc13 : nar_13 = CErr 4 (PHandoff HZ) nast_13.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_13)). Qed.
Lemma naln13 : StartupHSMach.HSM.lin 1 naq_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae13 : CK 2986 nast_12 naq_12 = CK 2985 nast_13 naq_13.
Proof. pose proof napc13 as H0. unfold nar_13 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2985 2986 None nast_12 naq_12 nast_13 nahz naln13 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_12) with naq_13 in H. exact H. Qed.
Definition nar_14 : cres := CK 2985 nast_13 (StartupHSMach.HSM.cutl HZ 1 naq_13).
Local Strategy expand [nar_14].
Definition nast_14 : acs := StartupHSMach.HSM.hole_st nar_14 nast_13.
Local Strategy expand [nast_14].
Definition naq_14 : plan := StartupHSMach.HSM.rest 1 naq_13.
Local Strategy expand [naq_14].
Lemma napc14 : nar_14 = CErr 4 (PHandoff HZ) nast_14.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_14)). Qed.
Lemma naln14 : StartupHSMach.HSM.lin 1 naq_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae14 : CK 2985 nast_13 naq_13 = CK 2984 nast_14 naq_14.
Proof. pose proof napc14 as H0. unfold nar_14 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2984 2985 None nast_13 naq_13 nast_14 nahz naln14 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_13) with naq_14 in H. exact H. Qed.
Definition nar_15 : cres := CK 2984 nast_14 (StartupHSMach.HSM.cutl HZ 1 naq_14).
Local Strategy expand [nar_15].
Definition nast_15 : acs := StartupHSMach.HSM.hole_st nar_15 nast_14.
Local Strategy expand [nast_15].
Definition naq_15 : plan := StartupHSMach.HSM.rest 1 naq_14.
Local Strategy expand [naq_15].
Lemma napc15 : nar_15 = CErr 4 (PHandoff HZ) nast_15.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_15)). Qed.
Lemma naln15 : StartupHSMach.HSM.lin 1 naq_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae15 : CK 2984 nast_14 naq_14 = CK 2983 nast_15 naq_15.
Proof. pose proof napc15 as H0. unfold nar_15 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2983 2984 None nast_14 naq_14 nast_15 nahz naln15 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_14) with naq_15 in H. exact H. Qed.
Definition nabc_16 := StartupHSRunCut.RCUT.rcut_bc nast_15.
Local Strategy expand [nabc_16].
Definition nakx_16 := StartupHSRunCut.RCUT.rcut_kx nast_15.
Local Strategy expand [nakx_16].
Definition nal_16_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_16 nakx_16 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_15 ++ STOPS BOTH) 200 (StartupHSRunCut.RCUT.rcut_start nast_15).
Local Strategy expand [nal_16_1].
Lemma naw16_1 : AsanStartupCertNCm.NCM.warm_rcl nal_16_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_16_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_16 nakx_16 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_15 ++ STOPS BOTH) 200 nal_16_1.
Local Strategy expand [nal_16_2].
Lemma naw16_2 : AsanStartupCertNCm.NCM.warm_rcl nal_16_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_16_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_16 nakx_16 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_15 ++ STOPS BOTH) 200 nal_16_2.
Local Strategy expand [nal_16_3].
Lemma naw16_3 : AsanStartupCertNCm.NCM.warm_rcl nal_16_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_16_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_16 nakx_16 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_15 ++ STOPS BOTH) 200 nal_16_3.
Local Strategy expand [nal_16_4].
Lemma naw16_4 : AsanStartupCertNCm.NCM.warm_rcl nal_16_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_16_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_16 nakx_16 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_15 ++ STOPS BOTH) 200 nal_16_4.
Local Strategy expand [nal_16_5].
Lemma naw16_5 : AsanStartupCertNCm.NCM.warm_rcl nal_16_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_16 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_16 nakx_16 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_15 ++ STOPS BOTH) (BF - (200 + (200 + (200 + (200 + (200)))))%nat) nal_16_5.
Local Strategy expand [nafs_16].
Lemma nawf16 : StartupHSMach.HSM.warm_ss nafs_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_16 : list sentry := StartupHSMach.HSM.cl_log nafs_16.
Local Strategy expand [nalg_16].
Lemma nawg16 : StartupHSMach.HSM.warm_list nalg_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_16_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_16_8].
Definition naxc_16_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_16 (StartupHSMach.HSM.win nalg_16 7 8 (length nalg_16)) naxc_16_8.
Local Strategy expand [naxc_16_7].
Lemma nawx16_7 : StartupHSMach.HSM.warm_pair naxc_16_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_16_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_16 (StartupHSMach.HSM.win nalg_16 6 8 (length nalg_16)) naxc_16_7.
Local Strategy expand [naxc_16_6].
Lemma nawx16_6 : StartupHSMach.HSM.warm_pair naxc_16_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_16_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_16 (StartupHSMach.HSM.win nalg_16 5 8 (length nalg_16)) naxc_16_6.
Local Strategy expand [naxc_16_5].
Lemma nawx16_5 : StartupHSMach.HSM.warm_pair naxc_16_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_16_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_16 (StartupHSMach.HSM.win nalg_16 4 8 (length nalg_16)) naxc_16_5.
Local Strategy expand [naxc_16_4].
Lemma nawx16_4 : StartupHSMach.HSM.warm_pair naxc_16_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_16_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_16 (StartupHSMach.HSM.win nalg_16 3 8 (length nalg_16)) naxc_16_4.
Local Strategy expand [naxc_16_3].
Lemma nawx16_3 : StartupHSMach.HSM.warm_pair naxc_16_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_16_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_16 (StartupHSMach.HSM.win nalg_16 2 8 (length nalg_16)) naxc_16_3.
Local Strategy expand [naxc_16_2].
Lemma nawx16_2 : StartupHSMach.HSM.warm_pair naxc_16_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_16_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_16 (StartupHSMach.HSM.win nalg_16 1 8 (length nalg_16)) naxc_16_2.
Local Strategy expand [naxc_16_1].
Lemma nawx16_1 : StartupHSMach.HSM.warm_pair naxc_16_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_16_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_16 (StartupHSMach.HSM.win nalg_16 0 8 (length nalg_16)) naxc_16_1.
Local Strategy expand [naxc_16_0].
Lemma nawx16_0 : StartupHSMach.HSM.warm_pair naxc_16_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE16 : AxSymExec3B.AX2B.mk_stxs nabc_16 nalg_16 AxSymExec3B.AX2B.nt_empty = naxc_16_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_16 nalg_16 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_16 := StartupHSMach.HSM.cl_scan nabc_16 nafs_16 naxc_16_0.
Local Strategy expand [nasc_16].
Lemma naws16 : StartupHSMach.HSM.warm_pair nasc_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_16 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_16)) (fst naxc_16_0).
Local Strategy expand [nagl_16].
Lemma nawl16 : AsanStartupCertN2k.N2K.warm_pt nagl_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_16_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_16 (fst naxc_16_0) nagl_16 (StartupHSMach.HSM.win (s_know nafs_16) 0 4 (length (s_know nafs_16))) (StartupHSMach.HSM.win (fst (fst nasc_16)) 0 4 (length (s_know nafs_16))).
Local Strategy expand [naen_16_0].
Lemma nawe16_0 : StartupHSMach.HSM.warm_list naen_16_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_16_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_16 (fst naxc_16_0) nagl_16 (StartupHSMach.HSM.win (s_know nafs_16) 1 4 (length (s_know nafs_16))) (StartupHSMach.HSM.win (fst (fst nasc_16)) 1 4 (length (s_know nafs_16))).
Local Strategy expand [naen_16_1].
Lemma nawe16_1 : StartupHSMach.HSM.warm_list naen_16_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_16_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_16 (fst naxc_16_0) nagl_16 (StartupHSMach.HSM.win (s_know nafs_16) 2 4 (length (s_know nafs_16))) (StartupHSMach.HSM.win (fst (fst nasc_16)) 2 4 (length (s_know nafs_16))).
Local Strategy expand [naen_16_2].
Lemma nawe16_2 : StartupHSMach.HSM.warm_list naen_16_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_16_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_16 (fst naxc_16_0) nagl_16 (StartupHSMach.HSM.win (s_know nafs_16) 3 4 (length (s_know nafs_16))) (StartupHSMach.HSM.win (fst (fst nasc_16)) 3 4 (length (s_know nafs_16))).
Local Strategy expand [naen_16_3].
Lemma nawe16_3 : StartupHSMach.HSM.warm_list naen_16_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_16 : list kentry := concat [naen_16_0; naen_16_1; naen_16_2; naen_16_3].
Local Strategy expand [naen_16].
Lemma naeE16 : AxSymExec3B.AX2B.entriesG nabc_16 (fst naxc_16_0) nagl_16 (s_know nafs_16) (fst (fst nasc_16)) = naen_16.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_16 (fst naxc_16_0) nagl_16 (s_know nafs_16) (fst (fst nasc_16)) 4 eq_refl). reflexivity. Qed.
Definition nast_16 : acs := StartupHSMach.HSM.cl_mk 394 nast_15 nafs_16 (StartupHSMach.HSM.cl_kn nafs_16 nalg_16 (StartupHSMach.HSM.cl_sp nabc_16 naxc_16_0) naen_16).
Local Strategy expand [nast_16].
Lemma nawa16 : StartupHSMach.HSM.warm_acs nast_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_16 : plan := StartupHSMach.HSM.rest 1 naq_15.
Local Strategy expand [naq_16].
Lemma nagE16 : StartupHSMach.HSM.cl_log nafs_16 = nalg_16.
Proof. exact eq_refl. Qed.
Lemma naxF16 : StartupHSMach.HSM.cl_stx nabc_16 nalg_16 = naxc_16_0.
Proof. exact naxE16. Qed.
Lemma nasE16 : StartupHSMach.HSM.cl_scan nabc_16 nafs_16 naxc_16_0 = nasc_16.
Proof. exact eq_refl. Qed.
Lemma nalE16 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_16)) (fst naxc_16_0) = nagl_16.
Proof. exact eq_refl. Qed.
Lemma naeF16 : StartupHSMach.HSM.cl_en nabc_16 nafs_16 naxc_16_0 (StartupHSMach.HSM.cl_scan nabc_16 nafs_16 naxc_16_0) = naen_16.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE16. rewrite nalE16. exact naeE16. Qed.
Lemma nacc16 : StartupHSRunCut.RCUT.rcut_close 394 nabc_16 nast_15 nafs_16 = Some nast_16.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 394 nabc_16 nast_15 nafs_16). rewrite nagE16. rewrite naxF16. rewrite naeF16. exact eq_refl. Qed.
Lemma nara16 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_16 nakx_16 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_15 ++ STOPS BOTH) (200 + (200 + (200 + (200 + (200)))))%nat (StartupHSRunCut.RCUT.rcut_start nast_15) = nal_16_5.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_16_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_16_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_16_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_16_4; reflexivity|]. unfold nal_16_5; reflexivity. Qed.
Lemma nabk16 : StartupHSRunCut.RCUT.rcut_bc nast_15 = nabc_16.
Proof. unfold nabc_16. reflexivity. Qed.
Lemma nakk16 : StartupHSRunCut.RCUT.rcut_kx nast_15 = nakx_16.
Proof. unfold nakx_16. reflexivity. Qed.
Lemma naqr16 : naq_15 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_15) (AsanStartupCertNCm.NCM.pr_k naq_15).
Proof. vm_cast_no_check (@eq_refl plan naq_15). Qed.
Lemma nafk16 : fresh_ok 394 nast_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq16 : Nat.leb (200 + (200 + (200 + (200 + (200)))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae16 : CK 2983 nast_15 naq_15 = CK 2982 nast_16 naq_16.
Proof. pose proof nacc16 as H0. unfold nafs_16 in H0. refine (eq_trans (f_equal (fun p => CK 2983 nast_15 p) naqr16) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2982 nast_15 (AsanStartupCertNCm.NCM.pr_stops naq_15) (AsanStartupCertNCm.NCM.pr_k naq_15) (200 + (200 + (200 + (200 + (200)))))%nat nabc_16 nakx_16 nal_16_5 nast_16 nabk16 nakk16 nafk16 nalq16 nara16 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_15) with naq_16 in H. exact H. Qed.
Definition nar_17 : cres := CK 2982 nast_16 (StartupHSMach.HSM.cutl HZ 1 naq_16).
Local Strategy expand [nar_17].
Definition nast_17 : acs := StartupHSMach.HSM.hole_st nar_17 nast_16.
Local Strategy expand [nast_17].
Definition naq_17 : plan := StartupHSMach.HSM.rest 1 naq_16.
Local Strategy expand [naq_17].
Lemma napc17 : nar_17 = CErr 4 (PHandoff HZ) nast_17.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_17)). Qed.
Lemma naln17 : StartupHSMach.HSM.lin 1 naq_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae17 : CK 2982 nast_16 naq_16 = CK 2981 nast_17 naq_17.
Proof. pose proof napc17 as H0. unfold nar_17 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2981 2982 None nast_16 naq_16 nast_17 nahz naln17 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_16) with naq_17 in H. exact H. Qed.
Definition nar_18 : cres := CK 2981 nast_17 (StartupHSMach.HSM.cutl HZ 1 naq_17).
Local Strategy expand [nar_18].
Definition nast_18 : acs := StartupHSMach.HSM.hole_st nar_18 nast_17.
Local Strategy expand [nast_18].
Definition naq_18 : plan := StartupHSMach.HSM.rest 1 naq_17.
Local Strategy expand [naq_18].
Lemma napc18 : nar_18 = CErr 4 (PHandoff HZ) nast_18.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_18)). Qed.
Lemma naln18 : StartupHSMach.HSM.lin 1 naq_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae18 : CK 2981 nast_17 naq_17 = CK 2980 nast_18 naq_18.
Proof. pose proof napc18 as H0. unfold nar_18 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2980 2981 None nast_17 naq_17 nast_18 nahz naln18 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_17) with naq_18 in H. exact H. Qed.
Definition nar_19 : cres := CK 2980 nast_18 (StartupHSMach.HSM.cutl HZ 1 naq_18).
Local Strategy expand [nar_19].
Definition nast_19 : acs := StartupHSMach.HSM.hole_st nar_19 nast_18.
Local Strategy expand [nast_19].
Definition naq_19 : plan := StartupHSMach.HSM.rest 1 naq_18.
Local Strategy expand [naq_19].
Lemma napc19 : nar_19 = CErr 4 (PHandoff HZ) nast_19.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_19)). Qed.
Lemma naln19 : StartupHSMach.HSM.lin 1 naq_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae19 : CK 2980 nast_18 naq_18 = CK 2979 nast_19 naq_19.
Proof. pose proof napc19 as H0. unfold nar_19 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2979 2980 None nast_18 naq_18 nast_19 nahz naln19 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_18) with naq_19 in H. exact H. Qed.
Definition nar_20 : cres := CK 2979 nast_19 (StartupHSMach.HSM.cutl HZ 1 naq_19).
Local Strategy expand [nar_20].
Definition nast_20 : acs := StartupHSMach.HSM.hole_st nar_20 nast_19.
Local Strategy expand [nast_20].
Definition naq_20 : plan := StartupHSMach.HSM.rest 1 naq_19.
Local Strategy expand [naq_20].
Lemma napc20 : nar_20 = CErr 4 (PHandoff HZ) nast_20.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_20)). Qed.
Lemma naln20 : StartupHSMach.HSM.lin 1 naq_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae20 : CK 2979 nast_19 naq_19 = CK 2978 nast_20 naq_20.
Proof. pose proof napc20 as H0. unfold nar_20 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2978 2979 None nast_19 naq_19 nast_20 nahz naln20 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_19) with naq_20 in H. exact H. Qed.
Definition nar_21 : cres := CK 2978 nast_20 (StartupHSMach.HSM.cutl HZ 1 naq_20).
Local Strategy expand [nar_21].
Definition nast_21 : acs := StartupHSMach.HSM.hole_st nar_21 nast_20.
Local Strategy expand [nast_21].
Definition naq_21 : plan := StartupHSMach.HSM.rest 1 naq_20.
Local Strategy expand [naq_21].
Lemma napc21 : nar_21 = CErr 4 (PHandoff HZ) nast_21.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_21)). Qed.
Lemma naln21 : StartupHSMach.HSM.lin 1 naq_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae21 : CK 2978 nast_20 naq_20 = CK 2977 nast_21 naq_21.
Proof. pose proof napc21 as H0. unfold nar_21 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2977 2978 None nast_20 naq_20 nast_21 nahz naln21 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_20) with naq_21 in H. exact H. Qed.
Definition nar_22 : cres := CK 2977 nast_21 (StartupHSMach.HSM.cutl HZ 1 naq_21).
Local Strategy expand [nar_22].
Definition nast_22 : acs := StartupHSMach.HSM.hole_st nar_22 nast_21.
Local Strategy expand [nast_22].
Definition naq_22 : plan := StartupHSMach.HSM.rest 1 naq_21.
Local Strategy expand [naq_22].
Lemma napc22 : nar_22 = CErr 4 (PHandoff HZ) nast_22.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_22)). Qed.
Lemma naln22 : StartupHSMach.HSM.lin 1 naq_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae22 : CK 2977 nast_21 naq_21 = CK 2976 nast_22 naq_22.
Proof. pose proof napc22 as H0. unfold nar_22 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2976 2977 None nast_21 naq_21 nast_22 nahz naln22 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_21) with naq_22 in H. exact H. Qed.
Definition nar_23 : cres := CK 2976 nast_22 (StartupHSMach.HSM.cutl HZ 1 naq_22).
Local Strategy expand [nar_23].
Definition nast_23 : acs := StartupHSMach.HSM.hole_st nar_23 nast_22.
Local Strategy expand [nast_23].
Definition naq_23 : plan := StartupHSMach.HSM.rest 1 naq_22.
Local Strategy expand [naq_23].
Lemma napc23 : nar_23 = CErr 4 (PHandoff HZ) nast_23.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_23)). Qed.
Lemma naln23 : StartupHSMach.HSM.lin 1 naq_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae23 : CK 2976 nast_22 naq_22 = CK 2975 nast_23 naq_23.
Proof. pose proof napc23 as H0. unfold nar_23 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2975 2976 None nast_22 naq_22 nast_23 nahz naln23 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_22) with naq_23 in H. exact H. Qed.
Definition nar_24 : cres := CK 2975 nast_23 (StartupHSMach.HSM.cutl HZ 1 naq_23).
Local Strategy expand [nar_24].
Definition nast_24 : acs := StartupHSMach.HSM.hole_st nar_24 nast_23.
Local Strategy expand [nast_24].
Definition naq_24 : plan := StartupHSMach.HSM.rest 1 naq_23.
Local Strategy expand [naq_24].
Lemma napc24 : nar_24 = CErr 4 (PHandoff HZ) nast_24.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_24)). Qed.
Lemma naln24 : StartupHSMach.HSM.lin 1 naq_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae24 : CK 2975 nast_23 naq_23 = CK 2974 nast_24 naq_24.
Proof. pose proof napc24 as H0. unfold nar_24 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2974 2975 None nast_23 naq_23 nast_24 nahz naln24 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_23) with naq_24 in H. exact H. Qed.
Definition nar_25 : cres := CK 2974 nast_24 (StartupHSMach.HSM.cutl HZ 1 naq_24).
Local Strategy expand [nar_25].
Definition nast_25 : acs := StartupHSMach.HSM.hole_st nar_25 nast_24.
Local Strategy expand [nast_25].
Definition naq_25 : plan := StartupHSMach.HSM.rest 1 naq_24.
Local Strategy expand [naq_25].
Lemma napc25 : nar_25 = CErr 4 (PHandoff HZ) nast_25.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_25)). Qed.
Lemma naln25 : StartupHSMach.HSM.lin 1 naq_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae25 : CK 2974 nast_24 naq_24 = CK 2973 nast_25 naq_25.
Proof. pose proof napc25 as H0. unfold nar_25 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2973 2974 None nast_24 naq_24 nast_25 nahz naln25 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_24) with naq_25 in H. exact H. Qed.
Definition nar_26 : cres := CK 2973 nast_25 (StartupHSMach.HSM.cutl HZ 1 naq_25).
Local Strategy expand [nar_26].
Definition nast_26 : acs := StartupHSMach.HSM.hole_st nar_26 nast_25.
Local Strategy expand [nast_26].
Definition naq_26 : plan := StartupHSMach.HSM.rest 1 naq_25.
Local Strategy expand [naq_26].
Lemma napc26 : nar_26 = CErr 4 (PHandoff HZ) nast_26.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_26)). Qed.
Lemma naln26 : StartupHSMach.HSM.lin 1 naq_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae26 : CK 2973 nast_25 naq_25 = CK 2972 nast_26 naq_26.
Proof. pose proof napc26 as H0. unfold nar_26 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2972 2973 None nast_25 naq_25 nast_26 nahz naln26 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_25) with naq_26 in H. exact H. Qed.
Definition nar_27 : cres := CK 2972 nast_26 (StartupHSMach.HSM.cutl HZ 1 naq_26).
Local Strategy expand [nar_27].
Definition nast_27 : acs := StartupHSMach.HSM.hole_st nar_27 nast_26.
Local Strategy expand [nast_27].
Definition naq_27 : plan := StartupHSMach.HSM.rest 1 naq_26.
Local Strategy expand [naq_27].
Lemma napc27 : nar_27 = CErr 4 (PHandoff HZ) nast_27.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_27)). Qed.
Lemma naln27 : StartupHSMach.HSM.lin 1 naq_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae27 : CK 2972 nast_26 naq_26 = CK 2971 nast_27 naq_27.
Proof. pose proof napc27 as H0. unfold nar_27 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2971 2972 None nast_26 naq_26 nast_27 nahz naln27 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_26) with naq_27 in H. exact H. Qed.
Definition nar_28 : cres := CK 2971 nast_27 (StartupHSMach.HSM.cutl HZ 1 naq_27).
Local Strategy expand [nar_28].
Definition nast_28 : acs := StartupHSMach.HSM.hole_st nar_28 nast_27.
Local Strategy expand [nast_28].
Definition naq_28 : plan := StartupHSMach.HSM.rest 1 naq_27.
Local Strategy expand [naq_28].
Lemma napc28 : nar_28 = CErr 4 (PHandoff HZ) nast_28.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_28)). Qed.
Lemma naln28 : StartupHSMach.HSM.lin 1 naq_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae28 : CK 2971 nast_27 naq_27 = CK 2970 nast_28 naq_28.
Proof. pose proof napc28 as H0. unfold nar_28 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2970 2971 None nast_27 naq_27 nast_28 nahz naln28 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_27) with naq_28 in H. exact H. Qed.
Definition nar_29 : cres := CK 2970 nast_28 (StartupHSMach.HSM.cutl HZ 1 naq_28).
Local Strategy expand [nar_29].
Definition nast_29 : acs := StartupHSMach.HSM.hole_st nar_29 nast_28.
Local Strategy expand [nast_29].
Definition naq_29 : plan := StartupHSMach.HSM.rest 1 naq_28.
Local Strategy expand [naq_29].
Lemma napc29 : nar_29 = CErr 4 (PHandoff HZ) nast_29.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_29)). Qed.
Lemma naln29 : StartupHSMach.HSM.lin 1 naq_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae29 : CK 2970 nast_28 naq_28 = CK 2969 nast_29 naq_29.
Proof. pose proof napc29 as H0. unfold nar_29 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2969 2970 None nast_28 naq_28 nast_29 nahz naln29 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_28) with naq_29 in H. exact H. Qed.
Definition nar_30 : cres := CK 2969 nast_29 (StartupHSMach.HSM.cutl HZ 1 naq_29).
Local Strategy expand [nar_30].
Definition nast_30 : acs := StartupHSMach.HSM.hole_st nar_30 nast_29.
Local Strategy expand [nast_30].
Definition naq_30 : plan := StartupHSMach.HSM.rest 1 naq_29.
Local Strategy expand [naq_30].
Lemma napc30 : nar_30 = CErr 4 (PHandoff HZ) nast_30.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_30)). Qed.
Lemma naln30 : StartupHSMach.HSM.lin 1 naq_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae30 : CK 2969 nast_29 naq_29 = CK 2968 nast_30 naq_30.
Proof. pose proof napc30 as H0. unfold nar_30 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2968 2969 None nast_29 naq_29 nast_30 nahz naln30 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_29) with naq_30 in H. exact H. Qed.
Definition nar_31 : cres := CK 2968 nast_30 (StartupHSMach.HSM.cutl HZ 1 naq_30).
Local Strategy expand [nar_31].
Definition nast_31 : acs := StartupHSMach.HSM.hole_st nar_31 nast_30.
Local Strategy expand [nast_31].
Definition naq_31 : plan := StartupHSMach.HSM.rest 1 naq_30.
Local Strategy expand [naq_31].
Lemma napc31 : nar_31 = CErr 4 (PHandoff HZ) nast_31.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_31)). Qed.
Lemma naln31 : StartupHSMach.HSM.lin 1 naq_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae31 : CK 2968 nast_30 naq_30 = CK 2967 nast_31 naq_31.
Proof. pose proof napc31 as H0. unfold nar_31 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2967 2968 None nast_30 naq_30 nast_31 nahz naln31 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_30) with naq_31 in H. exact H. Qed.
Definition nar_32 : cres := CK 2967 nast_31 (StartupHSMach.HSM.cutl HZ 1 naq_31).
Local Strategy expand [nar_32].
Definition nast_32 : acs := StartupHSMach.HSM.hole_st nar_32 nast_31.
Local Strategy expand [nast_32].
Definition naq_32 : plan := StartupHSMach.HSM.rest 1 naq_31.
Local Strategy expand [naq_32].
Lemma napc32 : nar_32 = CErr 4 (PHandoff HZ) nast_32.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_32)). Qed.
Lemma naln32 : StartupHSMach.HSM.lin 1 naq_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae32 : CK 2967 nast_31 naq_31 = CK 2966 nast_32 naq_32.
Proof. pose proof napc32 as H0. unfold nar_32 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2966 2967 None nast_31 naq_31 nast_32 nahz naln32 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_31) with naq_32 in H. exact H. Qed.
Definition nar_33 : cres := CK 2966 nast_32 (StartupHSMach.HSM.cutl HZ 1 naq_32).
Local Strategy expand [nar_33].
Definition nast_33 : acs := StartupHSMach.HSM.hole_st nar_33 nast_32.
Local Strategy expand [nast_33].
Definition naq_33 : plan := StartupHSMach.HSM.rest 1 naq_32.
Local Strategy expand [naq_33].
Lemma napc33 : nar_33 = CErr 4 (PHandoff HZ) nast_33.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_33)). Qed.
Lemma naln33 : StartupHSMach.HSM.lin 1 naq_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae33 : CK 2966 nast_32 naq_32 = CK 2965 nast_33 naq_33.
Proof. pose proof napc33 as H0. unfold nar_33 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2965 2966 None nast_32 naq_32 nast_33 nahz naln33 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_32) with naq_33 in H. exact H. Qed.
Definition nar_34 : cres := CK 2965 nast_33 (StartupHSMach.HSM.cutl HZ 1 naq_33).
Local Strategy expand [nar_34].
Definition nast_34 : acs := StartupHSMach.HSM.hole_st nar_34 nast_33.
Local Strategy expand [nast_34].
Definition naq_34 : plan := StartupHSMach.HSM.rest 1 naq_33.
Local Strategy expand [naq_34].
Lemma napc34 : nar_34 = CErr 4 (PHandoff HZ) nast_34.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_34)). Qed.
Lemma naln34 : StartupHSMach.HSM.lin 1 naq_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae34 : CK 2965 nast_33 naq_33 = CK 2964 nast_34 naq_34.
Proof. pose proof napc34 as H0. unfold nar_34 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2964 2965 None nast_33 naq_33 nast_34 nahz naln34 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_33) with naq_34 in H. exact H. Qed.
Definition nar_35 : cres := CK 2964 nast_34 (StartupHSMach.HSM.cutl HZ 1 naq_34).
Local Strategy expand [nar_35].
Definition nast_35 : acs := StartupHSMach.HSM.hole_st nar_35 nast_34.
Local Strategy expand [nast_35].
Definition naq_35 : plan := StartupHSMach.HSM.rest 1 naq_34.
Local Strategy expand [naq_35].
Lemma napc35 : nar_35 = CErr 4 (PHandoff HZ) nast_35.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_35)). Qed.
Lemma naln35 : StartupHSMach.HSM.lin 1 naq_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae35 : CK 2964 nast_34 naq_34 = CK 2963 nast_35 naq_35.
Proof. pose proof napc35 as H0. unfold nar_35 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2963 2964 None nast_34 naq_34 nast_35 nahz naln35 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_34) with naq_35 in H. exact H. Qed.
Definition nar_36 : cres := CK 2963 nast_35 (StartupHSMach.HSM.cutl HZ 1 naq_35).
Local Strategy expand [nar_36].
Definition nast_36 : acs := StartupHSMach.HSM.hole_st nar_36 nast_35.
Local Strategy expand [nast_36].
Definition naq_36 : plan := StartupHSMach.HSM.rest 1 naq_35.
Local Strategy expand [naq_36].
Lemma napc36 : nar_36 = CErr 4 (PHandoff HZ) nast_36.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_36)). Qed.
Lemma naln36 : StartupHSMach.HSM.lin 1 naq_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae36 : CK 2963 nast_35 naq_35 = CK 2962 nast_36 naq_36.
Proof. pose proof napc36 as H0. unfold nar_36 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2962 2963 None nast_35 naq_35 nast_36 nahz naln36 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_35) with naq_36 in H. exact H. Qed.
Definition nar_37 : cres := CK 2962 nast_36 (StartupHSMach.HSM.cutl HZ 1 naq_36).
Local Strategy expand [nar_37].
Definition nast_37 : acs := StartupHSMach.HSM.hole_st nar_37 nast_36.
Local Strategy expand [nast_37].
Definition naq_37 : plan := StartupHSMach.HSM.rest 1 naq_36.
Local Strategy expand [naq_37].
Lemma napc37 : nar_37 = CErr 4 (PHandoff HZ) nast_37.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_37)). Qed.
Lemma naln37 : StartupHSMach.HSM.lin 1 naq_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae37 : CK 2962 nast_36 naq_36 = CK 2961 nast_37 naq_37.
Proof. pose proof napc37 as H0. unfold nar_37 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2961 2962 None nast_36 naq_36 nast_37 nahz naln37 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_36) with naq_37 in H. exact H. Qed.
Definition nar_38 : cres := CK 2961 nast_37 (StartupHSMach.HSM.cutl HZ 1 naq_37).
Local Strategy expand [nar_38].
Definition nast_38 : acs := StartupHSMach.HSM.hole_st nar_38 nast_37.
Local Strategy expand [nast_38].
Definition naq_38 : plan := StartupHSMach.HSM.rest 1 naq_37.
Local Strategy expand [naq_38].
Lemma napc38 : nar_38 = CErr 4 (PHandoff HZ) nast_38.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_38)). Qed.
Lemma naln38 : StartupHSMach.HSM.lin 1 naq_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae38 : CK 2961 nast_37 naq_37 = CK 2960 nast_38 naq_38.
Proof. pose proof napc38 as H0. unfold nar_38 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2960 2961 None nast_37 naq_37 nast_38 nahz naln38 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_37) with naq_38 in H. exact H. Qed.
Definition nar_39 : cres := CK 2960 nast_38 (StartupHSMach.HSM.cutl HZ 1 naq_38).
Local Strategy expand [nar_39].
Definition nast_39 : acs := StartupHSMach.HSM.hole_st nar_39 nast_38.
Local Strategy expand [nast_39].
Definition naq_39 : plan := StartupHSMach.HSM.rest 1 naq_38.
Local Strategy expand [naq_39].
Lemma napc39 : nar_39 = CErr 4 (PHandoff HZ) nast_39.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_39)). Qed.
Lemma naln39 : StartupHSMach.HSM.lin 1 naq_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae39 : CK 2960 nast_38 naq_38 = CK 2959 nast_39 naq_39.
Proof. pose proof napc39 as H0. unfold nar_39 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2959 2960 None nast_38 naq_38 nast_39 nahz naln39 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_38) with naq_39 in H. exact H. Qed.
Definition nar_40 : cres := CK 2959 nast_39 (StartupHSMach.HSM.cutl HZ 1 naq_39).
Local Strategy expand [nar_40].
Definition nast_40 : acs := StartupHSMach.HSM.hole_st nar_40 nast_39.
Local Strategy expand [nast_40].
Definition naq_40 : plan := StartupHSMach.HSM.rest 1 naq_39.
Local Strategy expand [naq_40].
Lemma napc40 : nar_40 = CErr 4 (PHandoff HZ) nast_40.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_40)). Qed.
Lemma naln40 : StartupHSMach.HSM.lin 1 naq_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae40 : CK 2959 nast_39 naq_39 = CK 2958 nast_40 naq_40.
Proof. pose proof napc40 as H0. unfold nar_40 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2958 2959 None nast_39 naq_39 nast_40 nahz naln40 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_39) with naq_40 in H. exact H. Qed.
Definition nar_41 : cres := CK 2958 nast_40 (StartupHSMach.HSM.cutl HZ 1 naq_40).
Local Strategy expand [nar_41].
Definition nast_41 : acs := StartupHSMach.HSM.hole_st nar_41 nast_40.
Local Strategy expand [nast_41].
Definition naq_41 : plan := StartupHSMach.HSM.rest 1 naq_40.
Local Strategy expand [naq_41].
Lemma napc41 : nar_41 = CErr 4 (PHandoff HZ) nast_41.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_41)). Qed.
Lemma naln41 : StartupHSMach.HSM.lin 1 naq_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae41 : CK 2958 nast_40 naq_40 = CK 2957 nast_41 naq_41.
Proof. pose proof napc41 as H0. unfold nar_41 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2957 2958 None nast_40 naq_40 nast_41 nahz naln41 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_40) with naq_41 in H. exact H. Qed.
Definition nar_42 : cres := CK 2957 nast_41 (StartupHSMach.HSM.cutl HZ 1 naq_41).
Local Strategy expand [nar_42].
Definition nast_42 : acs := StartupHSMach.HSM.hole_st nar_42 nast_41.
Local Strategy expand [nast_42].
Definition naq_42 : plan := StartupHSMach.HSM.rest 1 naq_41.
Local Strategy expand [naq_42].
Lemma napc42 : nar_42 = CErr 4 (PHandoff HZ) nast_42.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_42)). Qed.
Lemma naln42 : StartupHSMach.HSM.lin 1 naq_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae42 : CK 2957 nast_41 naq_41 = CK 2956 nast_42 naq_42.
Proof. pose proof napc42 as H0. unfold nar_42 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2956 2957 None nast_41 naq_41 nast_42 nahz naln42 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_41) with naq_42 in H. exact H. Qed.
Definition nar_43 : cres := CK 2956 nast_42 (StartupHSMach.HSM.cutl HZ 1 naq_42).
Local Strategy expand [nar_43].
Definition nast_43 : acs := StartupHSMach.HSM.hole_st nar_43 nast_42.
Local Strategy expand [nast_43].
Definition naq_43 : plan := StartupHSMach.HSM.rest 1 naq_42.
Local Strategy expand [naq_43].
Lemma napc43 : nar_43 = CErr 4 (PHandoff HZ) nast_43.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_43)). Qed.
Lemma naln43 : StartupHSMach.HSM.lin 1 naq_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae43 : CK 2956 nast_42 naq_42 = CK 2955 nast_43 naq_43.
Proof. pose proof napc43 as H0. unfold nar_43 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2955 2956 None nast_42 naq_42 nast_43 nahz naln43 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_42) with naq_43 in H. exact H. Qed.
Definition nar_44 : cres := CK 2955 nast_43 (StartupHSMach.HSM.cutl HZ 1 naq_43).
Local Strategy expand [nar_44].
Definition nast_44 : acs := StartupHSMach.HSM.hole_st nar_44 nast_43.
Local Strategy expand [nast_44].
Definition naq_44 : plan := StartupHSMach.HSM.rest 1 naq_43.
Local Strategy expand [naq_44].
Lemma napc44 : nar_44 = CErr 4 (PHandoff HZ) nast_44.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_44)). Qed.
Lemma naln44 : StartupHSMach.HSM.lin 1 naq_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae44 : CK 2955 nast_43 naq_43 = CK 2954 nast_44 naq_44.
Proof. pose proof napc44 as H0. unfold nar_44 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2954 2955 None nast_43 naq_43 nast_44 nahz naln44 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_43) with naq_44 in H. exact H. Qed.
Definition nar_45 : cres := CK 2954 nast_44 (StartupHSMach.HSM.cutl HZ 1 naq_44).
Local Strategy expand [nar_45].
Definition nast_45 : acs := StartupHSMach.HSM.hole_st nar_45 nast_44.
Local Strategy expand [nast_45].
Definition naq_45 : plan := StartupHSMach.HSM.rest 1 naq_44.
Local Strategy expand [naq_45].
Lemma napc45 : nar_45 = CErr 4 (PHandoff HZ) nast_45.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_45)). Qed.
Lemma naln45 : StartupHSMach.HSM.lin 1 naq_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae45 : CK 2954 nast_44 naq_44 = CK 2953 nast_45 naq_45.
Proof. pose proof napc45 as H0. unfold nar_45 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2953 2954 None nast_44 naq_44 nast_45 nahz naln45 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_44) with naq_45 in H. exact H. Qed.
Definition nar_46 : cres := CK 2953 nast_45 (StartupHSMach.HSM.cutl HZ 1 naq_45).
Local Strategy expand [nar_46].
Definition nast_46 : acs := StartupHSMach.HSM.hole_st nar_46 nast_45.
Local Strategy expand [nast_46].
Definition naq_46 : plan := StartupHSMach.HSM.rest 1 naq_45.
Local Strategy expand [naq_46].
Lemma napc46 : nar_46 = CErr 4 (PHandoff HZ) nast_46.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_46)). Qed.
Lemma naln46 : StartupHSMach.HSM.lin 1 naq_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae46 : CK 2953 nast_45 naq_45 = CK 2952 nast_46 naq_46.
Proof. pose proof napc46 as H0. unfold nar_46 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2952 2953 None nast_45 naq_45 nast_46 nahz naln46 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_45) with naq_46 in H. exact H. Qed.
Definition nar_47 : cres := CK 2952 nast_46 (StartupHSMach.HSM.cutl HZ 1 naq_46).
Local Strategy expand [nar_47].
Definition nast_47 : acs := StartupHSMach.HSM.hole_st nar_47 nast_46.
Local Strategy expand [nast_47].
Definition naq_47 : plan := StartupHSMach.HSM.rest 1 naq_46.
Local Strategy expand [naq_47].
Lemma napc47 : nar_47 = CErr 4 (PHandoff HZ) nast_47.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_47)). Qed.
Lemma naln47 : StartupHSMach.HSM.lin 1 naq_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae47 : CK 2952 nast_46 naq_46 = CK 2951 nast_47 naq_47.
Proof. pose proof napc47 as H0. unfold nar_47 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2951 2952 None nast_46 naq_46 nast_47 nahz naln47 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_46) with naq_47 in H. exact H. Qed.
Definition nar_48 : cres := CK 2951 nast_47 (StartupHSMach.HSM.cutl HZ 1 naq_47).
Local Strategy expand [nar_48].
Definition nast_48 : acs := StartupHSMach.HSM.hole_st nar_48 nast_47.
Local Strategy expand [nast_48].
Definition naq_48 : plan := StartupHSMach.HSM.rest 1 naq_47.
Local Strategy expand [naq_48].
Lemma napc48 : nar_48 = CErr 4 (PHandoff HZ) nast_48.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_48)). Qed.
Lemma naln48 : StartupHSMach.HSM.lin 1 naq_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae48 : CK 2951 nast_47 naq_47 = CK 2950 nast_48 naq_48.
Proof. pose proof napc48 as H0. unfold nar_48 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2950 2951 None nast_47 naq_47 nast_48 nahz naln48 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_47) with naq_48 in H. exact H. Qed.
Definition nar_49 : cres := CK 2950 nast_48 (StartupHSMach.HSM.cutl HZ 1 naq_48).
Local Strategy expand [nar_49].
Definition nast_49 : acs := StartupHSMach.HSM.hole_st nar_49 nast_48.
Local Strategy expand [nast_49].
Definition naq_49 : plan := StartupHSMach.HSM.rest 1 naq_48.
Local Strategy expand [naq_49].
Lemma napc49 : nar_49 = CErr 4 (PHandoff HZ) nast_49.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_49)). Qed.
Lemma naln49 : StartupHSMach.HSM.lin 1 naq_48 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae49 : CK 2950 nast_48 naq_48 = CK 2949 nast_49 naq_49.
Proof. pose proof napc49 as H0. unfold nar_49 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2949 2950 None nast_48 naq_48 nast_49 nahz naln49 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_48) with naq_49 in H. exact H. Qed.
Definition nar_50 : cres := CK 2949 nast_49 (StartupHSMach.HSM.cutl HZ 1 naq_49).
Local Strategy expand [nar_50].
Definition nast_50 : acs := StartupHSMach.HSM.hole_st nar_50 nast_49.
Local Strategy expand [nast_50].
Definition naq_50 : plan := StartupHSMach.HSM.rest 1 naq_49.
Local Strategy expand [naq_50].
Lemma napc50 : nar_50 = CErr 4 (PHandoff HZ) nast_50.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_50)). Qed.
Lemma naln50 : StartupHSMach.HSM.lin 1 naq_49 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae50 : CK 2949 nast_49 naq_49 = CK 2948 nast_50 naq_50.
Proof. pose proof napc50 as H0. unfold nar_50 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2948 2949 None nast_49 naq_49 nast_50 nahz naln50 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_49) with naq_50 in H. exact H. Qed.
Definition nar_51 : cres := CK 2948 nast_50 (StartupHSMach.HSM.cutl HZ 1 naq_50).
Local Strategy expand [nar_51].
Definition nast_51 : acs := StartupHSMach.HSM.hole_st nar_51 nast_50.
Local Strategy expand [nast_51].
Definition naq_51 : plan := StartupHSMach.HSM.rest 1 naq_50.
Local Strategy expand [naq_51].
Lemma napc51 : nar_51 = CErr 4 (PHandoff HZ) nast_51.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_51)). Qed.
Lemma naln51 : StartupHSMach.HSM.lin 1 naq_50 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae51 : CK 2948 nast_50 naq_50 = CK 2947 nast_51 naq_51.
Proof. pose proof napc51 as H0. unfold nar_51 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2947 2948 None nast_50 naq_50 nast_51 nahz naln51 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_50) with naq_51 in H. exact H. Qed.
Definition nar_52 : cres := CK 2947 nast_51 (StartupHSMach.HSM.cutl HZ 1 naq_51).
Local Strategy expand [nar_52].
Definition nast_52 : acs := StartupHSMach.HSM.hole_st nar_52 nast_51.
Local Strategy expand [nast_52].
Definition naq_52 : plan := StartupHSMach.HSM.rest 1 naq_51.
Local Strategy expand [naq_52].
Lemma napc52 : nar_52 = CErr 4 (PHandoff HZ) nast_52.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_52)). Qed.
Lemma naln52 : StartupHSMach.HSM.lin 1 naq_51 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae52 : CK 2947 nast_51 naq_51 = CK 2946 nast_52 naq_52.
Proof. pose proof napc52 as H0. unfold nar_52 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2946 2947 None nast_51 naq_51 nast_52 nahz naln52 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_51) with naq_52 in H. exact H. Qed.
Definition nar_53 : cres := CK 2946 nast_52 (StartupHSMach.HSM.cutl HZ 1 naq_52).
Local Strategy expand [nar_53].
Definition nast_53 : acs := StartupHSMach.HSM.hole_st nar_53 nast_52.
Local Strategy expand [nast_53].
Definition naq_53 : plan := StartupHSMach.HSM.rest 1 naq_52.
Local Strategy expand [naq_53].
Lemma napc53 : nar_53 = CErr 4 (PHandoff HZ) nast_53.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_53)). Qed.
Lemma naln53 : StartupHSMach.HSM.lin 1 naq_52 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae53 : CK 2946 nast_52 naq_52 = CK 2945 nast_53 naq_53.
Proof. pose proof napc53 as H0. unfold nar_53 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2945 2946 None nast_52 naq_52 nast_53 nahz naln53 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_52) with naq_53 in H. exact H. Qed.
Definition nar_54 : cres := CK 2945 nast_53 (StartupHSMach.HSM.cutl HZ 1 naq_53).
Local Strategy expand [nar_54].
Definition nast_54 : acs := StartupHSMach.HSM.hole_st nar_54 nast_53.
Local Strategy expand [nast_54].
Definition naq_54 : plan := StartupHSMach.HSM.rest 1 naq_53.
Local Strategy expand [naq_54].
Lemma napc54 : nar_54 = CErr 4 (PHandoff HZ) nast_54.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_54)). Qed.
Lemma naln54 : StartupHSMach.HSM.lin 1 naq_53 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae54 : CK 2945 nast_53 naq_53 = CK 2944 nast_54 naq_54.
Proof. pose proof napc54 as H0. unfold nar_54 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2944 2945 None nast_53 naq_53 nast_54 nahz naln54 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_53) with naq_54 in H. exact H. Qed.
Definition nar_55 : cres := CK 2944 nast_54 (StartupHSMach.HSM.cutl HZ 1 naq_54).
Local Strategy expand [nar_55].
Definition nast_55 : acs := StartupHSMach.HSM.hole_st nar_55 nast_54.
Local Strategy expand [nast_55].
Definition naq_55 : plan := StartupHSMach.HSM.rest 1 naq_54.
Local Strategy expand [naq_55].
Lemma napc55 : nar_55 = CErr 4 (PHandoff HZ) nast_55.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_55)). Qed.
Lemma naln55 : StartupHSMach.HSM.lin 1 naq_54 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae55 : CK 2944 nast_54 naq_54 = CK 2943 nast_55 naq_55.
Proof. pose proof napc55 as H0. unfold nar_55 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2943 2944 None nast_54 naq_54 nast_55 nahz naln55 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_54) with naq_55 in H. exact H. Qed.
Definition nar_56 : cres := CK 2943 nast_55 (StartupHSMach.HSM.cutl HZ 1 naq_55).
Local Strategy expand [nar_56].
Definition nast_56 : acs := StartupHSMach.HSM.hole_st nar_56 nast_55.
Local Strategy expand [nast_56].
Definition naq_56 : plan := StartupHSMach.HSM.rest 1 naq_55.
Local Strategy expand [naq_56].
Lemma napc56 : nar_56 = CErr 4 (PHandoff HZ) nast_56.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_56)). Qed.
Lemma naln56 : StartupHSMach.HSM.lin 1 naq_55 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae56 : CK 2943 nast_55 naq_55 = CK 2942 nast_56 naq_56.
Proof. pose proof napc56 as H0. unfold nar_56 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2942 2943 None nast_55 naq_55 nast_56 nahz naln56 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_55) with naq_56 in H. exact H. Qed.
Definition nar_57 : cres := CK 2942 nast_56 (StartupHSMach.HSM.cutl HZ 1 naq_56).
Local Strategy expand [nar_57].
Definition nast_57 : acs := StartupHSMach.HSM.hole_st nar_57 nast_56.
Local Strategy expand [nast_57].
Definition naq_57 : plan := StartupHSMach.HSM.rest 1 naq_56.
Local Strategy expand [naq_57].
Lemma napc57 : nar_57 = CErr 4 (PHandoff HZ) nast_57.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_57)). Qed.
Lemma naln57 : StartupHSMach.HSM.lin 1 naq_56 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae57 : CK 2942 nast_56 naq_56 = CK 2941 nast_57 naq_57.
Proof. pose proof napc57 as H0. unfold nar_57 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2941 2942 None nast_56 naq_56 nast_57 nahz naln57 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_56) with naq_57 in H. exact H. Qed.
Definition nar_58 : cres := CK 2941 nast_57 (StartupHSMach.HSM.cutl HZ 1 naq_57).
Local Strategy expand [nar_58].
Definition nast_58 : acs := StartupHSMach.HSM.hole_st nar_58 nast_57.
Local Strategy expand [nast_58].
Definition naq_58 : plan := StartupHSMach.HSM.rest 1 naq_57.
Local Strategy expand [naq_58].
Lemma napc58 : nar_58 = CErr 4 (PHandoff HZ) nast_58.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_58)). Qed.
Lemma naln58 : StartupHSMach.HSM.lin 1 naq_57 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae58 : CK 2941 nast_57 naq_57 = CK 2940 nast_58 naq_58.
Proof. pose proof napc58 as H0. unfold nar_58 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2940 2941 None nast_57 naq_57 nast_58 nahz naln58 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_57) with naq_58 in H. exact H. Qed.
Definition nar_59 : cres := CK 2940 nast_58 (StartupHSMach.HSM.cutl HZ 1 naq_58).
Local Strategy expand [nar_59].
Definition nast_59 : acs := StartupHSMach.HSM.hole_st nar_59 nast_58.
Local Strategy expand [nast_59].
Definition naq_59 : plan := StartupHSMach.HSM.rest 1 naq_58.
Local Strategy expand [naq_59].
Lemma napc59 : nar_59 = CErr 4 (PHandoff HZ) nast_59.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_59)). Qed.
Lemma naln59 : StartupHSMach.HSM.lin 1 naq_58 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae59 : CK 2940 nast_58 naq_58 = CK 2939 nast_59 naq_59.
Proof. pose proof napc59 as H0. unfold nar_59 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2939 2940 None nast_58 naq_58 nast_59 nahz naln59 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_58) with naq_59 in H. exact H. Qed.
Definition nar_60 : cres := CK 2939 nast_59 (StartupHSMach.HSM.cutl HZ 1 naq_59).
Local Strategy expand [nar_60].
Definition nast_60 : acs := StartupHSMach.HSM.hole_st nar_60 nast_59.
Local Strategy expand [nast_60].
Definition naq_60 : plan := StartupHSMach.HSM.rest 1 naq_59.
Local Strategy expand [naq_60].
Lemma napc60 : nar_60 = CErr 4 (PHandoff HZ) nast_60.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_60)). Qed.
Lemma naln60 : StartupHSMach.HSM.lin 1 naq_59 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae60 : CK 2939 nast_59 naq_59 = CK 2938 nast_60 naq_60.
Proof. pose proof napc60 as H0. unfold nar_60 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2938 2939 None nast_59 naq_59 nast_60 nahz naln60 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_59) with naq_60 in H. exact H. Qed.
Definition nar_61 : cres := CK 2938 nast_60 (StartupHSMach.HSM.cutl HZ 1 naq_60).
Local Strategy expand [nar_61].
Definition nast_61 : acs := StartupHSMach.HSM.hole_st nar_61 nast_60.
Local Strategy expand [nast_61].
Definition naq_61 : plan := StartupHSMach.HSM.rest 1 naq_60.
Local Strategy expand [naq_61].
Lemma napc61 : nar_61 = CErr 4 (PHandoff HZ) nast_61.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_61)). Qed.
Lemma naln61 : StartupHSMach.HSM.lin 1 naq_60 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae61 : CK 2938 nast_60 naq_60 = CK 2937 nast_61 naq_61.
Proof. pose proof napc61 as H0. unfold nar_61 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2937 2938 None nast_60 naq_60 nast_61 nahz naln61 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_60) with naq_61 in H. exact H. Qed.
Definition nar_62 : cres := CK 2937 nast_61 (StartupHSMach.HSM.cutl HZ 1 naq_61).
Local Strategy expand [nar_62].
Definition nast_62 : acs := StartupHSMach.HSM.hole_st nar_62 nast_61.
Local Strategy expand [nast_62].
Definition naq_62 : plan := StartupHSMach.HSM.rest 1 naq_61.
Local Strategy expand [naq_62].
Lemma napc62 : nar_62 = CErr 4 (PHandoff HZ) nast_62.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_62)). Qed.
Lemma naln62 : StartupHSMach.HSM.lin 1 naq_61 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae62 : CK 2937 nast_61 naq_61 = CK 2936 nast_62 naq_62.
Proof. pose proof napc62 as H0. unfold nar_62 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2936 2937 None nast_61 naq_61 nast_62 nahz naln62 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_61) with naq_62 in H. exact H. Qed.
Definition nar_63 : cres := CK 2936 nast_62 (StartupHSMach.HSM.cutl HZ 1 naq_62).
Local Strategy expand [nar_63].
Definition nast_63 : acs := StartupHSMach.HSM.hole_st nar_63 nast_62.
Local Strategy expand [nast_63].
Definition naq_63 : plan := StartupHSMach.HSM.rest 1 naq_62.
Local Strategy expand [naq_63].
Lemma napc63 : nar_63 = CErr 4 (PHandoff HZ) nast_63.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_63)). Qed.
Lemma naln63 : StartupHSMach.HSM.lin 1 naq_62 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae63 : CK 2936 nast_62 naq_62 = CK 2935 nast_63 naq_63.
Proof. pose proof napc63 as H0. unfold nar_63 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2935 2936 None nast_62 naq_62 nast_63 nahz naln63 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_62) with naq_63 in H. exact H. Qed.
Definition nar_64 : cres := CK 2935 nast_63 (StartupHSMach.HSM.cutl HZ 1 naq_63).
Local Strategy expand [nar_64].
Definition nast_64 : acs := StartupHSMach.HSM.hole_st nar_64 nast_63.
Local Strategy expand [nast_64].
Definition naq_64 : plan := StartupHSMach.HSM.rest 1 naq_63.
Local Strategy expand [naq_64].
Lemma napc64 : nar_64 = CErr 4 (PHandoff HZ) nast_64.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_64)). Qed.
Lemma naln64 : StartupHSMach.HSM.lin 1 naq_63 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae64 : CK 2935 nast_63 naq_63 = CK 2934 nast_64 naq_64.
Proof. pose proof napc64 as H0. unfold nar_64 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2934 2935 None nast_63 naq_63 nast_64 nahz naln64 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_63) with naq_64 in H. exact H. Qed.
Lemma nahq1 : naq_64 = PHandoff (StartupHSMach.HSM.leaf_h naq_64).
Proof. vm_cast_no_check (@eq_refl plan naq_64). Qed.
Definition nach_1 : acs := StartupHSMach.HSM.opt_st (HSr (StartupHSMach.HSM.leaf_h naq_64)) nast_64.
Local Strategy expand [nach_1].
Lemma nahh1 : HSr (StartupHSMach.HSM.leaf_h naq_64) = Some nach_1.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some nach_1)). Qed.
Lemma nahp1 : StartupHSMach.HSM.ent_pre nast_64 (Some nach_1) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_0 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 0 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_1 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 1 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_2 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 2 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_3 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 3 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_4 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 4 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_5 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 5 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_6 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 6 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_7 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 7 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_8 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 8 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_9 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 9 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_10 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 10 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_11 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 11 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_12 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 12 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_13 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 13 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_14 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 14 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_15 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 15 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naha1 : forallb (fun b => b) (map (fun i => StartupHSMach.HSM.ent_win nast_64 (Some nach_1) i 16) (seq 0 16)) = true.
Proof. cbn [seq map forallb]. rewrite nahw1_0, nahw1_1, nahw1_2, nahw1_3, nahw1_4, nahw1_5, nahw1_6, nahw1_7, nahw1_8, nahw1_9, nahw1_10, nahw1_11, nahw1_12, nahw1_13, nahw1_14, nahw1_15. reflexivity. Qed.
Lemma nalf1 : CK 2934 nast_64 naq_64 = COk (AsanStartupCertNCm.NCM.lf_sh naq_64).
Proof. refine (eq_trans (f_equal (fun p => CK 2934 nast_64 p) nahq1) _). refine (eq_trans (AsanStartupCertN2k.N2K.leaf_ok ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2933 nast_64 (StartupHSMach.HSM.leaf_h naq_64) nach_1 16 eq_refl nahh1 nahp1 naha1) _). vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh naq_64))). Qed.
Definition nar_65 : cres := CK 2993 nabb_2 (StartupHSMach.HSM.cutl HZ 1 nabkb_2).
Local Strategy expand [nar_65].
Definition nast_65 : acs := StartupHSMach.HSM.hole_st nar_65 nabb_2.
Local Strategy expand [nast_65].
Definition naq_65 : plan := StartupHSMach.HSM.rest 1 nabkb_2.
Local Strategy expand [naq_65].
Lemma napc65 : nar_65 = CErr 4 (PHandoff HZ) nast_65.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_65)). Qed.
Lemma naln65 : StartupHSMach.HSM.lin 1 nabkb_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae65 : CK 2993 nabb_2 nabkb_2 = CK 2992 nast_65 naq_65.
Proof. pose proof napc65 as H0. unfold nar_65 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2992 2993 None nabb_2 nabkb_2 nast_65 nahz naln65 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 nabkb_2) with naq_65 in H. exact H. Qed.
Definition nar_66 : cres := CK 2992 nast_65 (StartupHSMach.HSM.cutl HZ 1 naq_65).
Local Strategy expand [nar_66].
Definition nast_66 : acs := StartupHSMach.HSM.hole_st nar_66 nast_65.
Local Strategy expand [nast_66].
Definition naq_66 : plan := StartupHSMach.HSM.rest 1 naq_65.
Local Strategy expand [naq_66].
Lemma napc66 : nar_66 = CErr 4 (PHandoff HZ) nast_66.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_66)). Qed.
Lemma naln66 : StartupHSMach.HSM.lin 1 naq_65 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae66 : CK 2992 nast_65 naq_65 = CK 2991 nast_66 naq_66.
Proof. pose proof napc66 as H0. unfold nar_66 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2991 2992 None nast_65 naq_65 nast_66 nahz naln66 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_65) with naq_66 in H. exact H. Qed.
Definition nar_67 : cres := CK 2991 nast_66 (StartupHSMach.HSM.cutl HZ 1 naq_66).
Local Strategy expand [nar_67].
Definition nast_67 : acs := StartupHSMach.HSM.hole_st nar_67 nast_66.
Local Strategy expand [nast_67].
Definition naq_67 : plan := StartupHSMach.HSM.rest 1 naq_66.
Local Strategy expand [naq_67].
Lemma napc67 : nar_67 = CErr 4 (PHandoff HZ) nast_67.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_67)). Qed.
Lemma naln67 : StartupHSMach.HSM.lin 1 naq_66 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae67 : CK 2991 nast_66 naq_66 = CK 2990 nast_67 naq_67.
Proof. pose proof napc67 as H0. unfold nar_67 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2990 2991 None nast_66 naq_66 nast_67 nahz naln67 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_66) with naq_67 in H. exact H. Qed.
Definition nar_68 : cres := CK 2990 nast_67 (StartupHSMach.HSM.cutl HZ 1 naq_67).
Local Strategy expand [nar_68].
Definition nast_68 : acs := StartupHSMach.HSM.hole_st nar_68 nast_67.
Local Strategy expand [nast_68].
Definition naq_68 : plan := StartupHSMach.HSM.rest 1 naq_67.
Local Strategy expand [naq_68].
Lemma napc68 : nar_68 = CErr 4 (PHandoff HZ) nast_68.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_68)). Qed.
Lemma naln68 : StartupHSMach.HSM.lin 1 naq_67 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae68 : CK 2990 nast_67 naq_67 = CK 2989 nast_68 naq_68.
Proof. pose proof napc68 as H0. unfold nar_68 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2989 2990 None nast_67 naq_67 nast_68 nahz naln68 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_67) with naq_68 in H. exact H. Qed.
Definition nar_69 : cres := CK 2989 nast_68 (StartupHSMach.HSM.cutl HZ 1 naq_68).
Local Strategy expand [nar_69].
Definition nast_69 : acs := StartupHSMach.HSM.hole_st nar_69 nast_68.
Local Strategy expand [nast_69].
Definition naq_69 : plan := StartupHSMach.HSM.rest 1 naq_68.
Local Strategy expand [naq_69].
Lemma napc69 : nar_69 = CErr 4 (PHandoff HZ) nast_69.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_69)). Qed.
Lemma naln69 : StartupHSMach.HSM.lin 1 naq_68 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae69 : CK 2989 nast_68 naq_68 = CK 2988 nast_69 naq_69.
Proof. pose proof napc69 as H0. unfold nar_69 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2988 2989 None nast_68 naq_68 nast_69 nahz naln69 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_68) with naq_69 in H. exact H. Qed.
Definition nar_70 : cres := CK 2988 nast_69 (StartupHSMach.HSM.cutl HZ 1 naq_69).
Local Strategy expand [nar_70].
Definition nast_70 : acs := StartupHSMach.HSM.hole_st nar_70 nast_69.
Local Strategy expand [nast_70].
Definition naq_70 : plan := StartupHSMach.HSM.rest 1 naq_69.
Local Strategy expand [naq_70].
Lemma napc70 : nar_70 = CErr 4 (PHandoff HZ) nast_70.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_70)). Qed.
Lemma naln70 : StartupHSMach.HSM.lin 1 naq_69 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae70 : CK 2988 nast_69 naq_69 = CK 2987 nast_70 naq_70.
Proof. pose proof napc70 as H0. unfold nar_70 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2987 2988 None nast_69 naq_69 nast_70 nahz naln70 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_69) with naq_70 in H. exact H. Qed.
Definition nabc_71 := StartupHSRunCut.RCUT.rcut_bc nast_70.
Local Strategy expand [nabc_71].
Definition nakx_71 := StartupHSRunCut.RCUT.rcut_kx nast_70.
Local Strategy expand [nakx_71].
Definition nal_71_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_71 nakx_71 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_70 ++ STOPS BOTH) 200 (StartupHSRunCut.RCUT.rcut_start nast_70).
Local Strategy expand [nal_71_1].
Lemma naw71_1 : AsanStartupCertNCm.NCM.warm_rcl nal_71_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_71_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_71 nakx_71 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_70 ++ STOPS BOTH) 200 nal_71_1.
Local Strategy expand [nal_71_2].
Lemma naw71_2 : AsanStartupCertNCm.NCM.warm_rcl nal_71_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_71_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_71 nakx_71 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_70 ++ STOPS BOTH) 200 nal_71_2.
Local Strategy expand [nal_71_3].
Lemma naw71_3 : AsanStartupCertNCm.NCM.warm_rcl nal_71_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_71_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_71 nakx_71 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_70 ++ STOPS BOTH) 200 nal_71_3.
Local Strategy expand [nal_71_4].
Lemma naw71_4 : AsanStartupCertNCm.NCM.warm_rcl nal_71_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_71_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_71 nakx_71 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_70 ++ STOPS BOTH) 200 nal_71_4.
Local Strategy expand [nal_71_5].
Lemma naw71_5 : AsanStartupCertNCm.NCM.warm_rcl nal_71_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_71 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_71 nakx_71 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_70 ++ STOPS BOTH) (BF - (200 + (200 + (200 + (200 + (200)))))%nat) nal_71_5.
Local Strategy expand [nafs_71].
Lemma nawf71 : StartupHSMach.HSM.warm_ss nafs_71 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_71 : list sentry := StartupHSMach.HSM.cl_log nafs_71.
Local Strategy expand [nalg_71].
Lemma nawg71 : StartupHSMach.HSM.warm_list nalg_71 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_71_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_71_8].
Definition naxc_71_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_71 (StartupHSMach.HSM.win nalg_71 7 8 (length nalg_71)) naxc_71_8.
Local Strategy expand [naxc_71_7].
Lemma nawx71_7 : StartupHSMach.HSM.warm_pair naxc_71_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_71_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_71 (StartupHSMach.HSM.win nalg_71 6 8 (length nalg_71)) naxc_71_7.
Local Strategy expand [naxc_71_6].
Lemma nawx71_6 : StartupHSMach.HSM.warm_pair naxc_71_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_71_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_71 (StartupHSMach.HSM.win nalg_71 5 8 (length nalg_71)) naxc_71_6.
Local Strategy expand [naxc_71_5].
Lemma nawx71_5 : StartupHSMach.HSM.warm_pair naxc_71_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_71_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_71 (StartupHSMach.HSM.win nalg_71 4 8 (length nalg_71)) naxc_71_5.
Local Strategy expand [naxc_71_4].
Lemma nawx71_4 : StartupHSMach.HSM.warm_pair naxc_71_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_71_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_71 (StartupHSMach.HSM.win nalg_71 3 8 (length nalg_71)) naxc_71_4.
Local Strategy expand [naxc_71_3].
Lemma nawx71_3 : StartupHSMach.HSM.warm_pair naxc_71_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_71_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_71 (StartupHSMach.HSM.win nalg_71 2 8 (length nalg_71)) naxc_71_3.
Local Strategy expand [naxc_71_2].
Lemma nawx71_2 : StartupHSMach.HSM.warm_pair naxc_71_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_71_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_71 (StartupHSMach.HSM.win nalg_71 1 8 (length nalg_71)) naxc_71_2.
Local Strategy expand [naxc_71_1].
Lemma nawx71_1 : StartupHSMach.HSM.warm_pair naxc_71_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_71_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_71 (StartupHSMach.HSM.win nalg_71 0 8 (length nalg_71)) naxc_71_1.
Local Strategy expand [naxc_71_0].
Lemma nawx71_0 : StartupHSMach.HSM.warm_pair naxc_71_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE71 : AxSymExec3B.AX2B.mk_stxs nabc_71 nalg_71 AxSymExec3B.AX2B.nt_empty = naxc_71_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_71 nalg_71 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_71 := StartupHSMach.HSM.cl_scan nabc_71 nafs_71 naxc_71_0.
Local Strategy expand [nasc_71].
Lemma naws71 : StartupHSMach.HSM.warm_pair nasc_71 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_71 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_71)) (fst naxc_71_0).
Local Strategy expand [nagl_71].
Lemma nawl71 : AsanStartupCertN2k.N2K.warm_pt nagl_71 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_71_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_71 (fst naxc_71_0) nagl_71 (StartupHSMach.HSM.win (s_know nafs_71) 0 4 (length (s_know nafs_71))) (StartupHSMach.HSM.win (fst (fst nasc_71)) 0 4 (length (s_know nafs_71))).
Local Strategy expand [naen_71_0].
Lemma nawe71_0 : StartupHSMach.HSM.warm_list naen_71_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_71_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_71 (fst naxc_71_0) nagl_71 (StartupHSMach.HSM.win (s_know nafs_71) 1 4 (length (s_know nafs_71))) (StartupHSMach.HSM.win (fst (fst nasc_71)) 1 4 (length (s_know nafs_71))).
Local Strategy expand [naen_71_1].
Lemma nawe71_1 : StartupHSMach.HSM.warm_list naen_71_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_71_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_71 (fst naxc_71_0) nagl_71 (StartupHSMach.HSM.win (s_know nafs_71) 2 4 (length (s_know nafs_71))) (StartupHSMach.HSM.win (fst (fst nasc_71)) 2 4 (length (s_know nafs_71))).
Local Strategy expand [naen_71_2].
Lemma nawe71_2 : StartupHSMach.HSM.warm_list naen_71_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_71_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_71 (fst naxc_71_0) nagl_71 (StartupHSMach.HSM.win (s_know nafs_71) 3 4 (length (s_know nafs_71))) (StartupHSMach.HSM.win (fst (fst nasc_71)) 3 4 (length (s_know nafs_71))).
Local Strategy expand [naen_71_3].
Lemma nawe71_3 : StartupHSMach.HSM.warm_list naen_71_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_71 : list kentry := concat [naen_71_0; naen_71_1; naen_71_2; naen_71_3].
Local Strategy expand [naen_71].
Lemma naeE71 : AxSymExec3B.AX2B.entriesG nabc_71 (fst naxc_71_0) nagl_71 (s_know nafs_71) (fst (fst nasc_71)) = naen_71.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_71 (fst naxc_71_0) nagl_71 (s_know nafs_71) (fst (fst nasc_71)) 4 eq_refl). reflexivity. Qed.
Definition nast_71 : acs := StartupHSMach.HSM.cl_mk 394 nast_70 nafs_71 (StartupHSMach.HSM.cl_kn nafs_71 nalg_71 (StartupHSMach.HSM.cl_sp nabc_71 naxc_71_0) naen_71).
Local Strategy expand [nast_71].
Lemma nawa71 : StartupHSMach.HSM.warm_acs nast_71 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_71 : plan := StartupHSMach.HSM.rest 1 naq_70.
Local Strategy expand [naq_71].
Lemma nagE71 : StartupHSMach.HSM.cl_log nafs_71 = nalg_71.
Proof. exact eq_refl. Qed.
Lemma naxF71 : StartupHSMach.HSM.cl_stx nabc_71 nalg_71 = naxc_71_0.
Proof. exact naxE71. Qed.
Lemma nasE71 : StartupHSMach.HSM.cl_scan nabc_71 nafs_71 naxc_71_0 = nasc_71.
Proof. exact eq_refl. Qed.
Lemma nalE71 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_71)) (fst naxc_71_0) = nagl_71.
Proof. exact eq_refl. Qed.
Lemma naeF71 : StartupHSMach.HSM.cl_en nabc_71 nafs_71 naxc_71_0 (StartupHSMach.HSM.cl_scan nabc_71 nafs_71 naxc_71_0) = naen_71.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE71. rewrite nalE71. exact naeE71. Qed.
Lemma nacc71 : StartupHSRunCut.RCUT.rcut_close 394 nabc_71 nast_70 nafs_71 = Some nast_71.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 394 nabc_71 nast_70 nafs_71). rewrite nagE71. rewrite naxF71. rewrite naeF71. exact eq_refl. Qed.
Lemma nara71 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_71 nakx_71 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_70 ++ STOPS BOTH) (200 + (200 + (200 + (200 + (200)))))%nat (StartupHSRunCut.RCUT.rcut_start nast_70) = nal_71_5.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_71_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_71_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_71_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_71_4; reflexivity|]. unfold nal_71_5; reflexivity. Qed.
Lemma nabk71 : StartupHSRunCut.RCUT.rcut_bc nast_70 = nabc_71.
Proof. unfold nabc_71. reflexivity. Qed.
Lemma nakk71 : StartupHSRunCut.RCUT.rcut_kx nast_70 = nakx_71.
Proof. unfold nakx_71. reflexivity. Qed.
Lemma naqr71 : naq_70 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_70) (AsanStartupCertNCm.NCM.pr_k naq_70).
Proof. vm_cast_no_check (@eq_refl plan naq_70). Qed.
Lemma nafk71 : fresh_ok 394 nast_70 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq71 : Nat.leb (200 + (200 + (200 + (200 + (200)))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae71 : CK 2987 nast_70 naq_70 = CK 2986 nast_71 naq_71.
Proof. pose proof nacc71 as H0. unfold nafs_71 in H0. refine (eq_trans (f_equal (fun p => CK 2987 nast_70 p) naqr71) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2986 nast_70 (AsanStartupCertNCm.NCM.pr_stops naq_70) (AsanStartupCertNCm.NCM.pr_k naq_70) (200 + (200 + (200 + (200 + (200)))))%nat nabc_71 nakx_71 nal_71_5 nast_71 nabk71 nakk71 nafk71 nalq71 nara71 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_70) with naq_71 in H. exact H. Qed.
Definition nar_72 : cres := CK 2986 nast_71 (StartupHSMach.HSM.cutl HZ 1 naq_71).
Local Strategy expand [nar_72].
Definition nast_72 : acs := StartupHSMach.HSM.hole_st nar_72 nast_71.
Local Strategy expand [nast_72].
Definition naq_72 : plan := StartupHSMach.HSM.rest 1 naq_71.
Local Strategy expand [naq_72].
Lemma napc72 : nar_72 = CErr 4 (PHandoff HZ) nast_72.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_72)). Qed.
Lemma naln72 : StartupHSMach.HSM.lin 1 naq_71 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae72 : CK 2986 nast_71 naq_71 = CK 2985 nast_72 naq_72.
Proof. pose proof napc72 as H0. unfold nar_72 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2985 2986 None nast_71 naq_71 nast_72 nahz naln72 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_71) with naq_72 in H. exact H. Qed.
Definition nar_73 : cres := CK 2985 nast_72 (StartupHSMach.HSM.cutl HZ 1 naq_72).
Local Strategy expand [nar_73].
Definition nast_73 : acs := StartupHSMach.HSM.hole_st nar_73 nast_72.
Local Strategy expand [nast_73].
Definition naq_73 : plan := StartupHSMach.HSM.rest 1 naq_72.
Local Strategy expand [naq_73].
Lemma napc73 : nar_73 = CErr 4 (PHandoff HZ) nast_73.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_73)). Qed.
Lemma naln73 : StartupHSMach.HSM.lin 1 naq_72 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae73 : CK 2985 nast_72 naq_72 = CK 2984 nast_73 naq_73.
Proof. pose proof napc73 as H0. unfold nar_73 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2984 2985 None nast_72 naq_72 nast_73 nahz naln73 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_72) with naq_73 in H. exact H. Qed.
Definition nabc_74 := StartupHSRunCut.RCUT.rcut_bc nast_73.
Local Strategy expand [nabc_74].
Definition nakx_74 := StartupHSRunCut.RCUT.rcut_kx nast_73.
Local Strategy expand [nakx_74].
Definition nal_74_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_74 nakx_74 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_73 ++ STOPS BOTH) 200 (StartupHSRunCut.RCUT.rcut_start nast_73).
Local Strategy expand [nal_74_1].
Lemma naw74_1 : AsanStartupCertNCm.NCM.warm_rcl nal_74_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_74_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_74 nakx_74 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_73 ++ STOPS BOTH) 200 nal_74_1.
Local Strategy expand [nal_74_2].
Lemma naw74_2 : AsanStartupCertNCm.NCM.warm_rcl nal_74_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_74_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_74 nakx_74 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_73 ++ STOPS BOTH) 200 nal_74_2.
Local Strategy expand [nal_74_3].
Lemma naw74_3 : AsanStartupCertNCm.NCM.warm_rcl nal_74_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_74_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_74 nakx_74 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_73 ++ STOPS BOTH) 200 nal_74_3.
Local Strategy expand [nal_74_4].
Lemma naw74_4 : AsanStartupCertNCm.NCM.warm_rcl nal_74_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_74_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_74 nakx_74 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_73 ++ STOPS BOTH) 200 nal_74_4.
Local Strategy expand [nal_74_5].
Lemma naw74_5 : AsanStartupCertNCm.NCM.warm_rcl nal_74_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_74 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_74 nakx_74 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_73 ++ STOPS BOTH) (BF - (200 + (200 + (200 + (200 + (200)))))%nat) nal_74_5.
Local Strategy expand [nafs_74].
Lemma nawf74 : StartupHSMach.HSM.warm_ss nafs_74 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_74 : list sentry := StartupHSMach.HSM.cl_log nafs_74.
Local Strategy expand [nalg_74].
Lemma nawg74 : StartupHSMach.HSM.warm_list nalg_74 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_74_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_74_8].
Definition naxc_74_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_74 (StartupHSMach.HSM.win nalg_74 7 8 (length nalg_74)) naxc_74_8.
Local Strategy expand [naxc_74_7].
Lemma nawx74_7 : StartupHSMach.HSM.warm_pair naxc_74_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_74_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_74 (StartupHSMach.HSM.win nalg_74 6 8 (length nalg_74)) naxc_74_7.
Local Strategy expand [naxc_74_6].
Lemma nawx74_6 : StartupHSMach.HSM.warm_pair naxc_74_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_74_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_74 (StartupHSMach.HSM.win nalg_74 5 8 (length nalg_74)) naxc_74_6.
Local Strategy expand [naxc_74_5].
Lemma nawx74_5 : StartupHSMach.HSM.warm_pair naxc_74_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_74_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_74 (StartupHSMach.HSM.win nalg_74 4 8 (length nalg_74)) naxc_74_5.
Local Strategy expand [naxc_74_4].
Lemma nawx74_4 : StartupHSMach.HSM.warm_pair naxc_74_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_74_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_74 (StartupHSMach.HSM.win nalg_74 3 8 (length nalg_74)) naxc_74_4.
Local Strategy expand [naxc_74_3].
Lemma nawx74_3 : StartupHSMach.HSM.warm_pair naxc_74_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_74_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_74 (StartupHSMach.HSM.win nalg_74 2 8 (length nalg_74)) naxc_74_3.
Local Strategy expand [naxc_74_2].
Lemma nawx74_2 : StartupHSMach.HSM.warm_pair naxc_74_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_74_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_74 (StartupHSMach.HSM.win nalg_74 1 8 (length nalg_74)) naxc_74_2.
Local Strategy expand [naxc_74_1].
Lemma nawx74_1 : StartupHSMach.HSM.warm_pair naxc_74_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_74_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_74 (StartupHSMach.HSM.win nalg_74 0 8 (length nalg_74)) naxc_74_1.
Local Strategy expand [naxc_74_0].
Lemma nawx74_0 : StartupHSMach.HSM.warm_pair naxc_74_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE74 : AxSymExec3B.AX2B.mk_stxs nabc_74 nalg_74 AxSymExec3B.AX2B.nt_empty = naxc_74_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_74 nalg_74 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_74 := StartupHSMach.HSM.cl_scan nabc_74 nafs_74 naxc_74_0.
Local Strategy expand [nasc_74].
Lemma naws74 : StartupHSMach.HSM.warm_pair nasc_74 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_74 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_74)) (fst naxc_74_0).
Local Strategy expand [nagl_74].
Lemma nawl74 : AsanStartupCertN2k.N2K.warm_pt nagl_74 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_74_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_74 (fst naxc_74_0) nagl_74 (StartupHSMach.HSM.win (s_know nafs_74) 0 4 (length (s_know nafs_74))) (StartupHSMach.HSM.win (fst (fst nasc_74)) 0 4 (length (s_know nafs_74))).
Local Strategy expand [naen_74_0].
Lemma nawe74_0 : StartupHSMach.HSM.warm_list naen_74_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_74_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_74 (fst naxc_74_0) nagl_74 (StartupHSMach.HSM.win (s_know nafs_74) 1 4 (length (s_know nafs_74))) (StartupHSMach.HSM.win (fst (fst nasc_74)) 1 4 (length (s_know nafs_74))).
Local Strategy expand [naen_74_1].
Lemma nawe74_1 : StartupHSMach.HSM.warm_list naen_74_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_74_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_74 (fst naxc_74_0) nagl_74 (StartupHSMach.HSM.win (s_know nafs_74) 2 4 (length (s_know nafs_74))) (StartupHSMach.HSM.win (fst (fst nasc_74)) 2 4 (length (s_know nafs_74))).
Local Strategy expand [naen_74_2].
Lemma nawe74_2 : StartupHSMach.HSM.warm_list naen_74_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_74_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_74 (fst naxc_74_0) nagl_74 (StartupHSMach.HSM.win (s_know nafs_74) 3 4 (length (s_know nafs_74))) (StartupHSMach.HSM.win (fst (fst nasc_74)) 3 4 (length (s_know nafs_74))).
Local Strategy expand [naen_74_3].
Lemma nawe74_3 : StartupHSMach.HSM.warm_list naen_74_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_74 : list kentry := concat [naen_74_0; naen_74_1; naen_74_2; naen_74_3].
Local Strategy expand [naen_74].
Lemma naeE74 : AxSymExec3B.AX2B.entriesG nabc_74 (fst naxc_74_0) nagl_74 (s_know nafs_74) (fst (fst nasc_74)) = naen_74.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_74 (fst naxc_74_0) nagl_74 (s_know nafs_74) (fst (fst nasc_74)) 4 eq_refl). reflexivity. Qed.
Definition nast_74 : acs := StartupHSMach.HSM.cl_mk 394 nast_73 nafs_74 (StartupHSMach.HSM.cl_kn nafs_74 nalg_74 (StartupHSMach.HSM.cl_sp nabc_74 naxc_74_0) naen_74).
Local Strategy expand [nast_74].
Lemma nawa74 : StartupHSMach.HSM.warm_acs nast_74 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_74 : plan := StartupHSMach.HSM.rest 1 naq_73.
Local Strategy expand [naq_74].
Lemma nagE74 : StartupHSMach.HSM.cl_log nafs_74 = nalg_74.
Proof. exact eq_refl. Qed.
Lemma naxF74 : StartupHSMach.HSM.cl_stx nabc_74 nalg_74 = naxc_74_0.
Proof. exact naxE74. Qed.
Lemma nasE74 : StartupHSMach.HSM.cl_scan nabc_74 nafs_74 naxc_74_0 = nasc_74.
Proof. exact eq_refl. Qed.
Lemma nalE74 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_74)) (fst naxc_74_0) = nagl_74.
Proof. exact eq_refl. Qed.
Lemma naeF74 : StartupHSMach.HSM.cl_en nabc_74 nafs_74 naxc_74_0 (StartupHSMach.HSM.cl_scan nabc_74 nafs_74 naxc_74_0) = naen_74.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE74. rewrite nalE74. exact naeE74. Qed.
Lemma nacc74 : StartupHSRunCut.RCUT.rcut_close 394 nabc_74 nast_73 nafs_74 = Some nast_74.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 394 nabc_74 nast_73 nafs_74). rewrite nagE74. rewrite naxF74. rewrite naeF74. exact eq_refl. Qed.
Lemma nara74 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_74 nakx_74 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_73 ++ STOPS BOTH) (200 + (200 + (200 + (200 + (200)))))%nat (StartupHSRunCut.RCUT.rcut_start nast_73) = nal_74_5.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_74_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_74_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_74_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_74_4; reflexivity|]. unfold nal_74_5; reflexivity. Qed.
Lemma nabk74 : StartupHSRunCut.RCUT.rcut_bc nast_73 = nabc_74.
Proof. unfold nabc_74. reflexivity. Qed.
Lemma nakk74 : StartupHSRunCut.RCUT.rcut_kx nast_73 = nakx_74.
Proof. unfold nakx_74. reflexivity. Qed.
Lemma naqr74 : naq_73 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_73) (AsanStartupCertNCm.NCM.pr_k naq_73).
Proof. vm_cast_no_check (@eq_refl plan naq_73). Qed.
Lemma nafk74 : fresh_ok 394 nast_73 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq74 : Nat.leb (200 + (200 + (200 + (200 + (200)))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae74 : CK 2984 nast_73 naq_73 = CK 2983 nast_74 naq_74.
Proof. pose proof nacc74 as H0. unfold nafs_74 in H0. refine (eq_trans (f_equal (fun p => CK 2984 nast_73 p) naqr74) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2983 nast_73 (AsanStartupCertNCm.NCM.pr_stops naq_73) (AsanStartupCertNCm.NCM.pr_k naq_73) (200 + (200 + (200 + (200 + (200)))))%nat nabc_74 nakx_74 nal_74_5 nast_74 nabk74 nakk74 nafk74 nalq74 nara74 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_73) with naq_74 in H. exact H. Qed.
Definition nar_75 : cres := CK 2983 nast_74 (StartupHSMach.HSM.cutl HZ 1 naq_74).
Local Strategy expand [nar_75].
Definition nast_75 : acs := StartupHSMach.HSM.hole_st nar_75 nast_74.
Local Strategy expand [nast_75].
Definition naq_75 : plan := StartupHSMach.HSM.rest 1 naq_74.
Local Strategy expand [naq_75].
Lemma napc75 : nar_75 = CErr 4 (PHandoff HZ) nast_75.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_75)). Qed.
Lemma naln75 : StartupHSMach.HSM.lin 1 naq_74 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae75 : CK 2983 nast_74 naq_74 = CK 2982 nast_75 naq_75.
Proof. pose proof napc75 as H0. unfold nar_75 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2982 2983 None nast_74 naq_74 nast_75 nahz naln75 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_74) with naq_75 in H. exact H. Qed.
Definition nar_76 : cres := CK 2982 nast_75 (StartupHSMach.HSM.cutl HZ 1 naq_75).
Local Strategy expand [nar_76].
Definition nast_76 : acs := StartupHSMach.HSM.hole_st nar_76 nast_75.
Local Strategy expand [nast_76].
Definition naq_76 : plan := StartupHSMach.HSM.rest 1 naq_75.
Local Strategy expand [naq_76].
Lemma napc76 : nar_76 = CErr 4 (PHandoff HZ) nast_76.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_76)). Qed.
Lemma naln76 : StartupHSMach.HSM.lin 1 naq_75 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae76 : CK 2982 nast_75 naq_75 = CK 2981 nast_76 naq_76.
Proof. pose proof napc76 as H0. unfold nar_76 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2981 2982 None nast_75 naq_75 nast_76 nahz naln76 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_75) with naq_76 in H. exact H. Qed.
Definition nar_77 : cres := CK 2981 nast_76 (StartupHSMach.HSM.cutl HZ 1 naq_76).
Local Strategy expand [nar_77].
Definition nast_77 : acs := StartupHSMach.HSM.hole_st nar_77 nast_76.
Local Strategy expand [nast_77].
Definition naq_77 : plan := StartupHSMach.HSM.rest 1 naq_76.
Local Strategy expand [naq_77].
Lemma napc77 : nar_77 = CErr 4 (PHandoff HZ) nast_77.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_77)). Qed.
Lemma naln77 : StartupHSMach.HSM.lin 1 naq_76 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae77 : CK 2981 nast_76 naq_76 = CK 2980 nast_77 naq_77.
Proof. pose proof napc77 as H0. unfold nar_77 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2980 2981 None nast_76 naq_76 nast_77 nahz naln77 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_76) with naq_77 in H. exact H. Qed.
Definition nar_78 : cres := CK 2980 nast_77 (StartupHSMach.HSM.cutl HZ 1 naq_77).
Local Strategy expand [nar_78].
Definition nast_78 : acs := StartupHSMach.HSM.hole_st nar_78 nast_77.
Local Strategy expand [nast_78].
Definition naq_78 : plan := StartupHSMach.HSM.rest 1 naq_77.
Local Strategy expand [naq_78].
Lemma napc78 : nar_78 = CErr 4 (PHandoff HZ) nast_78.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_78)). Qed.
Lemma naln78 : StartupHSMach.HSM.lin 1 naq_77 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae78 : CK 2980 nast_77 naq_77 = CK 2979 nast_78 naq_78.
Proof. pose proof napc78 as H0. unfold nar_78 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2979 2980 None nast_77 naq_77 nast_78 nahz naln78 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_77) with naq_78 in H. exact H. Qed.
Definition nar_79 : cres := CK 2979 nast_78 (StartupHSMach.HSM.cutl HZ 1 naq_78).
Local Strategy expand [nar_79].
Definition nast_79 : acs := StartupHSMach.HSM.hole_st nar_79 nast_78.
Local Strategy expand [nast_79].
Definition naq_79 : plan := StartupHSMach.HSM.rest 1 naq_78.
Local Strategy expand [naq_79].
Lemma napc79 : nar_79 = CErr 4 (PHandoff HZ) nast_79.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_79)). Qed.
Lemma naln79 : StartupHSMach.HSM.lin 1 naq_78 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae79 : CK 2979 nast_78 naq_78 = CK 2978 nast_79 naq_79.
Proof. pose proof napc79 as H0. unfold nar_79 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2978 2979 None nast_78 naq_78 nast_79 nahz naln79 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_78) with naq_79 in H. exact H. Qed.
Definition nar_80 : cres := CK 2978 nast_79 (StartupHSMach.HSM.cutl HZ 1 naq_79).
Local Strategy expand [nar_80].
Definition nast_80 : acs := StartupHSMach.HSM.hole_st nar_80 nast_79.
Local Strategy expand [nast_80].
Definition naq_80 : plan := StartupHSMach.HSM.rest 1 naq_79.
Local Strategy expand [naq_80].
Lemma napc80 : nar_80 = CErr 4 (PHandoff HZ) nast_80.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_80)). Qed.
Lemma naln80 : StartupHSMach.HSM.lin 1 naq_79 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae80 : CK 2978 nast_79 naq_79 = CK 2977 nast_80 naq_80.
Proof. pose proof napc80 as H0. unfold nar_80 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2977 2978 None nast_79 naq_79 nast_80 nahz naln80 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_79) with naq_80 in H. exact H. Qed.
Definition nar_81 : cres := CK 2977 nast_80 (StartupHSMach.HSM.cutl HZ 1 naq_80).
Local Strategy expand [nar_81].
Definition nast_81 : acs := StartupHSMach.HSM.hole_st nar_81 nast_80.
Local Strategy expand [nast_81].
Definition naq_81 : plan := StartupHSMach.HSM.rest 1 naq_80.
Local Strategy expand [naq_81].
Lemma napc81 : nar_81 = CErr 4 (PHandoff HZ) nast_81.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_81)). Qed.
Lemma naln81 : StartupHSMach.HSM.lin 1 naq_80 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae81 : CK 2977 nast_80 naq_80 = CK 2976 nast_81 naq_81.
Proof. pose proof napc81 as H0. unfold nar_81 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2976 2977 None nast_80 naq_80 nast_81 nahz naln81 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_80) with naq_81 in H. exact H. Qed.
Definition nar_82 : cres := CK 2976 nast_81 (StartupHSMach.HSM.cutl HZ 1 naq_81).
Local Strategy expand [nar_82].
Definition nast_82 : acs := StartupHSMach.HSM.hole_st nar_82 nast_81.
Local Strategy expand [nast_82].
Definition naq_82 : plan := StartupHSMach.HSM.rest 1 naq_81.
Local Strategy expand [naq_82].
Lemma napc82 : nar_82 = CErr 4 (PHandoff HZ) nast_82.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_82)). Qed.
Lemma naln82 : StartupHSMach.HSM.lin 1 naq_81 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae82 : CK 2976 nast_81 naq_81 = CK 2975 nast_82 naq_82.
Proof. pose proof napc82 as H0. unfold nar_82 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2975 2976 None nast_81 naq_81 nast_82 nahz naln82 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_81) with naq_82 in H. exact H. Qed.
Definition nar_83 : cres := CK 2975 nast_82 (StartupHSMach.HSM.cutl HZ 1 naq_82).
Local Strategy expand [nar_83].
Definition nast_83 : acs := StartupHSMach.HSM.hole_st nar_83 nast_82.
Local Strategy expand [nast_83].
Definition naq_83 : plan := StartupHSMach.HSM.rest 1 naq_82.
Local Strategy expand [naq_83].
Lemma napc83 : nar_83 = CErr 4 (PHandoff HZ) nast_83.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_83)). Qed.
Lemma naln83 : StartupHSMach.HSM.lin 1 naq_82 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae83 : CK 2975 nast_82 naq_82 = CK 2974 nast_83 naq_83.
Proof. pose proof napc83 as H0. unfold nar_83 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2974 2975 None nast_82 naq_82 nast_83 nahz naln83 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_82) with naq_83 in H. exact H. Qed.
Definition nar_84 : cres := CK 2974 nast_83 (StartupHSMach.HSM.cutl HZ 1 naq_83).
Local Strategy expand [nar_84].
Definition nast_84 : acs := StartupHSMach.HSM.hole_st nar_84 nast_83.
Local Strategy expand [nast_84].
Definition naq_84 : plan := StartupHSMach.HSM.rest 1 naq_83.
Local Strategy expand [naq_84].
Lemma napc84 : nar_84 = CErr 4 (PHandoff HZ) nast_84.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_84)). Qed.
Lemma naln84 : StartupHSMach.HSM.lin 1 naq_83 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae84 : CK 2974 nast_83 naq_83 = CK 2973 nast_84 naq_84.
Proof. pose proof napc84 as H0. unfold nar_84 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2973 2974 None nast_83 naq_83 nast_84 nahz naln84 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_83) with naq_84 in H. exact H. Qed.
Definition nar_85 : cres := CK 2973 nast_84 (StartupHSMach.HSM.cutl HZ 1 naq_84).
Local Strategy expand [nar_85].
Definition nast_85 : acs := StartupHSMach.HSM.hole_st nar_85 nast_84.
Local Strategy expand [nast_85].
Definition naq_85 : plan := StartupHSMach.HSM.rest 1 naq_84.
Local Strategy expand [naq_85].
Lemma napc85 : nar_85 = CErr 4 (PHandoff HZ) nast_85.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_85)). Qed.
Lemma naln85 : StartupHSMach.HSM.lin 1 naq_84 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae85 : CK 2973 nast_84 naq_84 = CK 2972 nast_85 naq_85.
Proof. pose proof napc85 as H0. unfold nar_85 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2972 2973 None nast_84 naq_84 nast_85 nahz naln85 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_84) with naq_85 in H. exact H. Qed.
Definition nar_86 : cres := CK 2972 nast_85 (StartupHSMach.HSM.cutl HZ 1 naq_85).
Local Strategy expand [nar_86].
Definition nast_86 : acs := StartupHSMach.HSM.hole_st nar_86 nast_85.
Local Strategy expand [nast_86].
Definition naq_86 : plan := StartupHSMach.HSM.rest 1 naq_85.
Local Strategy expand [naq_86].
Lemma napc86 : nar_86 = CErr 4 (PHandoff HZ) nast_86.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_86)). Qed.
Lemma naln86 : StartupHSMach.HSM.lin 1 naq_85 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae86 : CK 2972 nast_85 naq_85 = CK 2971 nast_86 naq_86.
Proof. pose proof napc86 as H0. unfold nar_86 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2971 2972 None nast_85 naq_85 nast_86 nahz naln86 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_85) with naq_86 in H. exact H. Qed.
Definition nar_87 : cres := CK 2971 nast_86 (StartupHSMach.HSM.cutl HZ 1 naq_86).
Local Strategy expand [nar_87].
Definition nast_87 : acs := StartupHSMach.HSM.hole_st nar_87 nast_86.
Local Strategy expand [nast_87].
Definition naq_87 : plan := StartupHSMach.HSM.rest 1 naq_86.
Local Strategy expand [naq_87].
Lemma napc87 : nar_87 = CErr 4 (PHandoff HZ) nast_87.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_87)). Qed.
Lemma naln87 : StartupHSMach.HSM.lin 1 naq_86 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae87 : CK 2971 nast_86 naq_86 = CK 2970 nast_87 naq_87.
Proof. pose proof napc87 as H0. unfold nar_87 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2970 2971 None nast_86 naq_86 nast_87 nahz naln87 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_86) with naq_87 in H. exact H. Qed.
Definition nar_88 : cres := CK 2970 nast_87 (StartupHSMach.HSM.cutl HZ 1 naq_87).
Local Strategy expand [nar_88].
Definition nast_88 : acs := StartupHSMach.HSM.hole_st nar_88 nast_87.
Local Strategy expand [nast_88].
Definition naq_88 : plan := StartupHSMach.HSM.rest 1 naq_87.
Local Strategy expand [naq_88].
Lemma napc88 : nar_88 = CErr 4 (PHandoff HZ) nast_88.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_88)). Qed.
Lemma naln88 : StartupHSMach.HSM.lin 1 naq_87 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae88 : CK 2970 nast_87 naq_87 = CK 2969 nast_88 naq_88.
Proof. pose proof napc88 as H0. unfold nar_88 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2969 2970 None nast_87 naq_87 nast_88 nahz naln88 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_87) with naq_88 in H. exact H. Qed.
Definition nar_89 : cres := CK 2969 nast_88 (StartupHSMach.HSM.cutl HZ 1 naq_88).
Local Strategy expand [nar_89].
Definition nast_89 : acs := StartupHSMach.HSM.hole_st nar_89 nast_88.
Local Strategy expand [nast_89].
Definition naq_89 : plan := StartupHSMach.HSM.rest 1 naq_88.
Local Strategy expand [naq_89].
Lemma napc89 : nar_89 = CErr 4 (PHandoff HZ) nast_89.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_89)). Qed.
Lemma naln89 : StartupHSMach.HSM.lin 1 naq_88 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae89 : CK 2969 nast_88 naq_88 = CK 2968 nast_89 naq_89.
Proof. pose proof napc89 as H0. unfold nar_89 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2968 2969 None nast_88 naq_88 nast_89 nahz naln89 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_88) with naq_89 in H. exact H. Qed.
Definition nar_90 : cres := CK 2968 nast_89 (StartupHSMach.HSM.cutl HZ 1 naq_89).
Local Strategy expand [nar_90].
Definition nast_90 : acs := StartupHSMach.HSM.hole_st nar_90 nast_89.
Local Strategy expand [nast_90].
Definition naq_90 : plan := StartupHSMach.HSM.rest 1 naq_89.
Local Strategy expand [naq_90].
Lemma napc90 : nar_90 = CErr 4 (PHandoff HZ) nast_90.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_90)). Qed.
Lemma naln90 : StartupHSMach.HSM.lin 1 naq_89 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae90 : CK 2968 nast_89 naq_89 = CK 2967 nast_90 naq_90.
Proof. pose proof napc90 as H0. unfold nar_90 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2967 2968 None nast_89 naq_89 nast_90 nahz naln90 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_89) with naq_90 in H. exact H. Qed.
Definition nar_91 : cres := CK 2967 nast_90 (StartupHSMach.HSM.cutl HZ 1 naq_90).
Local Strategy expand [nar_91].
Definition nast_91 : acs := StartupHSMach.HSM.hole_st nar_91 nast_90.
Local Strategy expand [nast_91].
Definition naq_91 : plan := StartupHSMach.HSM.rest 1 naq_90.
Local Strategy expand [naq_91].
Lemma napc91 : nar_91 = CErr 4 (PHandoff HZ) nast_91.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_91)). Qed.
Lemma naln91 : StartupHSMach.HSM.lin 1 naq_90 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae91 : CK 2967 nast_90 naq_90 = CK 2966 nast_91 naq_91.
Proof. pose proof napc91 as H0. unfold nar_91 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2966 2967 None nast_90 naq_90 nast_91 nahz naln91 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_90) with naq_91 in H. exact H. Qed.
Definition nar_92 : cres := CK 2966 nast_91 (StartupHSMach.HSM.cutl HZ 1 naq_91).
Local Strategy expand [nar_92].
Definition nast_92 : acs := StartupHSMach.HSM.hole_st nar_92 nast_91.
Local Strategy expand [nast_92].
Definition naq_92 : plan := StartupHSMach.HSM.rest 1 naq_91.
Local Strategy expand [naq_92].
Lemma napc92 : nar_92 = CErr 4 (PHandoff HZ) nast_92.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_92)). Qed.
Lemma naln92 : StartupHSMach.HSM.lin 1 naq_91 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae92 : CK 2966 nast_91 naq_91 = CK 2965 nast_92 naq_92.
Proof. pose proof napc92 as H0. unfold nar_92 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2965 2966 None nast_91 naq_91 nast_92 nahz naln92 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_91) with naq_92 in H. exact H. Qed.
Definition nar_93 : cres := CK 2965 nast_92 (StartupHSMach.HSM.cutl HZ 1 naq_92).
Local Strategy expand [nar_93].
Definition nast_93 : acs := StartupHSMach.HSM.hole_st nar_93 nast_92.
Local Strategy expand [nast_93].
Definition naq_93 : plan := StartupHSMach.HSM.rest 1 naq_92.
Local Strategy expand [naq_93].
Lemma napc93 : nar_93 = CErr 4 (PHandoff HZ) nast_93.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_93)). Qed.
Lemma naln93 : StartupHSMach.HSM.lin 1 naq_92 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae93 : CK 2965 nast_92 naq_92 = CK 2964 nast_93 naq_93.
Proof. pose proof napc93 as H0. unfold nar_93 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2964 2965 None nast_92 naq_92 nast_93 nahz naln93 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_92) with naq_93 in H. exact H. Qed.
Definition nar_94 : cres := CK 2964 nast_93 (StartupHSMach.HSM.cutl HZ 1 naq_93).
Local Strategy expand [nar_94].
Definition nast_94 : acs := StartupHSMach.HSM.hole_st nar_94 nast_93.
Local Strategy expand [nast_94].
Definition naq_94 : plan := StartupHSMach.HSM.rest 1 naq_93.
Local Strategy expand [naq_94].
Lemma napc94 : nar_94 = CErr 4 (PHandoff HZ) nast_94.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_94)). Qed.
Lemma naln94 : StartupHSMach.HSM.lin 1 naq_93 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae94 : CK 2964 nast_93 naq_93 = CK 2963 nast_94 naq_94.
Proof. pose proof napc94 as H0. unfold nar_94 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2963 2964 None nast_93 naq_93 nast_94 nahz naln94 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_93) with naq_94 in H. exact H. Qed.
Definition nar_95 : cres := CK 2963 nast_94 (StartupHSMach.HSM.cutl HZ 1 naq_94).
Local Strategy expand [nar_95].
Definition nast_95 : acs := StartupHSMach.HSM.hole_st nar_95 nast_94.
Local Strategy expand [nast_95].
Definition naq_95 : plan := StartupHSMach.HSM.rest 1 naq_94.
Local Strategy expand [naq_95].
Lemma napc95 : nar_95 = CErr 4 (PHandoff HZ) nast_95.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_95)). Qed.
Lemma naln95 : StartupHSMach.HSM.lin 1 naq_94 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae95 : CK 2963 nast_94 naq_94 = CK 2962 nast_95 naq_95.
Proof. pose proof napc95 as H0. unfold nar_95 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2962 2963 None nast_94 naq_94 nast_95 nahz naln95 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_94) with naq_95 in H. exact H. Qed.
Definition nar_96 : cres := CK 2962 nast_95 (StartupHSMach.HSM.cutl HZ 1 naq_95).
Local Strategy expand [nar_96].
Definition nast_96 : acs := StartupHSMach.HSM.hole_st nar_96 nast_95.
Local Strategy expand [nast_96].
Definition naq_96 : plan := StartupHSMach.HSM.rest 1 naq_95.
Local Strategy expand [naq_96].
Lemma napc96 : nar_96 = CErr 4 (PHandoff HZ) nast_96.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_96)). Qed.
Lemma naln96 : StartupHSMach.HSM.lin 1 naq_95 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae96 : CK 2962 nast_95 naq_95 = CK 2961 nast_96 naq_96.
Proof. pose proof napc96 as H0. unfold nar_96 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2961 2962 None nast_95 naq_95 nast_96 nahz naln96 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_95) with naq_96 in H. exact H. Qed.
Definition nar_97 : cres := CK 2961 nast_96 (StartupHSMach.HSM.cutl HZ 1 naq_96).
Local Strategy expand [nar_97].
Definition nast_97 : acs := StartupHSMach.HSM.hole_st nar_97 nast_96.
Local Strategy expand [nast_97].
Definition naq_97 : plan := StartupHSMach.HSM.rest 1 naq_96.
Local Strategy expand [naq_97].
Lemma napc97 : nar_97 = CErr 4 (PHandoff HZ) nast_97.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_97)). Qed.
Lemma naln97 : StartupHSMach.HSM.lin 1 naq_96 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae97 : CK 2961 nast_96 naq_96 = CK 2960 nast_97 naq_97.
Proof. pose proof napc97 as H0. unfold nar_97 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2960 2961 None nast_96 naq_96 nast_97 nahz naln97 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_96) with naq_97 in H. exact H. Qed.
Definition nar_98 : cres := CK 2960 nast_97 (StartupHSMach.HSM.cutl HZ 1 naq_97).
Local Strategy expand [nar_98].
Definition nast_98 : acs := StartupHSMach.HSM.hole_st nar_98 nast_97.
Local Strategy expand [nast_98].
Definition naq_98 : plan := StartupHSMach.HSM.rest 1 naq_97.
Local Strategy expand [naq_98].
Lemma napc98 : nar_98 = CErr 4 (PHandoff HZ) nast_98.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_98)). Qed.
Lemma naln98 : StartupHSMach.HSM.lin 1 naq_97 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae98 : CK 2960 nast_97 naq_97 = CK 2959 nast_98 naq_98.
Proof. pose proof napc98 as H0. unfold nar_98 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2959 2960 None nast_97 naq_97 nast_98 nahz naln98 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_97) with naq_98 in H. exact H. Qed.
Definition nar_99 : cres := CK 2959 nast_98 (StartupHSMach.HSM.cutl HZ 1 naq_98).
Local Strategy expand [nar_99].
Definition nast_99 : acs := StartupHSMach.HSM.hole_st nar_99 nast_98.
Local Strategy expand [nast_99].
Definition naq_99 : plan := StartupHSMach.HSM.rest 1 naq_98.
Local Strategy expand [naq_99].
Lemma napc99 : nar_99 = CErr 4 (PHandoff HZ) nast_99.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_99)). Qed.
Lemma naln99 : StartupHSMach.HSM.lin 1 naq_98 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae99 : CK 2959 nast_98 naq_98 = CK 2958 nast_99 naq_99.
Proof. pose proof napc99 as H0. unfold nar_99 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2958 2959 None nast_98 naq_98 nast_99 nahz naln99 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_98) with naq_99 in H. exact H. Qed.
Definition nar_100 : cres := CK 2958 nast_99 (StartupHSMach.HSM.cutl HZ 1 naq_99).
Local Strategy expand [nar_100].
Definition nast_100 : acs := StartupHSMach.HSM.hole_st nar_100 nast_99.
Local Strategy expand [nast_100].
Definition naq_100 : plan := StartupHSMach.HSM.rest 1 naq_99.
Local Strategy expand [naq_100].
Lemma napc100 : nar_100 = CErr 4 (PHandoff HZ) nast_100.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_100)). Qed.
Lemma naln100 : StartupHSMach.HSM.lin 1 naq_99 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae100 : CK 2958 nast_99 naq_99 = CK 2957 nast_100 naq_100.
Proof. pose proof napc100 as H0. unfold nar_100 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2957 2958 None nast_99 naq_99 nast_100 nahz naln100 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_99) with naq_100 in H. exact H. Qed.
Definition nar_101 : cres := CK 2957 nast_100 (StartupHSMach.HSM.cutl HZ 1 naq_100).
Local Strategy expand [nar_101].
Definition nast_101 : acs := StartupHSMach.HSM.hole_st nar_101 nast_100.
Local Strategy expand [nast_101].
Definition naq_101 : plan := StartupHSMach.HSM.rest 1 naq_100.
Local Strategy expand [naq_101].
Lemma napc101 : nar_101 = CErr 4 (PHandoff HZ) nast_101.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_101)). Qed.
Lemma naln101 : StartupHSMach.HSM.lin 1 naq_100 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae101 : CK 2957 nast_100 naq_100 = CK 2956 nast_101 naq_101.
Proof. pose proof napc101 as H0. unfold nar_101 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2956 2957 None nast_100 naq_100 nast_101 nahz naln101 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_100) with naq_101 in H. exact H. Qed.
Definition nar_102 : cres := CK 2956 nast_101 (StartupHSMach.HSM.cutl HZ 1 naq_101).
Local Strategy expand [nar_102].
Definition nast_102 : acs := StartupHSMach.HSM.hole_st nar_102 nast_101.
Local Strategy expand [nast_102].
Definition naq_102 : plan := StartupHSMach.HSM.rest 1 naq_101.
Local Strategy expand [naq_102].
Lemma napc102 : nar_102 = CErr 4 (PHandoff HZ) nast_102.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_102)). Qed.
Lemma naln102 : StartupHSMach.HSM.lin 1 naq_101 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae102 : CK 2956 nast_101 naq_101 = CK 2955 nast_102 naq_102.
Proof. pose proof napc102 as H0. unfold nar_102 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2955 2956 None nast_101 naq_101 nast_102 nahz naln102 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_101) with naq_102 in H. exact H. Qed.
Definition nar_103 : cres := CK 2955 nast_102 (StartupHSMach.HSM.cutl HZ 1 naq_102).
Local Strategy expand [nar_103].
Definition nast_103 : acs := StartupHSMach.HSM.hole_st nar_103 nast_102.
Local Strategy expand [nast_103].
Definition naq_103 : plan := StartupHSMach.HSM.rest 1 naq_102.
Local Strategy expand [naq_103].
Lemma napc103 : nar_103 = CErr 4 (PHandoff HZ) nast_103.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_103)). Qed.
Lemma naln103 : StartupHSMach.HSM.lin 1 naq_102 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae103 : CK 2955 nast_102 naq_102 = CK 2954 nast_103 naq_103.
Proof. pose proof napc103 as H0. unfold nar_103 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2954 2955 None nast_102 naq_102 nast_103 nahz naln103 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_102) with naq_103 in H. exact H. Qed.
Definition nar_104 : cres := CK 2954 nast_103 (StartupHSMach.HSM.cutl HZ 1 naq_103).
Local Strategy expand [nar_104].
Definition nast_104 : acs := StartupHSMach.HSM.hole_st nar_104 nast_103.
Local Strategy expand [nast_104].
Definition naq_104 : plan := StartupHSMach.HSM.rest 1 naq_103.
Local Strategy expand [naq_104].
Lemma napc104 : nar_104 = CErr 4 (PHandoff HZ) nast_104.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_104)). Qed.
Lemma naln104 : StartupHSMach.HSM.lin 1 naq_103 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae104 : CK 2954 nast_103 naq_103 = CK 2953 nast_104 naq_104.
Proof. pose proof napc104 as H0. unfold nar_104 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2953 2954 None nast_103 naq_103 nast_104 nahz naln104 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_103) with naq_104 in H. exact H. Qed.
Definition nar_105 : cres := CK 2953 nast_104 (StartupHSMach.HSM.cutl HZ 1 naq_104).
Local Strategy expand [nar_105].
Definition nast_105 : acs := StartupHSMach.HSM.hole_st nar_105 nast_104.
Local Strategy expand [nast_105].
Definition naq_105 : plan := StartupHSMach.HSM.rest 1 naq_104.
Local Strategy expand [naq_105].
Lemma napc105 : nar_105 = CErr 4 (PHandoff HZ) nast_105.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_105)). Qed.
Lemma naln105 : StartupHSMach.HSM.lin 1 naq_104 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae105 : CK 2953 nast_104 naq_104 = CK 2952 nast_105 naq_105.
Proof. pose proof napc105 as H0. unfold nar_105 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2952 2953 None nast_104 naq_104 nast_105 nahz naln105 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_104) with naq_105 in H. exact H. Qed.
Definition nar_106 : cres := CK 2952 nast_105 (StartupHSMach.HSM.cutl HZ 1 naq_105).
Local Strategy expand [nar_106].
Definition nast_106 : acs := StartupHSMach.HSM.hole_st nar_106 nast_105.
Local Strategy expand [nast_106].
Definition naq_106 : plan := StartupHSMach.HSM.rest 1 naq_105.
Local Strategy expand [naq_106].
Lemma napc106 : nar_106 = CErr 4 (PHandoff HZ) nast_106.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_106)). Qed.
Lemma naln106 : StartupHSMach.HSM.lin 1 naq_105 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae106 : CK 2952 nast_105 naq_105 = CK 2951 nast_106 naq_106.
Proof. pose proof napc106 as H0. unfold nar_106 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2951 2952 None nast_105 naq_105 nast_106 nahz naln106 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_105) with naq_106 in H. exact H. Qed.
Definition nar_107 : cres := CK 2951 nast_106 (StartupHSMach.HSM.cutl HZ 1 naq_106).
Local Strategy expand [nar_107].
Definition nast_107 : acs := StartupHSMach.HSM.hole_st nar_107 nast_106.
Local Strategy expand [nast_107].
Definition naq_107 : plan := StartupHSMach.HSM.rest 1 naq_106.
Local Strategy expand [naq_107].
Lemma napc107 : nar_107 = CErr 4 (PHandoff HZ) nast_107.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_107)). Qed.
Lemma naln107 : StartupHSMach.HSM.lin 1 naq_106 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae107 : CK 2951 nast_106 naq_106 = CK 2950 nast_107 naq_107.
Proof. pose proof napc107 as H0. unfold nar_107 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2950 2951 None nast_106 naq_106 nast_107 nahz naln107 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_106) with naq_107 in H. exact H. Qed.
Definition nar_108 : cres := CK 2950 nast_107 (StartupHSMach.HSM.cutl HZ 1 naq_107).
Local Strategy expand [nar_108].
Definition nast_108 : acs := StartupHSMach.HSM.hole_st nar_108 nast_107.
Local Strategy expand [nast_108].
Definition naq_108 : plan := StartupHSMach.HSM.rest 1 naq_107.
Local Strategy expand [naq_108].
Lemma napc108 : nar_108 = CErr 4 (PHandoff HZ) nast_108.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_108)). Qed.
Lemma naln108 : StartupHSMach.HSM.lin 1 naq_107 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae108 : CK 2950 nast_107 naq_107 = CK 2949 nast_108 naq_108.
Proof. pose proof napc108 as H0. unfold nar_108 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2949 2950 None nast_107 naq_107 nast_108 nahz naln108 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_107) with naq_108 in H. exact H. Qed.
Definition nar_109 : cres := CK 2949 nast_108 (StartupHSMach.HSM.cutl HZ 1 naq_108).
Local Strategy expand [nar_109].
Definition nast_109 : acs := StartupHSMach.HSM.hole_st nar_109 nast_108.
Local Strategy expand [nast_109].
Definition naq_109 : plan := StartupHSMach.HSM.rest 1 naq_108.
Local Strategy expand [naq_109].
Lemma napc109 : nar_109 = CErr 4 (PHandoff HZ) nast_109.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_109)). Qed.
Lemma naln109 : StartupHSMach.HSM.lin 1 naq_108 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae109 : CK 2949 nast_108 naq_108 = CK 2948 nast_109 naq_109.
Proof. pose proof napc109 as H0. unfold nar_109 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2948 2949 None nast_108 naq_108 nast_109 nahz naln109 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_108) with naq_109 in H. exact H. Qed.
Definition nar_110 : cres := CK 2948 nast_109 (StartupHSMach.HSM.cutl HZ 1 naq_109).
Local Strategy expand [nar_110].
Definition nast_110 : acs := StartupHSMach.HSM.hole_st nar_110 nast_109.
Local Strategy expand [nast_110].
Definition naq_110 : plan := StartupHSMach.HSM.rest 1 naq_109.
Local Strategy expand [naq_110].
Lemma napc110 : nar_110 = CErr 4 (PHandoff HZ) nast_110.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_110)). Qed.
Lemma naln110 : StartupHSMach.HSM.lin 1 naq_109 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae110 : CK 2948 nast_109 naq_109 = CK 2947 nast_110 naq_110.
Proof. pose proof napc110 as H0. unfold nar_110 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2947 2948 None nast_109 naq_109 nast_110 nahz naln110 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_109) with naq_110 in H. exact H. Qed.
Definition nar_111 : cres := CK 2947 nast_110 (StartupHSMach.HSM.cutl HZ 1 naq_110).
Local Strategy expand [nar_111].
Definition nast_111 : acs := StartupHSMach.HSM.hole_st nar_111 nast_110.
Local Strategy expand [nast_111].
Definition naq_111 : plan := StartupHSMach.HSM.rest 1 naq_110.
Local Strategy expand [naq_111].
Lemma napc111 : nar_111 = CErr 4 (PHandoff HZ) nast_111.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_111)). Qed.
Lemma naln111 : StartupHSMach.HSM.lin 1 naq_110 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae111 : CK 2947 nast_110 naq_110 = CK 2946 nast_111 naq_111.
Proof. pose proof napc111 as H0. unfold nar_111 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2946 2947 None nast_110 naq_110 nast_111 nahz naln111 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_110) with naq_111 in H. exact H. Qed.
Definition nar_112 : cres := CK 2946 nast_111 (StartupHSMach.HSM.cutl HZ 1 naq_111).
Local Strategy expand [nar_112].
Definition nast_112 : acs := StartupHSMach.HSM.hole_st nar_112 nast_111.
Local Strategy expand [nast_112].
Definition naq_112 : plan := StartupHSMach.HSM.rest 1 naq_111.
Local Strategy expand [naq_112].
Lemma napc112 : nar_112 = CErr 4 (PHandoff HZ) nast_112.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_112)). Qed.
Lemma naln112 : StartupHSMach.HSM.lin 1 naq_111 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae112 : CK 2946 nast_111 naq_111 = CK 2945 nast_112 naq_112.
Proof. pose proof napc112 as H0. unfold nar_112 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2945 2946 None nast_111 naq_111 nast_112 nahz naln112 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_111) with naq_112 in H. exact H. Qed.
Definition nar_113 : cres := CK 2945 nast_112 (StartupHSMach.HSM.cutl HZ 1 naq_112).
Local Strategy expand [nar_113].
Definition nast_113 : acs := StartupHSMach.HSM.hole_st nar_113 nast_112.
Local Strategy expand [nast_113].
Definition naq_113 : plan := StartupHSMach.HSM.rest 1 naq_112.
Local Strategy expand [naq_113].
Lemma napc113 : nar_113 = CErr 4 (PHandoff HZ) nast_113.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_113)). Qed.
Lemma naln113 : StartupHSMach.HSM.lin 1 naq_112 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae113 : CK 2945 nast_112 naq_112 = CK 2944 nast_113 naq_113.
Proof. pose proof napc113 as H0. unfold nar_113 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2944 2945 None nast_112 naq_112 nast_113 nahz naln113 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_112) with naq_113 in H. exact H. Qed.
Definition nar_114 : cres := CK 2944 nast_113 (StartupHSMach.HSM.cutl HZ 1 naq_113).
Local Strategy expand [nar_114].
Definition nast_114 : acs := StartupHSMach.HSM.hole_st nar_114 nast_113.
Local Strategy expand [nast_114].
Definition naq_114 : plan := StartupHSMach.HSM.rest 1 naq_113.
Local Strategy expand [naq_114].
Lemma napc114 : nar_114 = CErr 4 (PHandoff HZ) nast_114.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_114)). Qed.
Lemma naln114 : StartupHSMach.HSM.lin 1 naq_113 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae114 : CK 2944 nast_113 naq_113 = CK 2943 nast_114 naq_114.
Proof. pose proof napc114 as H0. unfold nar_114 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2943 2944 None nast_113 naq_113 nast_114 nahz naln114 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_113) with naq_114 in H. exact H. Qed.
Definition nar_115 : cres := CK 2943 nast_114 (StartupHSMach.HSM.cutl HZ 1 naq_114).
Local Strategy expand [nar_115].
Definition nast_115 : acs := StartupHSMach.HSM.hole_st nar_115 nast_114.
Local Strategy expand [nast_115].
Definition naq_115 : plan := StartupHSMach.HSM.rest 1 naq_114.
Local Strategy expand [naq_115].
Lemma napc115 : nar_115 = CErr 4 (PHandoff HZ) nast_115.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_115)). Qed.
Lemma naln115 : StartupHSMach.HSM.lin 1 naq_114 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae115 : CK 2943 nast_114 naq_114 = CK 2942 nast_115 naq_115.
Proof. pose proof napc115 as H0. unfold nar_115 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2942 2943 None nast_114 naq_114 nast_115 nahz naln115 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_114) with naq_115 in H. exact H. Qed.
Definition nar_116 : cres := CK 2942 nast_115 (StartupHSMach.HSM.cutl HZ 1 naq_115).
Local Strategy expand [nar_116].
Definition nast_116 : acs := StartupHSMach.HSM.hole_st nar_116 nast_115.
Local Strategy expand [nast_116].
Definition naq_116 : plan := StartupHSMach.HSM.rest 1 naq_115.
Local Strategy expand [naq_116].
Lemma napc116 : nar_116 = CErr 4 (PHandoff HZ) nast_116.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_116)). Qed.
Lemma naln116 : StartupHSMach.HSM.lin 1 naq_115 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae116 : CK 2942 nast_115 naq_115 = CK 2941 nast_116 naq_116.
Proof. pose proof napc116 as H0. unfold nar_116 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2941 2942 None nast_115 naq_115 nast_116 nahz naln116 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_115) with naq_116 in H. exact H. Qed.
Definition nar_117 : cres := CK 2941 nast_116 (StartupHSMach.HSM.cutl HZ 1 naq_116).
Local Strategy expand [nar_117].
Definition nast_117 : acs := StartupHSMach.HSM.hole_st nar_117 nast_116.
Local Strategy expand [nast_117].
Definition naq_117 : plan := StartupHSMach.HSM.rest 1 naq_116.
Local Strategy expand [naq_117].
Lemma napc117 : nar_117 = CErr 4 (PHandoff HZ) nast_117.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_117)). Qed.
Lemma naln117 : StartupHSMach.HSM.lin 1 naq_116 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae117 : CK 2941 nast_116 naq_116 = CK 2940 nast_117 naq_117.
Proof. pose proof napc117 as H0. unfold nar_117 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2940 2941 None nast_116 naq_116 nast_117 nahz naln117 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_116) with naq_117 in H. exact H. Qed.
Definition nar_118 : cres := CK 2940 nast_117 (StartupHSMach.HSM.cutl HZ 1 naq_117).
Local Strategy expand [nar_118].
Definition nast_118 : acs := StartupHSMach.HSM.hole_st nar_118 nast_117.
Local Strategy expand [nast_118].
Definition naq_118 : plan := StartupHSMach.HSM.rest 1 naq_117.
Local Strategy expand [naq_118].
Lemma napc118 : nar_118 = CErr 4 (PHandoff HZ) nast_118.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_118)). Qed.
Lemma naln118 : StartupHSMach.HSM.lin 1 naq_117 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae118 : CK 2940 nast_117 naq_117 = CK 2939 nast_118 naq_118.
Proof. pose proof napc118 as H0. unfold nar_118 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2939 2940 None nast_117 naq_117 nast_118 nahz naln118 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_117) with naq_118 in H. exact H. Qed.
Definition nar_119 : cres := CK 2939 nast_118 (StartupHSMach.HSM.cutl HZ 1 naq_118).
Local Strategy expand [nar_119].
Definition nast_119 : acs := StartupHSMach.HSM.hole_st nar_119 nast_118.
Local Strategy expand [nast_119].
Definition naq_119 : plan := StartupHSMach.HSM.rest 1 naq_118.
Local Strategy expand [naq_119].
Lemma napc119 : nar_119 = CErr 4 (PHandoff HZ) nast_119.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_119)). Qed.
Lemma naln119 : StartupHSMach.HSM.lin 1 naq_118 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae119 : CK 2939 nast_118 naq_118 = CK 2938 nast_119 naq_119.
Proof. pose proof napc119 as H0. unfold nar_119 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2938 2939 None nast_118 naq_118 nast_119 nahz naln119 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_118) with naq_119 in H. exact H. Qed.
Definition nar_120 : cres := CK 2938 nast_119 (StartupHSMach.HSM.cutl HZ 1 naq_119).
Local Strategy expand [nar_120].
Definition nast_120 : acs := StartupHSMach.HSM.hole_st nar_120 nast_119.
Local Strategy expand [nast_120].
Definition naq_120 : plan := StartupHSMach.HSM.rest 1 naq_119.
Local Strategy expand [naq_120].
Lemma napc120 : nar_120 = CErr 4 (PHandoff HZ) nast_120.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_120)). Qed.
Lemma naln120 : StartupHSMach.HSM.lin 1 naq_119 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae120 : CK 2938 nast_119 naq_119 = CK 2937 nast_120 naq_120.
Proof. pose proof napc120 as H0. unfold nar_120 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2937 2938 None nast_119 naq_119 nast_120 nahz naln120 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_119) with naq_120 in H. exact H. Qed.
Definition nar_121 : cres := CK 2937 nast_120 (StartupHSMach.HSM.cutl HZ 1 naq_120).
Local Strategy expand [nar_121].
Definition nast_121 : acs := StartupHSMach.HSM.hole_st nar_121 nast_120.
Local Strategy expand [nast_121].
Definition naq_121 : plan := StartupHSMach.HSM.rest 1 naq_120.
Local Strategy expand [naq_121].
Lemma napc121 : nar_121 = CErr 4 (PHandoff HZ) nast_121.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_121)). Qed.
Lemma naln121 : StartupHSMach.HSM.lin 1 naq_120 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae121 : CK 2937 nast_120 naq_120 = CK 2936 nast_121 naq_121.
Proof. pose proof napc121 as H0. unfold nar_121 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2936 2937 None nast_120 naq_120 nast_121 nahz naln121 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_120) with naq_121 in H. exact H. Qed.
Definition nar_122 : cres := CK 2936 nast_121 (StartupHSMach.HSM.cutl HZ 1 naq_121).
Local Strategy expand [nar_122].
Definition nast_122 : acs := StartupHSMach.HSM.hole_st nar_122 nast_121.
Local Strategy expand [nast_122].
Definition naq_122 : plan := StartupHSMach.HSM.rest 1 naq_121.
Local Strategy expand [naq_122].
Lemma napc122 : nar_122 = CErr 4 (PHandoff HZ) nast_122.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_122)). Qed.
Lemma naln122 : StartupHSMach.HSM.lin 1 naq_121 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae122 : CK 2936 nast_121 naq_121 = CK 2935 nast_122 naq_122.
Proof. pose proof napc122 as H0. unfold nar_122 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2935 2936 None nast_121 naq_121 nast_122 nahz naln122 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_121) with naq_122 in H. exact H. Qed.
Lemma nahq2 : naq_122 = PHandoff (StartupHSMach.HSM.leaf_h naq_122).
Proof. vm_cast_no_check (@eq_refl plan naq_122). Qed.
Definition nach_2 : acs := StartupHSMach.HSM.opt_st (HSr (StartupHSMach.HSM.leaf_h naq_122)) nast_122.
Local Strategy expand [nach_2].
Lemma nahh2 : HSr (StartupHSMach.HSM.leaf_h naq_122) = Some nach_2.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some nach_2)). Qed.
Lemma nahp2 : StartupHSMach.HSM.ent_pre nast_122 (Some nach_2) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_0 : StartupHSMach.HSM.ent_win nast_122 (Some nach_2) 0 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_1 : StartupHSMach.HSM.ent_win nast_122 (Some nach_2) 1 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_2 : StartupHSMach.HSM.ent_win nast_122 (Some nach_2) 2 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_3 : StartupHSMach.HSM.ent_win nast_122 (Some nach_2) 3 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_4 : StartupHSMach.HSM.ent_win nast_122 (Some nach_2) 4 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_5 : StartupHSMach.HSM.ent_win nast_122 (Some nach_2) 5 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_6 : StartupHSMach.HSM.ent_win nast_122 (Some nach_2) 6 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_7 : StartupHSMach.HSM.ent_win nast_122 (Some nach_2) 7 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_8 : StartupHSMach.HSM.ent_win nast_122 (Some nach_2) 8 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_9 : StartupHSMach.HSM.ent_win nast_122 (Some nach_2) 9 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_10 : StartupHSMach.HSM.ent_win nast_122 (Some nach_2) 10 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_11 : StartupHSMach.HSM.ent_win nast_122 (Some nach_2) 11 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_12 : StartupHSMach.HSM.ent_win nast_122 (Some nach_2) 12 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_13 : StartupHSMach.HSM.ent_win nast_122 (Some nach_2) 13 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_14 : StartupHSMach.HSM.ent_win nast_122 (Some nach_2) 14 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_15 : StartupHSMach.HSM.ent_win nast_122 (Some nach_2) 15 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naha2 : forallb (fun b => b) (map (fun i => StartupHSMach.HSM.ent_win nast_122 (Some nach_2) i 16) (seq 0 16)) = true.
Proof. cbn [seq map forallb]. rewrite nahw2_0, nahw2_1, nahw2_2, nahw2_3, nahw2_4, nahw2_5, nahw2_6, nahw2_7, nahw2_8, nahw2_9, nahw2_10, nahw2_11, nahw2_12, nahw2_13, nahw2_14, nahw2_15. reflexivity. Qed.
Lemma nalf2 : CK 2935 nast_122 naq_122 = COk (AsanStartupCertNCm.NCM.lf_sh naq_122).
Proof. refine (eq_trans (f_equal (fun p => CK 2935 nast_122 p) nahq2) _). refine (eq_trans (AsanStartupCertN2k.N2K.leaf_ok ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2934 nast_122 (StartupHSMach.HSM.leaf_h naq_122) nach_2 16 eq_refl nahh2 nahp2 naha2) _). vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh naq_122))). Qed.
Definition nar_123 : cres := CK 2999 nasb_1 (StartupHSMach.HSM.cutl HZ 1 naqb_1).
Local Strategy expand [nar_123].
Definition nast_123 : acs := StartupHSMach.HSM.hole_st nar_123 nasb_1.
Local Strategy expand [nast_123].
Definition naq_123 : plan := StartupHSMach.HSM.rest 1 naqb_1.
Local Strategy expand [naq_123].
Lemma napc123 : nar_123 = CErr 4 (PHandoff HZ) nast_123.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_123)). Qed.
Lemma naln123 : StartupHSMach.HSM.lin 1 naqb_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae123 : CK 2999 nasb_1 naqb_1 = CK 2998 nast_123 naq_123.
Proof. pose proof napc123 as H0. unfold nar_123 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2998 2999 None nasb_1 naqb_1 nast_123 nahz naln123 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naqb_1) with naq_123 in H. exact H. Qed.
Definition nar_124 : cres := CK 2998 nast_123 (StartupHSMach.HSM.cutl HZ 1 naq_123).
Local Strategy expand [nar_124].
Definition nast_124 : acs := StartupHSMach.HSM.hole_st nar_124 nast_123.
Local Strategy expand [nast_124].
Definition naq_124 : plan := StartupHSMach.HSM.rest 1 naq_123.
Local Strategy expand [naq_124].
Lemma napc124 : nar_124 = CErr 4 (PHandoff HZ) nast_124.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_124)). Qed.
Lemma naln124 : StartupHSMach.HSM.lin 1 naq_123 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae124 : CK 2998 nast_123 naq_123 = CK 2997 nast_124 naq_124.
Proof. pose proof napc124 as H0. unfold nar_124 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2997 2998 None nast_123 naq_123 nast_124 nahz naln124 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_123) with naq_124 in H. exact H. Qed.
Definition nar_125 : cres := CK 2997 nast_124 (StartupHSMach.HSM.cutl HZ 1 naq_124).
Local Strategy expand [nar_125].
Definition nast_125 : acs := StartupHSMach.HSM.hole_st nar_125 nast_124.
Local Strategy expand [nast_125].
Definition naq_125 : plan := StartupHSMach.HSM.rest 1 naq_124.
Local Strategy expand [naq_125].
Lemma napc125 : nar_125 = CErr 4 (PHandoff HZ) nast_125.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_125)). Qed.
Lemma naln125 : StartupHSMach.HSM.lin 1 naq_124 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae125 : CK 2997 nast_124 naq_124 = CK 2996 nast_125 naq_125.
Proof. pose proof napc125 as H0. unfold nar_125 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2996 2997 None nast_124 naq_124 nast_125 nahz naln125 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_124) with naq_125 in H. exact H. Qed.
Definition nar_126 : cres := CK 2996 nast_125 (StartupHSMach.HSM.cutl HZ 1 naq_125).
Local Strategy expand [nar_126].
Definition nast_126 : acs := StartupHSMach.HSM.hole_st nar_126 nast_125.
Local Strategy expand [nast_126].
Definition naq_126 : plan := StartupHSMach.HSM.rest 1 naq_125.
Local Strategy expand [naq_126].
Lemma napc126 : nar_126 = CErr 4 (PHandoff HZ) nast_126.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_126)). Qed.
Lemma naln126 : StartupHSMach.HSM.lin 1 naq_125 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae126 : CK 2996 nast_125 naq_125 = CK 2995 nast_126 naq_126.
Proof. pose proof napc126 as H0. unfold nar_126 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2995 2996 None nast_125 naq_125 nast_126 nahz naln126 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_125) with naq_126 in H. exact H. Qed.
Definition nar_127 : cres := CK 2995 nast_126 (StartupHSMach.HSM.cutl HZ 1 naq_126).
Local Strategy expand [nar_127].
Definition nast_127 : acs := StartupHSMach.HSM.hole_st nar_127 nast_126.
Local Strategy expand [nast_127].
Definition naq_127 : plan := StartupHSMach.HSM.rest 1 naq_126.
Local Strategy expand [naq_127].
Lemma napc127 : nar_127 = CErr 4 (PHandoff HZ) nast_127.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_127)). Qed.
Lemma naln127 : StartupHSMach.HSM.lin 1 naq_126 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae127 : CK 2995 nast_126 naq_126 = CK 2994 nast_127 naq_127.
Proof. pose proof napc127 as H0. unfold nar_127 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2994 2995 None nast_126 naq_126 nast_127 nahz naln127 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_126) with naq_127 in H. exact H. Qed.
Definition nar_128 : cres := CK 2994 nast_127 (StartupHSMach.HSM.cutl HZ 1 naq_127).
Local Strategy expand [nar_128].
Definition nast_128 : acs := StartupHSMach.HSM.hole_st nar_128 nast_127.
Local Strategy expand [nast_128].
Definition naq_128 : plan := StartupHSMach.HSM.rest 1 naq_127.
Local Strategy expand [naq_128].
Lemma napc128 : nar_128 = CErr 4 (PHandoff HZ) nast_128.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_128)). Qed.
Lemma naln128 : StartupHSMach.HSM.lin 1 naq_127 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae128 : CK 2994 nast_127 naq_127 = CK 2993 nast_128 naq_128.
Proof. pose proof napc128 as H0. unfold nar_128 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2993 2994 None nast_127 naq_127 nast_128 nahz naln128 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_127) with naq_128 in H. exact H. Qed.
Definition nar_129 : cres := CK 2993 nast_128 (StartupHSMach.HSM.cutl HZ 1 naq_128).
Local Strategy expand [nar_129].
Definition nast_129 : acs := StartupHSMach.HSM.hole_st nar_129 nast_128.
Local Strategy expand [nast_129].
Definition naq_129 : plan := StartupHSMach.HSM.rest 1 naq_128.
Local Strategy expand [naq_129].
Lemma napc129 : nar_129 = CErr 4 (PHandoff HZ) nast_129.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_129)). Qed.
Lemma naln129 : StartupHSMach.HSM.lin 1 naq_128 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae129 : CK 2993 nast_128 naq_128 = CK 2992 nast_129 naq_129.
Proof. pose proof napc129 as H0. unfold nar_129 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2992 2993 None nast_128 naq_128 nast_129 nahz naln129 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_128) with naq_129 in H. exact H. Qed.
Definition nar_130 : cres := CK 2992 nast_129 (StartupHSMach.HSM.cutl HZ 1 naq_129).
Local Strategy expand [nar_130].
Definition nast_130 : acs := StartupHSMach.HSM.hole_st nar_130 nast_129.
Local Strategy expand [nast_130].
Definition naq_130 : plan := StartupHSMach.HSM.rest 1 naq_129.
Local Strategy expand [naq_130].
Lemma napc130 : nar_130 = CErr 4 (PHandoff HZ) nast_130.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_130)). Qed.
Lemma naln130 : StartupHSMach.HSM.lin 1 naq_129 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae130 : CK 2992 nast_129 naq_129 = CK 2991 nast_130 naq_130.
Proof. pose proof napc130 as H0. unfold nar_130 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2991 2992 None nast_129 naq_129 nast_130 nahz naln130 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_129) with naq_130 in H. exact H. Qed.
Definition nar_131 : cres := CK 2991 nast_130 (StartupHSMach.HSM.cutl HZ 1 naq_130).
Local Strategy expand [nar_131].
Definition nast_131 : acs := StartupHSMach.HSM.hole_st nar_131 nast_130.
Local Strategy expand [nast_131].
Definition naq_131 : plan := StartupHSMach.HSM.rest 1 naq_130.
Local Strategy expand [naq_131].
Lemma napc131 : nar_131 = CErr 4 (PHandoff HZ) nast_131.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_131)). Qed.
Lemma naln131 : StartupHSMach.HSM.lin 1 naq_130 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae131 : CK 2991 nast_130 naq_130 = CK 2990 nast_131 naq_131.
Proof. pose proof napc131 as H0. unfold nar_131 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2990 2991 None nast_130 naq_130 nast_131 nahz naln131 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_130) with naq_131 in H. exact H. Qed.
Definition nar_132 : cres := CK 2990 nast_131 (StartupHSMach.HSM.cutl HZ 1 naq_131).
Local Strategy expand [nar_132].
Definition nast_132 : acs := StartupHSMach.HSM.hole_st nar_132 nast_131.
Local Strategy expand [nast_132].
Definition naq_132 : plan := StartupHSMach.HSM.rest 1 naq_131.
Local Strategy expand [naq_132].
Lemma napc132 : nar_132 = CErr 4 (PHandoff HZ) nast_132.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_132)). Qed.
Lemma naln132 : StartupHSMach.HSM.lin 1 naq_131 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae132 : CK 2990 nast_131 naq_131 = CK 2989 nast_132 naq_132.
Proof. pose proof napc132 as H0. unfold nar_132 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2989 2990 None nast_131 naq_131 nast_132 nahz naln132 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_131) with naq_132 in H. exact H. Qed.
Definition nar_133 : cres := CK 2989 nast_132 (StartupHSMach.HSM.cutl HZ 1 naq_132).
Local Strategy expand [nar_133].
Definition nast_133 : acs := StartupHSMach.HSM.hole_st nar_133 nast_132.
Local Strategy expand [nast_133].
Definition naq_133 : plan := StartupHSMach.HSM.rest 1 naq_132.
Local Strategy expand [naq_133].
Lemma napc133 : nar_133 = CErr 4 (PHandoff HZ) nast_133.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_133)). Qed.
Lemma naln133 : StartupHSMach.HSM.lin 1 naq_132 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae133 : CK 2989 nast_132 naq_132 = CK 2988 nast_133 naq_133.
Proof. pose proof napc133 as H0. unfold nar_133 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2988 2989 None nast_132 naq_132 nast_133 nahz naln133 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_132) with naq_133 in H. exact H. Qed.
Definition nabc_134 := StartupHSRunCut.RCUT.rcut_bc nast_133.
Local Strategy expand [nabc_134].
Definition nakx_134 := StartupHSRunCut.RCUT.rcut_kx nast_133.
Local Strategy expand [nakx_134].
Definition nal_134_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_134 nakx_134 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_133 ++ STOPS BOTH) 200 (StartupHSRunCut.RCUT.rcut_start nast_133).
Local Strategy expand [nal_134_1].
Lemma naw134_1 : AsanStartupCertNCm.NCM.warm_rcl nal_134_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_134_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_134 nakx_134 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_133 ++ STOPS BOTH) 200 nal_134_1.
Local Strategy expand [nal_134_2].
Lemma naw134_2 : AsanStartupCertNCm.NCM.warm_rcl nal_134_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_134_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_134 nakx_134 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_133 ++ STOPS BOTH) 200 nal_134_2.
Local Strategy expand [nal_134_3].
Lemma naw134_3 : AsanStartupCertNCm.NCM.warm_rcl nal_134_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_134_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_134 nakx_134 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_133 ++ STOPS BOTH) 200 nal_134_3.
Local Strategy expand [nal_134_4].
Lemma naw134_4 : AsanStartupCertNCm.NCM.warm_rcl nal_134_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_134_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_134 nakx_134 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_133 ++ STOPS BOTH) 200 nal_134_4.
Local Strategy expand [nal_134_5].
Lemma naw134_5 : AsanStartupCertNCm.NCM.warm_rcl nal_134_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_134 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_134 nakx_134 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_133 ++ STOPS BOTH) (BF - (200 + (200 + (200 + (200 + (200)))))%nat) nal_134_5.
Local Strategy expand [nafs_134].
Lemma nawf134 : StartupHSMach.HSM.warm_ss nafs_134 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_134 : list sentry := StartupHSMach.HSM.cl_log nafs_134.
Local Strategy expand [nalg_134].
Lemma nawg134 : StartupHSMach.HSM.warm_list nalg_134 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_134_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_134_8].
Definition naxc_134_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_134 (StartupHSMach.HSM.win nalg_134 7 8 (length nalg_134)) naxc_134_8.
Local Strategy expand [naxc_134_7].
Lemma nawx134_7 : StartupHSMach.HSM.warm_pair naxc_134_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_134_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_134 (StartupHSMach.HSM.win nalg_134 6 8 (length nalg_134)) naxc_134_7.
Local Strategy expand [naxc_134_6].
Lemma nawx134_6 : StartupHSMach.HSM.warm_pair naxc_134_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_134_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_134 (StartupHSMach.HSM.win nalg_134 5 8 (length nalg_134)) naxc_134_6.
Local Strategy expand [naxc_134_5].
Lemma nawx134_5 : StartupHSMach.HSM.warm_pair naxc_134_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_134_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_134 (StartupHSMach.HSM.win nalg_134 4 8 (length nalg_134)) naxc_134_5.
Local Strategy expand [naxc_134_4].
Lemma nawx134_4 : StartupHSMach.HSM.warm_pair naxc_134_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_134_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_134 (StartupHSMach.HSM.win nalg_134 3 8 (length nalg_134)) naxc_134_4.
Local Strategy expand [naxc_134_3].
Lemma nawx134_3 : StartupHSMach.HSM.warm_pair naxc_134_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_134_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_134 (StartupHSMach.HSM.win nalg_134 2 8 (length nalg_134)) naxc_134_3.
Local Strategy expand [naxc_134_2].
Lemma nawx134_2 : StartupHSMach.HSM.warm_pair naxc_134_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_134_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_134 (StartupHSMach.HSM.win nalg_134 1 8 (length nalg_134)) naxc_134_2.
Local Strategy expand [naxc_134_1].
Lemma nawx134_1 : StartupHSMach.HSM.warm_pair naxc_134_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_134_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_134 (StartupHSMach.HSM.win nalg_134 0 8 (length nalg_134)) naxc_134_1.
Local Strategy expand [naxc_134_0].
Lemma nawx134_0 : StartupHSMach.HSM.warm_pair naxc_134_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE134 : AxSymExec3B.AX2B.mk_stxs nabc_134 nalg_134 AxSymExec3B.AX2B.nt_empty = naxc_134_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_134 nalg_134 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_134 := StartupHSMach.HSM.cl_scan nabc_134 nafs_134 naxc_134_0.
Local Strategy expand [nasc_134].
Lemma naws134 : StartupHSMach.HSM.warm_pair nasc_134 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_134 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_134)) (fst naxc_134_0).
Local Strategy expand [nagl_134].
Lemma nawl134 : AsanStartupCertN2k.N2K.warm_pt nagl_134 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_134_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_134 (fst naxc_134_0) nagl_134 (StartupHSMach.HSM.win (s_know nafs_134) 0 4 (length (s_know nafs_134))) (StartupHSMach.HSM.win (fst (fst nasc_134)) 0 4 (length (s_know nafs_134))).
Local Strategy expand [naen_134_0].
Lemma nawe134_0 : StartupHSMach.HSM.warm_list naen_134_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_134_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_134 (fst naxc_134_0) nagl_134 (StartupHSMach.HSM.win (s_know nafs_134) 1 4 (length (s_know nafs_134))) (StartupHSMach.HSM.win (fst (fst nasc_134)) 1 4 (length (s_know nafs_134))).
Local Strategy expand [naen_134_1].
Lemma nawe134_1 : StartupHSMach.HSM.warm_list naen_134_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_134_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_134 (fst naxc_134_0) nagl_134 (StartupHSMach.HSM.win (s_know nafs_134) 2 4 (length (s_know nafs_134))) (StartupHSMach.HSM.win (fst (fst nasc_134)) 2 4 (length (s_know nafs_134))).
Local Strategy expand [naen_134_2].
Lemma nawe134_2 : StartupHSMach.HSM.warm_list naen_134_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_134_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_134 (fst naxc_134_0) nagl_134 (StartupHSMach.HSM.win (s_know nafs_134) 3 4 (length (s_know nafs_134))) (StartupHSMach.HSM.win (fst (fst nasc_134)) 3 4 (length (s_know nafs_134))).
Local Strategy expand [naen_134_3].
Lemma nawe134_3 : StartupHSMach.HSM.warm_list naen_134_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_134 : list kentry := concat [naen_134_0; naen_134_1; naen_134_2; naen_134_3].
Local Strategy expand [naen_134].
Lemma naeE134 : AxSymExec3B.AX2B.entriesG nabc_134 (fst naxc_134_0) nagl_134 (s_know nafs_134) (fst (fst nasc_134)) = naen_134.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_134 (fst naxc_134_0) nagl_134 (s_know nafs_134) (fst (fst nasc_134)) 4 eq_refl). reflexivity. Qed.
Definition nast_134 : acs := StartupHSMach.HSM.cl_mk 394 nast_133 nafs_134 (StartupHSMach.HSM.cl_kn nafs_134 nalg_134 (StartupHSMach.HSM.cl_sp nabc_134 naxc_134_0) naen_134).
Local Strategy expand [nast_134].
Lemma nawa134 : StartupHSMach.HSM.warm_acs nast_134 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_134 : plan := StartupHSMach.HSM.rest 1 naq_133.
Local Strategy expand [naq_134].
Lemma nagE134 : StartupHSMach.HSM.cl_log nafs_134 = nalg_134.
Proof. exact eq_refl. Qed.
Lemma naxF134 : StartupHSMach.HSM.cl_stx nabc_134 nalg_134 = naxc_134_0.
Proof. exact naxE134. Qed.
Lemma nasE134 : StartupHSMach.HSM.cl_scan nabc_134 nafs_134 naxc_134_0 = nasc_134.
Proof. exact eq_refl. Qed.
Lemma nalE134 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_134)) (fst naxc_134_0) = nagl_134.
Proof. exact eq_refl. Qed.
Lemma naeF134 : StartupHSMach.HSM.cl_en nabc_134 nafs_134 naxc_134_0 (StartupHSMach.HSM.cl_scan nabc_134 nafs_134 naxc_134_0) = naen_134.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE134. rewrite nalE134. exact naeE134. Qed.
Lemma nacc134 : StartupHSRunCut.RCUT.rcut_close 394 nabc_134 nast_133 nafs_134 = Some nast_134.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 394 nabc_134 nast_133 nafs_134). rewrite nagE134. rewrite naxF134. rewrite naeF134. exact eq_refl. Qed.
Lemma nara134 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_134 nakx_134 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_133 ++ STOPS BOTH) (200 + (200 + (200 + (200 + (200)))))%nat (StartupHSRunCut.RCUT.rcut_start nast_133) = nal_134_5.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_134_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_134_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_134_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_134_4; reflexivity|]. unfold nal_134_5; reflexivity. Qed.
Lemma nabk134 : StartupHSRunCut.RCUT.rcut_bc nast_133 = nabc_134.
Proof. unfold nabc_134. reflexivity. Qed.
Lemma nakk134 : StartupHSRunCut.RCUT.rcut_kx nast_133 = nakx_134.
Proof. unfold nakx_134. reflexivity. Qed.
Lemma naqr134 : naq_133 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_133) (AsanStartupCertNCm.NCM.pr_k naq_133).
Proof. vm_cast_no_check (@eq_refl plan naq_133). Qed.
Lemma nafk134 : fresh_ok 394 nast_133 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq134 : Nat.leb (200 + (200 + (200 + (200 + (200)))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae134 : CK 2988 nast_133 naq_133 = CK 2987 nast_134 naq_134.
Proof. pose proof nacc134 as H0. unfold nafs_134 in H0. refine (eq_trans (f_equal (fun p => CK 2988 nast_133 p) naqr134) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2987 nast_133 (AsanStartupCertNCm.NCM.pr_stops naq_133) (AsanStartupCertNCm.NCM.pr_k naq_133) (200 + (200 + (200 + (200 + (200)))))%nat nabc_134 nakx_134 nal_134_5 nast_134 nabk134 nakk134 nafk134 nalq134 nara134 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_133) with naq_134 in H. exact H. Qed.
Definition nar_135 : cres := CK 2987 nast_134 (StartupHSMach.HSM.cutl HZ 1 naq_134).
Local Strategy expand [nar_135].
Definition nast_135 : acs := StartupHSMach.HSM.hole_st nar_135 nast_134.
Local Strategy expand [nast_135].
Definition naq_135 : plan := StartupHSMach.HSM.rest 1 naq_134.
Local Strategy expand [naq_135].
Lemma napc135 : nar_135 = CErr 4 (PHandoff HZ) nast_135.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_135)). Qed.
Lemma naln135 : StartupHSMach.HSM.lin 1 naq_134 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae135 : CK 2987 nast_134 naq_134 = CK 2986 nast_135 naq_135.
Proof. pose proof napc135 as H0. unfold nar_135 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2986 2987 None nast_134 naq_134 nast_135 nahz naln135 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_134) with naq_135 in H. exact H. Qed.
Definition nar_136 : cres := CK 2986 nast_135 (StartupHSMach.HSM.cutl HZ 1 naq_135).
Local Strategy expand [nar_136].
Definition nast_136 : acs := StartupHSMach.HSM.hole_st nar_136 nast_135.
Local Strategy expand [nast_136].
Definition naq_136 : plan := StartupHSMach.HSM.rest 1 naq_135.
Local Strategy expand [naq_136].
Lemma napc136 : nar_136 = CErr 4 (PHandoff HZ) nast_136.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_136)). Qed.
Lemma naln136 : StartupHSMach.HSM.lin 1 naq_135 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae136 : CK 2986 nast_135 naq_135 = CK 2985 nast_136 naq_136.
Proof. pose proof napc136 as H0. unfold nar_136 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2985 2986 None nast_135 naq_135 nast_136 nahz naln136 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_135) with naq_136 in H. exact H. Qed.
Definition nar_137 : cres := CK 2985 nast_136 (StartupHSMach.HSM.cutl HZ 1 naq_136).
Local Strategy expand [nar_137].
Definition nast_137 : acs := StartupHSMach.HSM.hole_st nar_137 nast_136.
Local Strategy expand [nast_137].
Definition naq_137 : plan := StartupHSMach.HSM.rest 1 naq_136.
Local Strategy expand [naq_137].
Lemma napc137 : nar_137 = CErr 4 (PHandoff HZ) nast_137.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_137)). Qed.
Lemma naln137 : StartupHSMach.HSM.lin 1 naq_136 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae137 : CK 2985 nast_136 naq_136 = CK 2984 nast_137 naq_137.
Proof. pose proof napc137 as H0. unfold nar_137 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2984 2985 None nast_136 naq_136 nast_137 nahz naln137 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_136) with naq_137 in H. exact H. Qed.
Definition nar_138 : cres := CK 2984 nast_137 (StartupHSMach.HSM.cutl HZ 1 naq_137).
Local Strategy expand [nar_138].
Definition nast_138 : acs := StartupHSMach.HSM.hole_st nar_138 nast_137.
Local Strategy expand [nast_138].
Definition naq_138 : plan := StartupHSMach.HSM.rest 1 naq_137.
Local Strategy expand [naq_138].
Lemma napc138 : nar_138 = CErr 4 (PHandoff HZ) nast_138.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_138)). Qed.
Lemma naln138 : StartupHSMach.HSM.lin 1 naq_137 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae138 : CK 2984 nast_137 naq_137 = CK 2983 nast_138 naq_138.
Proof. pose proof napc138 as H0. unfold nar_138 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2983 2984 None nast_137 naq_137 nast_138 nahz naln138 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_137) with naq_138 in H. exact H. Qed.
Definition nabc_139 := StartupHSRunCut.RCUT.rcut_bc nast_138.
Local Strategy expand [nabc_139].
Definition nakx_139 := StartupHSRunCut.RCUT.rcut_kx nast_138.
Local Strategy expand [nakx_139].
Definition nal_139_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_139 nakx_139 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_138 ++ STOPS BOTH) 200 (StartupHSRunCut.RCUT.rcut_start nast_138).
Local Strategy expand [nal_139_1].
Lemma naw139_1 : AsanStartupCertNCm.NCM.warm_rcl nal_139_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_139_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_139 nakx_139 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_138 ++ STOPS BOTH) 200 nal_139_1.
Local Strategy expand [nal_139_2].
Lemma naw139_2 : AsanStartupCertNCm.NCM.warm_rcl nal_139_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_139_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_139 nakx_139 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_138 ++ STOPS BOTH) 200 nal_139_2.
Local Strategy expand [nal_139_3].
Lemma naw139_3 : AsanStartupCertNCm.NCM.warm_rcl nal_139_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_139_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_139 nakx_139 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_138 ++ STOPS BOTH) 200 nal_139_3.
Local Strategy expand [nal_139_4].
Lemma naw139_4 : AsanStartupCertNCm.NCM.warm_rcl nal_139_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_139_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_139 nakx_139 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_138 ++ STOPS BOTH) 200 nal_139_4.
Local Strategy expand [nal_139_5].
Lemma naw139_5 : AsanStartupCertNCm.NCM.warm_rcl nal_139_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_139 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_139 nakx_139 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_138 ++ STOPS BOTH) (BF - (200 + (200 + (200 + (200 + (200)))))%nat) nal_139_5.
Local Strategy expand [nafs_139].
Lemma nawf139 : StartupHSMach.HSM.warm_ss nafs_139 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_139 : list sentry := StartupHSMach.HSM.cl_log nafs_139.
Local Strategy expand [nalg_139].
Lemma nawg139 : StartupHSMach.HSM.warm_list nalg_139 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_139_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_139_8].
Definition naxc_139_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_139 (StartupHSMach.HSM.win nalg_139 7 8 (length nalg_139)) naxc_139_8.
Local Strategy expand [naxc_139_7].
Lemma nawx139_7 : StartupHSMach.HSM.warm_pair naxc_139_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_139_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_139 (StartupHSMach.HSM.win nalg_139 6 8 (length nalg_139)) naxc_139_7.
Local Strategy expand [naxc_139_6].
Lemma nawx139_6 : StartupHSMach.HSM.warm_pair naxc_139_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_139_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_139 (StartupHSMach.HSM.win nalg_139 5 8 (length nalg_139)) naxc_139_6.
Local Strategy expand [naxc_139_5].
Lemma nawx139_5 : StartupHSMach.HSM.warm_pair naxc_139_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_139_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_139 (StartupHSMach.HSM.win nalg_139 4 8 (length nalg_139)) naxc_139_5.
Local Strategy expand [naxc_139_4].
Lemma nawx139_4 : StartupHSMach.HSM.warm_pair naxc_139_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_139_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_139 (StartupHSMach.HSM.win nalg_139 3 8 (length nalg_139)) naxc_139_4.
Local Strategy expand [naxc_139_3].
Lemma nawx139_3 : StartupHSMach.HSM.warm_pair naxc_139_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_139_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_139 (StartupHSMach.HSM.win nalg_139 2 8 (length nalg_139)) naxc_139_3.
Local Strategy expand [naxc_139_2].
Lemma nawx139_2 : StartupHSMach.HSM.warm_pair naxc_139_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_139_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_139 (StartupHSMach.HSM.win nalg_139 1 8 (length nalg_139)) naxc_139_2.
Local Strategy expand [naxc_139_1].
Lemma nawx139_1 : StartupHSMach.HSM.warm_pair naxc_139_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_139_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_139 (StartupHSMach.HSM.win nalg_139 0 8 (length nalg_139)) naxc_139_1.
Local Strategy expand [naxc_139_0].
Lemma nawx139_0 : StartupHSMach.HSM.warm_pair naxc_139_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE139 : AxSymExec3B.AX2B.mk_stxs nabc_139 nalg_139 AxSymExec3B.AX2B.nt_empty = naxc_139_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_139 nalg_139 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_139 := StartupHSMach.HSM.cl_scan nabc_139 nafs_139 naxc_139_0.
Local Strategy expand [nasc_139].
Lemma naws139 : StartupHSMach.HSM.warm_pair nasc_139 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_139 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_139)) (fst naxc_139_0).
Local Strategy expand [nagl_139].
Lemma nawl139 : AsanStartupCertN2k.N2K.warm_pt nagl_139 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_139_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_139 (fst naxc_139_0) nagl_139 (StartupHSMach.HSM.win (s_know nafs_139) 0 4 (length (s_know nafs_139))) (StartupHSMach.HSM.win (fst (fst nasc_139)) 0 4 (length (s_know nafs_139))).
Local Strategy expand [naen_139_0].
Lemma nawe139_0 : StartupHSMach.HSM.warm_list naen_139_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_139_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_139 (fst naxc_139_0) nagl_139 (StartupHSMach.HSM.win (s_know nafs_139) 1 4 (length (s_know nafs_139))) (StartupHSMach.HSM.win (fst (fst nasc_139)) 1 4 (length (s_know nafs_139))).
Local Strategy expand [naen_139_1].
Lemma nawe139_1 : StartupHSMach.HSM.warm_list naen_139_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_139_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_139 (fst naxc_139_0) nagl_139 (StartupHSMach.HSM.win (s_know nafs_139) 2 4 (length (s_know nafs_139))) (StartupHSMach.HSM.win (fst (fst nasc_139)) 2 4 (length (s_know nafs_139))).
Local Strategy expand [naen_139_2].
Lemma nawe139_2 : StartupHSMach.HSM.warm_list naen_139_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_139_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_139 (fst naxc_139_0) nagl_139 (StartupHSMach.HSM.win (s_know nafs_139) 3 4 (length (s_know nafs_139))) (StartupHSMach.HSM.win (fst (fst nasc_139)) 3 4 (length (s_know nafs_139))).
Local Strategy expand [naen_139_3].
Lemma nawe139_3 : StartupHSMach.HSM.warm_list naen_139_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_139 : list kentry := concat [naen_139_0; naen_139_1; naen_139_2; naen_139_3].
Local Strategy expand [naen_139].
Lemma naeE139 : AxSymExec3B.AX2B.entriesG nabc_139 (fst naxc_139_0) nagl_139 (s_know nafs_139) (fst (fst nasc_139)) = naen_139.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_139 (fst naxc_139_0) nagl_139 (s_know nafs_139) (fst (fst nasc_139)) 4 eq_refl). reflexivity. Qed.
Definition nast_139 : acs := StartupHSMach.HSM.cl_mk 394 nast_138 nafs_139 (StartupHSMach.HSM.cl_kn nafs_139 nalg_139 (StartupHSMach.HSM.cl_sp nabc_139 naxc_139_0) naen_139).
Local Strategy expand [nast_139].
Lemma nawa139 : StartupHSMach.HSM.warm_acs nast_139 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_139 : plan := StartupHSMach.HSM.rest 1 naq_138.
Local Strategy expand [naq_139].
Lemma nagE139 : StartupHSMach.HSM.cl_log nafs_139 = nalg_139.
Proof. exact eq_refl. Qed.
Lemma naxF139 : StartupHSMach.HSM.cl_stx nabc_139 nalg_139 = naxc_139_0.
Proof. exact naxE139. Qed.
Lemma nasE139 : StartupHSMach.HSM.cl_scan nabc_139 nafs_139 naxc_139_0 = nasc_139.
Proof. exact eq_refl. Qed.
Lemma nalE139 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_139)) (fst naxc_139_0) = nagl_139.
Proof. exact eq_refl. Qed.
Lemma naeF139 : StartupHSMach.HSM.cl_en nabc_139 nafs_139 naxc_139_0 (StartupHSMach.HSM.cl_scan nabc_139 nafs_139 naxc_139_0) = naen_139.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE139. rewrite nalE139. exact naeE139. Qed.
Lemma nacc139 : StartupHSRunCut.RCUT.rcut_close 394 nabc_139 nast_138 nafs_139 = Some nast_139.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 394 nabc_139 nast_138 nafs_139). rewrite nagE139. rewrite naxF139. rewrite naeF139. exact eq_refl. Qed.
Lemma nara139 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_139 nakx_139 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_138 ++ STOPS BOTH) (200 + (200 + (200 + (200 + (200)))))%nat (StartupHSRunCut.RCUT.rcut_start nast_138) = nal_139_5.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_139_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_139_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_139_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_139_4; reflexivity|]. unfold nal_139_5; reflexivity. Qed.
Lemma nabk139 : StartupHSRunCut.RCUT.rcut_bc nast_138 = nabc_139.
Proof. unfold nabc_139. reflexivity. Qed.
Lemma nakk139 : StartupHSRunCut.RCUT.rcut_kx nast_138 = nakx_139.
Proof. unfold nakx_139. reflexivity. Qed.
Lemma naqr139 : naq_138 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_138) (AsanStartupCertNCm.NCM.pr_k naq_138).
Proof. vm_cast_no_check (@eq_refl plan naq_138). Qed.
Lemma nafk139 : fresh_ok 394 nast_138 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq139 : Nat.leb (200 + (200 + (200 + (200 + (200)))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae139 : CK 2983 nast_138 naq_138 = CK 2982 nast_139 naq_139.
Proof. pose proof nacc139 as H0. unfold nafs_139 in H0. refine (eq_trans (f_equal (fun p => CK 2983 nast_138 p) naqr139) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2982 nast_138 (AsanStartupCertNCm.NCM.pr_stops naq_138) (AsanStartupCertNCm.NCM.pr_k naq_138) (200 + (200 + (200 + (200 + (200)))))%nat nabc_139 nakx_139 nal_139_5 nast_139 nabk139 nakk139 nafk139 nalq139 nara139 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_138) with naq_139 in H. exact H. Qed.
Definition nar_140 : cres := CK 2982 nast_139 (StartupHSMach.HSM.cutl HZ 1 naq_139).
Local Strategy expand [nar_140].
Definition nast_140 : acs := StartupHSMach.HSM.hole_st nar_140 nast_139.
Local Strategy expand [nast_140].
Definition naq_140 : plan := StartupHSMach.HSM.rest 1 naq_139.
Local Strategy expand [naq_140].
Lemma napc140 : nar_140 = CErr 4 (PHandoff HZ) nast_140.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_140)). Qed.
Lemma naln140 : StartupHSMach.HSM.lin 1 naq_139 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae140 : CK 2982 nast_139 naq_139 = CK 2981 nast_140 naq_140.
Proof. pose proof napc140 as H0. unfold nar_140 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2981 2982 None nast_139 naq_139 nast_140 nahz naln140 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_139) with naq_140 in H. exact H. Qed.
Definition nar_141 : cres := CK 2981 nast_140 (StartupHSMach.HSM.cutl HZ 1 naq_140).
Local Strategy expand [nar_141].
Definition nast_141 : acs := StartupHSMach.HSM.hole_st nar_141 nast_140.
Local Strategy expand [nast_141].
Definition naq_141 : plan := StartupHSMach.HSM.rest 1 naq_140.
Local Strategy expand [naq_141].
Lemma napc141 : nar_141 = CErr 4 (PHandoff HZ) nast_141.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_141)). Qed.
Lemma naln141 : StartupHSMach.HSM.lin 1 naq_140 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae141 : CK 2981 nast_140 naq_140 = CK 2980 nast_141 naq_141.
Proof. pose proof napc141 as H0. unfold nar_141 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2980 2981 None nast_140 naq_140 nast_141 nahz naln141 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_140) with naq_141 in H. exact H. Qed.
Definition nar_142 : cres := CK 2980 nast_141 (StartupHSMach.HSM.cutl HZ 1 naq_141).
Local Strategy expand [nar_142].
Definition nast_142 : acs := StartupHSMach.HSM.hole_st nar_142 nast_141.
Local Strategy expand [nast_142].
Definition naq_142 : plan := StartupHSMach.HSM.rest 1 naq_141.
Local Strategy expand [naq_142].
Lemma napc142 : nar_142 = CErr 4 (PHandoff HZ) nast_142.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_142)). Qed.
Lemma naln142 : StartupHSMach.HSM.lin 1 naq_141 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae142 : CK 2980 nast_141 naq_141 = CK 2979 nast_142 naq_142.
Proof. pose proof napc142 as H0. unfold nar_142 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2979 2980 None nast_141 naq_141 nast_142 nahz naln142 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_141) with naq_142 in H. exact H. Qed.
Definition nar_143 : cres := CK 2979 nast_142 (StartupHSMach.HSM.cutl HZ 1 naq_142).
Local Strategy expand [nar_143].
Definition nast_143 : acs := StartupHSMach.HSM.hole_st nar_143 nast_142.
Local Strategy expand [nast_143].
Definition naq_143 : plan := StartupHSMach.HSM.rest 1 naq_142.
Local Strategy expand [naq_143].
Lemma napc143 : nar_143 = CErr 4 (PHandoff HZ) nast_143.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_143)). Qed.
Lemma naln143 : StartupHSMach.HSM.lin 1 naq_142 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae143 : CK 2979 nast_142 naq_142 = CK 2978 nast_143 naq_143.
Proof. pose proof napc143 as H0. unfold nar_143 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2978 2979 None nast_142 naq_142 nast_143 nahz naln143 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_142) with naq_143 in H. exact H. Qed.
Definition nar_144 : cres := CK 2978 nast_143 (StartupHSMach.HSM.cutl HZ 1 naq_143).
Local Strategy expand [nar_144].
Definition nast_144 : acs := StartupHSMach.HSM.hole_st nar_144 nast_143.
Local Strategy expand [nast_144].
Definition naq_144 : plan := StartupHSMach.HSM.rest 1 naq_143.
Local Strategy expand [naq_144].
Lemma napc144 : nar_144 = CErr 4 (PHandoff HZ) nast_144.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_144)). Qed.
Lemma naln144 : StartupHSMach.HSM.lin 1 naq_143 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae144 : CK 2978 nast_143 naq_143 = CK 2977 nast_144 naq_144.
Proof. pose proof napc144 as H0. unfold nar_144 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2977 2978 None nast_143 naq_143 nast_144 nahz naln144 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_143) with naq_144 in H. exact H. Qed.
Definition nar_145 : cres := CK 2977 nast_144 (StartupHSMach.HSM.cutl HZ 1 naq_144).
Local Strategy expand [nar_145].
Definition nast_145 : acs := StartupHSMach.HSM.hole_st nar_145 nast_144.
Local Strategy expand [nast_145].
Definition naq_145 : plan := StartupHSMach.HSM.rest 1 naq_144.
Local Strategy expand [naq_145].
Lemma napc145 : nar_145 = CErr 4 (PHandoff HZ) nast_145.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_145)). Qed.
Lemma naln145 : StartupHSMach.HSM.lin 1 naq_144 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae145 : CK 2977 nast_144 naq_144 = CK 2976 nast_145 naq_145.
Proof. pose proof napc145 as H0. unfold nar_145 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2976 2977 None nast_144 naq_144 nast_145 nahz naln145 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_144) with naq_145 in H. exact H. Qed.
Definition nar_146 : cres := CK 2976 nast_145 (StartupHSMach.HSM.cutl HZ 1 naq_145).
Local Strategy expand [nar_146].
Definition nast_146 : acs := StartupHSMach.HSM.hole_st nar_146 nast_145.
Local Strategy expand [nast_146].
Definition naq_146 : plan := StartupHSMach.HSM.rest 1 naq_145.
Local Strategy expand [naq_146].
Lemma napc146 : nar_146 = CErr 4 (PHandoff HZ) nast_146.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_146)). Qed.
Lemma naln146 : StartupHSMach.HSM.lin 1 naq_145 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae146 : CK 2976 nast_145 naq_145 = CK 2975 nast_146 naq_146.
Proof. pose proof napc146 as H0. unfold nar_146 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2975 2976 None nast_145 naq_145 nast_146 nahz naln146 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_145) with naq_146 in H. exact H. Qed.
Definition nar_147 : cres := CK 2975 nast_146 (StartupHSMach.HSM.cutl HZ 1 naq_146).
Local Strategy expand [nar_147].
Definition nast_147 : acs := StartupHSMach.HSM.hole_st nar_147 nast_146.
Local Strategy expand [nast_147].
Definition naq_147 : plan := StartupHSMach.HSM.rest 1 naq_146.
Local Strategy expand [naq_147].
Lemma napc147 : nar_147 = CErr 4 (PHandoff HZ) nast_147.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_147)). Qed.
Lemma naln147 : StartupHSMach.HSM.lin 1 naq_146 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae147 : CK 2975 nast_146 naq_146 = CK 2974 nast_147 naq_147.
Proof. pose proof napc147 as H0. unfold nar_147 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2974 2975 None nast_146 naq_146 nast_147 nahz naln147 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_146) with naq_147 in H. exact H. Qed.
Definition nar_148 : cres := CK 2974 nast_147 (StartupHSMach.HSM.cutl HZ 1 naq_147).
Local Strategy expand [nar_148].
Definition nast_148 : acs := StartupHSMach.HSM.hole_st nar_148 nast_147.
Local Strategy expand [nast_148].
Definition naq_148 : plan := StartupHSMach.HSM.rest 1 naq_147.
Local Strategy expand [naq_148].
Lemma napc148 : nar_148 = CErr 4 (PHandoff HZ) nast_148.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_148)). Qed.
Lemma naln148 : StartupHSMach.HSM.lin 1 naq_147 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae148 : CK 2974 nast_147 naq_147 = CK 2973 nast_148 naq_148.
Proof. pose proof napc148 as H0. unfold nar_148 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2973 2974 None nast_147 naq_147 nast_148 nahz naln148 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_147) with naq_148 in H. exact H. Qed.
Definition nar_149 : cres := CK 2973 nast_148 (StartupHSMach.HSM.cutl HZ 1 naq_148).
Local Strategy expand [nar_149].
Definition nast_149 : acs := StartupHSMach.HSM.hole_st nar_149 nast_148.
Local Strategy expand [nast_149].
Definition naq_149 : plan := StartupHSMach.HSM.rest 1 naq_148.
Local Strategy expand [naq_149].
Lemma napc149 : nar_149 = CErr 4 (PHandoff HZ) nast_149.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_149)). Qed.
Lemma naln149 : StartupHSMach.HSM.lin 1 naq_148 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae149 : CK 2973 nast_148 naq_148 = CK 2972 nast_149 naq_149.
Proof. pose proof napc149 as H0. unfold nar_149 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2972 2973 None nast_148 naq_148 nast_149 nahz naln149 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_148) with naq_149 in H. exact H. Qed.
Definition nar_150 : cres := CK 2972 nast_149 (StartupHSMach.HSM.cutl HZ 1 naq_149).
Local Strategy expand [nar_150].
Definition nast_150 : acs := StartupHSMach.HSM.hole_st nar_150 nast_149.
Local Strategy expand [nast_150].
Definition naq_150 : plan := StartupHSMach.HSM.rest 1 naq_149.
Local Strategy expand [naq_150].
Lemma napc150 : nar_150 = CErr 4 (PHandoff HZ) nast_150.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_150)). Qed.
Lemma naln150 : StartupHSMach.HSM.lin 1 naq_149 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae150 : CK 2972 nast_149 naq_149 = CK 2971 nast_150 naq_150.
Proof. pose proof napc150 as H0. unfold nar_150 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2971 2972 None nast_149 naq_149 nast_150 nahz naln150 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_149) with naq_150 in H. exact H. Qed.
Definition nar_151 : cres := CK 2971 nast_150 (StartupHSMach.HSM.cutl HZ 1 naq_150).
Local Strategy expand [nar_151].
Definition nast_151 : acs := StartupHSMach.HSM.hole_st nar_151 nast_150.
Local Strategy expand [nast_151].
Definition naq_151 : plan := StartupHSMach.HSM.rest 1 naq_150.
Local Strategy expand [naq_151].
Lemma napc151 : nar_151 = CErr 4 (PHandoff HZ) nast_151.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_151)). Qed.
Lemma naln151 : StartupHSMach.HSM.lin 1 naq_150 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae151 : CK 2971 nast_150 naq_150 = CK 2970 nast_151 naq_151.
Proof. pose proof napc151 as H0. unfold nar_151 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2970 2971 None nast_150 naq_150 nast_151 nahz naln151 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_150) with naq_151 in H. exact H. Qed.
Definition nar_152 : cres := CK 2970 nast_151 (StartupHSMach.HSM.cutl HZ 1 naq_151).
Local Strategy expand [nar_152].
Definition nast_152 : acs := StartupHSMach.HSM.hole_st nar_152 nast_151.
Local Strategy expand [nast_152].
Definition naq_152 : plan := StartupHSMach.HSM.rest 1 naq_151.
Local Strategy expand [naq_152].
Lemma napc152 : nar_152 = CErr 4 (PHandoff HZ) nast_152.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_152)). Qed.
Lemma naln152 : StartupHSMach.HSM.lin 1 naq_151 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae152 : CK 2970 nast_151 naq_151 = CK 2969 nast_152 naq_152.
Proof. pose proof napc152 as H0. unfold nar_152 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2969 2970 None nast_151 naq_151 nast_152 nahz naln152 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_151) with naq_152 in H. exact H. Qed.
Definition nar_153 : cres := CK 2969 nast_152 (StartupHSMach.HSM.cutl HZ 1 naq_152).
Local Strategy expand [nar_153].
Definition nast_153 : acs := StartupHSMach.HSM.hole_st nar_153 nast_152.
Local Strategy expand [nast_153].
Definition naq_153 : plan := StartupHSMach.HSM.rest 1 naq_152.
Local Strategy expand [naq_153].
Lemma napc153 : nar_153 = CErr 4 (PHandoff HZ) nast_153.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_153)). Qed.
Lemma naln153 : StartupHSMach.HSM.lin 1 naq_152 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae153 : CK 2969 nast_152 naq_152 = CK 2968 nast_153 naq_153.
Proof. pose proof napc153 as H0. unfold nar_153 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2968 2969 None nast_152 naq_152 nast_153 nahz naln153 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_152) with naq_153 in H. exact H. Qed.
Definition nar_154 : cres := CK 2968 nast_153 (StartupHSMach.HSM.cutl HZ 1 naq_153).
Local Strategy expand [nar_154].
Definition nast_154 : acs := StartupHSMach.HSM.hole_st nar_154 nast_153.
Local Strategy expand [nast_154].
Definition naq_154 : plan := StartupHSMach.HSM.rest 1 naq_153.
Local Strategy expand [naq_154].
Lemma napc154 : nar_154 = CErr 4 (PHandoff HZ) nast_154.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_154)). Qed.
Lemma naln154 : StartupHSMach.HSM.lin 1 naq_153 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae154 : CK 2968 nast_153 naq_153 = CK 2967 nast_154 naq_154.
Proof. pose proof napc154 as H0. unfold nar_154 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2967 2968 None nast_153 naq_153 nast_154 nahz naln154 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_153) with naq_154 in H. exact H. Qed.
Definition nar_155 : cres := CK 2967 nast_154 (StartupHSMach.HSM.cutl HZ 1 naq_154).
Local Strategy expand [nar_155].
Definition nast_155 : acs := StartupHSMach.HSM.hole_st nar_155 nast_154.
Local Strategy expand [nast_155].
Definition naq_155 : plan := StartupHSMach.HSM.rest 1 naq_154.
Local Strategy expand [naq_155].
Lemma napc155 : nar_155 = CErr 4 (PHandoff HZ) nast_155.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_155)). Qed.
Lemma naln155 : StartupHSMach.HSM.lin 1 naq_154 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae155 : CK 2967 nast_154 naq_154 = CK 2966 nast_155 naq_155.
Proof. pose proof napc155 as H0. unfold nar_155 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2966 2967 None nast_154 naq_154 nast_155 nahz naln155 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_154) with naq_155 in H. exact H. Qed.
Definition nar_156 : cres := CK 2966 nast_155 (StartupHSMach.HSM.cutl HZ 1 naq_155).
Local Strategy expand [nar_156].
Definition nast_156 : acs := StartupHSMach.HSM.hole_st nar_156 nast_155.
Local Strategy expand [nast_156].
Definition naq_156 : plan := StartupHSMach.HSM.rest 1 naq_155.
Local Strategy expand [naq_156].
Lemma napc156 : nar_156 = CErr 4 (PHandoff HZ) nast_156.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_156)). Qed.
Lemma naln156 : StartupHSMach.HSM.lin 1 naq_155 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae156 : CK 2966 nast_155 naq_155 = CK 2965 nast_156 naq_156.
Proof. pose proof napc156 as H0. unfold nar_156 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2965 2966 None nast_155 naq_155 nast_156 nahz naln156 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_155) with naq_156 in H. exact H. Qed.
Definition nar_157 : cres := CK 2965 nast_156 (StartupHSMach.HSM.cutl HZ 1 naq_156).
Local Strategy expand [nar_157].
Definition nast_157 : acs := StartupHSMach.HSM.hole_st nar_157 nast_156.
Local Strategy expand [nast_157].
Definition naq_157 : plan := StartupHSMach.HSM.rest 1 naq_156.
Local Strategy expand [naq_157].
Lemma napc157 : nar_157 = CErr 4 (PHandoff HZ) nast_157.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_157)). Qed.
Lemma naln157 : StartupHSMach.HSM.lin 1 naq_156 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae157 : CK 2965 nast_156 naq_156 = CK 2964 nast_157 naq_157.
Proof. pose proof napc157 as H0. unfold nar_157 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2964 2965 None nast_156 naq_156 nast_157 nahz naln157 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_156) with naq_157 in H. exact H. Qed.
Definition nar_158 : cres := CK 2964 nast_157 (StartupHSMach.HSM.cutl HZ 1 naq_157).
Local Strategy expand [nar_158].
Definition nast_158 : acs := StartupHSMach.HSM.hole_st nar_158 nast_157.
Local Strategy expand [nast_158].
Definition naq_158 : plan := StartupHSMach.HSM.rest 1 naq_157.
Local Strategy expand [naq_158].
Lemma napc158 : nar_158 = CErr 4 (PHandoff HZ) nast_158.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_158)). Qed.
Lemma naln158 : StartupHSMach.HSM.lin 1 naq_157 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae158 : CK 2964 nast_157 naq_157 = CK 2963 nast_158 naq_158.
Proof. pose proof napc158 as H0. unfold nar_158 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2963 2964 None nast_157 naq_157 nast_158 nahz naln158 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_157) with naq_158 in H. exact H. Qed.
Definition nar_159 : cres := CK 2963 nast_158 (StartupHSMach.HSM.cutl HZ 1 naq_158).
Local Strategy expand [nar_159].
Definition nast_159 : acs := StartupHSMach.HSM.hole_st nar_159 nast_158.
Local Strategy expand [nast_159].
Definition naq_159 : plan := StartupHSMach.HSM.rest 1 naq_158.
Local Strategy expand [naq_159].
Lemma napc159 : nar_159 = CErr 4 (PHandoff HZ) nast_159.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_159)). Qed.
Lemma naln159 : StartupHSMach.HSM.lin 1 naq_158 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae159 : CK 2963 nast_158 naq_158 = CK 2962 nast_159 naq_159.
Proof. pose proof napc159 as H0. unfold nar_159 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2962 2963 None nast_158 naq_158 nast_159 nahz naln159 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_158) with naq_159 in H. exact H. Qed.
Definition nar_160 : cres := CK 2962 nast_159 (StartupHSMach.HSM.cutl HZ 1 naq_159).
Local Strategy expand [nar_160].
Definition nast_160 : acs := StartupHSMach.HSM.hole_st nar_160 nast_159.
Local Strategy expand [nast_160].
Definition naq_160 : plan := StartupHSMach.HSM.rest 1 naq_159.
Local Strategy expand [naq_160].
Lemma napc160 : nar_160 = CErr 4 (PHandoff HZ) nast_160.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_160)). Qed.
Lemma naln160 : StartupHSMach.HSM.lin 1 naq_159 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae160 : CK 2962 nast_159 naq_159 = CK 2961 nast_160 naq_160.
Proof. pose proof napc160 as H0. unfold nar_160 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2961 2962 None nast_159 naq_159 nast_160 nahz naln160 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_159) with naq_160 in H. exact H. Qed.
Definition nar_161 : cres := CK 2961 nast_160 (StartupHSMach.HSM.cutl HZ 1 naq_160).
Local Strategy expand [nar_161].
Definition nast_161 : acs := StartupHSMach.HSM.hole_st nar_161 nast_160.
Local Strategy expand [nast_161].
Definition naq_161 : plan := StartupHSMach.HSM.rest 1 naq_160.
Local Strategy expand [naq_161].
Lemma napc161 : nar_161 = CErr 4 (PHandoff HZ) nast_161.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_161)). Qed.
Lemma naln161 : StartupHSMach.HSM.lin 1 naq_160 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae161 : CK 2961 nast_160 naq_160 = CK 2960 nast_161 naq_161.
Proof. pose proof napc161 as H0. unfold nar_161 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2960 2961 None nast_160 naq_160 nast_161 nahz naln161 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_160) with naq_161 in H. exact H. Qed.
Definition nar_162 : cres := CK 2960 nast_161 (StartupHSMach.HSM.cutl HZ 1 naq_161).
Local Strategy expand [nar_162].
Definition nast_162 : acs := StartupHSMach.HSM.hole_st nar_162 nast_161.
Local Strategy expand [nast_162].
Definition naq_162 : plan := StartupHSMach.HSM.rest 1 naq_161.
Local Strategy expand [naq_162].
Lemma napc162 : nar_162 = CErr 4 (PHandoff HZ) nast_162.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_162)). Qed.
Lemma naln162 : StartupHSMach.HSM.lin 1 naq_161 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae162 : CK 2960 nast_161 naq_161 = CK 2959 nast_162 naq_162.
Proof. pose proof napc162 as H0. unfold nar_162 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2959 2960 None nast_161 naq_161 nast_162 nahz naln162 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_161) with naq_162 in H. exact H. Qed.
Definition nar_163 : cres := CK 2959 nast_162 (StartupHSMach.HSM.cutl HZ 1 naq_162).
Local Strategy expand [nar_163].
Definition nast_163 : acs := StartupHSMach.HSM.hole_st nar_163 nast_162.
Local Strategy expand [nast_163].
Definition naq_163 : plan := StartupHSMach.HSM.rest 1 naq_162.
Local Strategy expand [naq_163].
Lemma napc163 : nar_163 = CErr 4 (PHandoff HZ) nast_163.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_163)). Qed.
Lemma naln163 : StartupHSMach.HSM.lin 1 naq_162 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae163 : CK 2959 nast_162 naq_162 = CK 2958 nast_163 naq_163.
Proof. pose proof napc163 as H0. unfold nar_163 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2958 2959 None nast_162 naq_162 nast_163 nahz naln163 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_162) with naq_163 in H. exact H. Qed.
Definition nar_164 : cres := CK 2958 nast_163 (StartupHSMach.HSM.cutl HZ 1 naq_163).
Local Strategy expand [nar_164].
Definition nast_164 : acs := StartupHSMach.HSM.hole_st nar_164 nast_163.
Local Strategy expand [nast_164].
Definition naq_164 : plan := StartupHSMach.HSM.rest 1 naq_163.
Local Strategy expand [naq_164].
Lemma napc164 : nar_164 = CErr 4 (PHandoff HZ) nast_164.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_164)). Qed.
Lemma naln164 : StartupHSMach.HSM.lin 1 naq_163 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae164 : CK 2958 nast_163 naq_163 = CK 2957 nast_164 naq_164.
Proof. pose proof napc164 as H0. unfold nar_164 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2957 2958 None nast_163 naq_163 nast_164 nahz naln164 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_163) with naq_164 in H. exact H. Qed.
Definition nar_165 : cres := CK 2957 nast_164 (StartupHSMach.HSM.cutl HZ 1 naq_164).
Local Strategy expand [nar_165].
Definition nast_165 : acs := StartupHSMach.HSM.hole_st nar_165 nast_164.
Local Strategy expand [nast_165].
Definition naq_165 : plan := StartupHSMach.HSM.rest 1 naq_164.
Local Strategy expand [naq_165].
Lemma napc165 : nar_165 = CErr 4 (PHandoff HZ) nast_165.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_165)). Qed.
Lemma naln165 : StartupHSMach.HSM.lin 1 naq_164 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae165 : CK 2957 nast_164 naq_164 = CK 2956 nast_165 naq_165.
Proof. pose proof napc165 as H0. unfold nar_165 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2956 2957 None nast_164 naq_164 nast_165 nahz naln165 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_164) with naq_165 in H. exact H. Qed.
Definition nar_166 : cres := CK 2956 nast_165 (StartupHSMach.HSM.cutl HZ 1 naq_165).
Local Strategy expand [nar_166].
Definition nast_166 : acs := StartupHSMach.HSM.hole_st nar_166 nast_165.
Local Strategy expand [nast_166].
Definition naq_166 : plan := StartupHSMach.HSM.rest 1 naq_165.
Local Strategy expand [naq_166].
Lemma napc166 : nar_166 = CErr 4 (PHandoff HZ) nast_166.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_166)). Qed.
Lemma naln166 : StartupHSMach.HSM.lin 1 naq_165 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae166 : CK 2956 nast_165 naq_165 = CK 2955 nast_166 naq_166.
Proof. pose proof napc166 as H0. unfold nar_166 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2955 2956 None nast_165 naq_165 nast_166 nahz naln166 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_165) with naq_166 in H. exact H. Qed.
Definition nar_167 : cres := CK 2955 nast_166 (StartupHSMach.HSM.cutl HZ 1 naq_166).
Local Strategy expand [nar_167].
Definition nast_167 : acs := StartupHSMach.HSM.hole_st nar_167 nast_166.
Local Strategy expand [nast_167].
Definition naq_167 : plan := StartupHSMach.HSM.rest 1 naq_166.
Local Strategy expand [naq_167].
Lemma napc167 : nar_167 = CErr 4 (PHandoff HZ) nast_167.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_167)). Qed.
Lemma naln167 : StartupHSMach.HSM.lin 1 naq_166 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae167 : CK 2955 nast_166 naq_166 = CK 2954 nast_167 naq_167.
Proof. pose proof napc167 as H0. unfold nar_167 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2954 2955 None nast_166 naq_166 nast_167 nahz naln167 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_166) with naq_167 in H. exact H. Qed.
Definition nar_168 : cres := CK 2954 nast_167 (StartupHSMach.HSM.cutl HZ 1 naq_167).
Local Strategy expand [nar_168].
Definition nast_168 : acs := StartupHSMach.HSM.hole_st nar_168 nast_167.
Local Strategy expand [nast_168].
Definition naq_168 : plan := StartupHSMach.HSM.rest 1 naq_167.
Local Strategy expand [naq_168].
Lemma napc168 : nar_168 = CErr 4 (PHandoff HZ) nast_168.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_168)). Qed.
Lemma naln168 : StartupHSMach.HSM.lin 1 naq_167 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae168 : CK 2954 nast_167 naq_167 = CK 2953 nast_168 naq_168.
Proof. pose proof napc168 as H0. unfold nar_168 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2953 2954 None nast_167 naq_167 nast_168 nahz naln168 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_167) with naq_168 in H. exact H. Qed.
Definition nar_169 : cres := CK 2953 nast_168 (StartupHSMach.HSM.cutl HZ 1 naq_168).
Local Strategy expand [nar_169].
Definition nast_169 : acs := StartupHSMach.HSM.hole_st nar_169 nast_168.
Local Strategy expand [nast_169].
Definition naq_169 : plan := StartupHSMach.HSM.rest 1 naq_168.
Local Strategy expand [naq_169].
Lemma napc169 : nar_169 = CErr 4 (PHandoff HZ) nast_169.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_169)). Qed.
Lemma naln169 : StartupHSMach.HSM.lin 1 naq_168 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae169 : CK 2953 nast_168 naq_168 = CK 2952 nast_169 naq_169.
Proof. pose proof napc169 as H0. unfold nar_169 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2952 2953 None nast_168 naq_168 nast_169 nahz naln169 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_168) with naq_169 in H. exact H. Qed.
Definition nar_170 : cres := CK 2952 nast_169 (StartupHSMach.HSM.cutl HZ 1 naq_169).
Local Strategy expand [nar_170].
Definition nast_170 : acs := StartupHSMach.HSM.hole_st nar_170 nast_169.
Local Strategy expand [nast_170].
Definition naq_170 : plan := StartupHSMach.HSM.rest 1 naq_169.
Local Strategy expand [naq_170].
Lemma napc170 : nar_170 = CErr 4 (PHandoff HZ) nast_170.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_170)). Qed.
Lemma naln170 : StartupHSMach.HSM.lin 1 naq_169 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae170 : CK 2952 nast_169 naq_169 = CK 2951 nast_170 naq_170.
Proof. pose proof napc170 as H0. unfold nar_170 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2951 2952 None nast_169 naq_169 nast_170 nahz naln170 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_169) with naq_170 in H. exact H. Qed.
Definition nar_171 : cres := CK 2951 nast_170 (StartupHSMach.HSM.cutl HZ 1 naq_170).
Local Strategy expand [nar_171].
Definition nast_171 : acs := StartupHSMach.HSM.hole_st nar_171 nast_170.
Local Strategy expand [nast_171].
Definition naq_171 : plan := StartupHSMach.HSM.rest 1 naq_170.
Local Strategy expand [naq_171].
Lemma napc171 : nar_171 = CErr 4 (PHandoff HZ) nast_171.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_171)). Qed.
Lemma naln171 : StartupHSMach.HSM.lin 1 naq_170 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae171 : CK 2951 nast_170 naq_170 = CK 2950 nast_171 naq_171.
Proof. pose proof napc171 as H0. unfold nar_171 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2950 2951 None nast_170 naq_170 nast_171 nahz naln171 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_170) with naq_171 in H. exact H. Qed.
Definition nar_172 : cres := CK 2950 nast_171 (StartupHSMach.HSM.cutl HZ 1 naq_171).
Local Strategy expand [nar_172].
Definition nast_172 : acs := StartupHSMach.HSM.hole_st nar_172 nast_171.
Local Strategy expand [nast_172].
Definition naq_172 : plan := StartupHSMach.HSM.rest 1 naq_171.
Local Strategy expand [naq_172].
Lemma napc172 : nar_172 = CErr 4 (PHandoff HZ) nast_172.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_172)). Qed.
Lemma naln172 : StartupHSMach.HSM.lin 1 naq_171 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae172 : CK 2950 nast_171 naq_171 = CK 2949 nast_172 naq_172.
Proof. pose proof napc172 as H0. unfold nar_172 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2949 2950 None nast_171 naq_171 nast_172 nahz naln172 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_171) with naq_172 in H. exact H. Qed.
Definition nar_173 : cres := CK 2949 nast_172 (StartupHSMach.HSM.cutl HZ 1 naq_172).
Local Strategy expand [nar_173].
Definition nast_173 : acs := StartupHSMach.HSM.hole_st nar_173 nast_172.
Local Strategy expand [nast_173].
Definition naq_173 : plan := StartupHSMach.HSM.rest 1 naq_172.
Local Strategy expand [naq_173].
Lemma napc173 : nar_173 = CErr 4 (PHandoff HZ) nast_173.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_173)). Qed.
Lemma naln173 : StartupHSMach.HSM.lin 1 naq_172 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae173 : CK 2949 nast_172 naq_172 = CK 2948 nast_173 naq_173.
Proof. pose proof napc173 as H0. unfold nar_173 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2948 2949 None nast_172 naq_172 nast_173 nahz naln173 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_172) with naq_173 in H. exact H. Qed.
Definition nar_174 : cres := CK 2948 nast_173 (StartupHSMach.HSM.cutl HZ 1 naq_173).
Local Strategy expand [nar_174].
Definition nast_174 : acs := StartupHSMach.HSM.hole_st nar_174 nast_173.
Local Strategy expand [nast_174].
Definition naq_174 : plan := StartupHSMach.HSM.rest 1 naq_173.
Local Strategy expand [naq_174].
Lemma napc174 : nar_174 = CErr 4 (PHandoff HZ) nast_174.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_174)). Qed.
Lemma naln174 : StartupHSMach.HSM.lin 1 naq_173 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae174 : CK 2948 nast_173 naq_173 = CK 2947 nast_174 naq_174.
Proof. pose proof napc174 as H0. unfold nar_174 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2947 2948 None nast_173 naq_173 nast_174 nahz naln174 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_173) with naq_174 in H. exact H. Qed.
Definition nar_175 : cres := CK 2947 nast_174 (StartupHSMach.HSM.cutl HZ 1 naq_174).
Local Strategy expand [nar_175].
Definition nast_175 : acs := StartupHSMach.HSM.hole_st nar_175 nast_174.
Local Strategy expand [nast_175].
Definition naq_175 : plan := StartupHSMach.HSM.rest 1 naq_174.
Local Strategy expand [naq_175].
Lemma napc175 : nar_175 = CErr 4 (PHandoff HZ) nast_175.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_175)). Qed.
Lemma naln175 : StartupHSMach.HSM.lin 1 naq_174 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae175 : CK 2947 nast_174 naq_174 = CK 2946 nast_175 naq_175.
Proof. pose proof napc175 as H0. unfold nar_175 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2946 2947 None nast_174 naq_174 nast_175 nahz naln175 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_174) with naq_175 in H. exact H. Qed.
Definition nar_176 : cres := CK 2946 nast_175 (StartupHSMach.HSM.cutl HZ 1 naq_175).
Local Strategy expand [nar_176].
Definition nast_176 : acs := StartupHSMach.HSM.hole_st nar_176 nast_175.
Local Strategy expand [nast_176].
Definition naq_176 : plan := StartupHSMach.HSM.rest 1 naq_175.
Local Strategy expand [naq_176].
Lemma napc176 : nar_176 = CErr 4 (PHandoff HZ) nast_176.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_176)). Qed.
Lemma naln176 : StartupHSMach.HSM.lin 1 naq_175 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae176 : CK 2946 nast_175 naq_175 = CK 2945 nast_176 naq_176.
Proof. pose proof napc176 as H0. unfold nar_176 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2945 2946 None nast_175 naq_175 nast_176 nahz naln176 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_175) with naq_176 in H. exact H. Qed.
Definition nar_177 : cres := CK 2945 nast_176 (StartupHSMach.HSM.cutl HZ 1 naq_176).
Local Strategy expand [nar_177].
Definition nast_177 : acs := StartupHSMach.HSM.hole_st nar_177 nast_176.
Local Strategy expand [nast_177].
Definition naq_177 : plan := StartupHSMach.HSM.rest 1 naq_176.
Local Strategy expand [naq_177].
Lemma napc177 : nar_177 = CErr 4 (PHandoff HZ) nast_177.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_177)). Qed.
Lemma naln177 : StartupHSMach.HSM.lin 1 naq_176 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae177 : CK 2945 nast_176 naq_176 = CK 2944 nast_177 naq_177.
Proof. pose proof napc177 as H0. unfold nar_177 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2944 2945 None nast_176 naq_176 nast_177 nahz naln177 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_176) with naq_177 in H. exact H. Qed.
Definition nar_178 : cres := CK 2944 nast_177 (StartupHSMach.HSM.cutl HZ 1 naq_177).
Local Strategy expand [nar_178].
Definition nast_178 : acs := StartupHSMach.HSM.hole_st nar_178 nast_177.
Local Strategy expand [nast_178].
Definition naq_178 : plan := StartupHSMach.HSM.rest 1 naq_177.
Local Strategy expand [naq_178].
Lemma napc178 : nar_178 = CErr 4 (PHandoff HZ) nast_178.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_178)). Qed.
Lemma naln178 : StartupHSMach.HSM.lin 1 naq_177 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae178 : CK 2944 nast_177 naq_177 = CK 2943 nast_178 naq_178.
Proof. pose proof napc178 as H0. unfold nar_178 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2943 2944 None nast_177 naq_177 nast_178 nahz naln178 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_177) with naq_178 in H. exact H. Qed.
Definition nar_179 : cres := CK 2943 nast_178 (StartupHSMach.HSM.cutl HZ 1 naq_178).
Local Strategy expand [nar_179].
Definition nast_179 : acs := StartupHSMach.HSM.hole_st nar_179 nast_178.
Local Strategy expand [nast_179].
Definition naq_179 : plan := StartupHSMach.HSM.rest 1 naq_178.
Local Strategy expand [naq_179].
Lemma napc179 : nar_179 = CErr 4 (PHandoff HZ) nast_179.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_179)). Qed.
Lemma naln179 : StartupHSMach.HSM.lin 1 naq_178 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae179 : CK 2943 nast_178 naq_178 = CK 2942 nast_179 naq_179.
Proof. pose proof napc179 as H0. unfold nar_179 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2942 2943 None nast_178 naq_178 nast_179 nahz naln179 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_178) with naq_179 in H. exact H. Qed.
Definition nar_180 : cres := CK 2942 nast_179 (StartupHSMach.HSM.cutl HZ 1 naq_179).
Local Strategy expand [nar_180].
Definition nast_180 : acs := StartupHSMach.HSM.hole_st nar_180 nast_179.
Local Strategy expand [nast_180].
Definition naq_180 : plan := StartupHSMach.HSM.rest 1 naq_179.
Local Strategy expand [naq_180].
Lemma napc180 : nar_180 = CErr 4 (PHandoff HZ) nast_180.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_180)). Qed.
Lemma naln180 : StartupHSMach.HSM.lin 1 naq_179 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae180 : CK 2942 nast_179 naq_179 = CK 2941 nast_180 naq_180.
Proof. pose proof napc180 as H0. unfold nar_180 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2941 2942 None nast_179 naq_179 nast_180 nahz naln180 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_179) with naq_180 in H. exact H. Qed.
Definition nar_181 : cres := CK 2941 nast_180 (StartupHSMach.HSM.cutl HZ 1 naq_180).
Local Strategy expand [nar_181].
Definition nast_181 : acs := StartupHSMach.HSM.hole_st nar_181 nast_180.
Local Strategy expand [nast_181].
Definition naq_181 : plan := StartupHSMach.HSM.rest 1 naq_180.
Local Strategy expand [naq_181].
Lemma napc181 : nar_181 = CErr 4 (PHandoff HZ) nast_181.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_181)). Qed.
Lemma naln181 : StartupHSMach.HSM.lin 1 naq_180 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae181 : CK 2941 nast_180 naq_180 = CK 2940 nast_181 naq_181.
Proof. pose proof napc181 as H0. unfold nar_181 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2940 2941 None nast_180 naq_180 nast_181 nahz naln181 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_180) with naq_181 in H. exact H. Qed.
Definition nar_182 : cres := CK 2940 nast_181 (StartupHSMach.HSM.cutl HZ 1 naq_181).
Local Strategy expand [nar_182].
Definition nast_182 : acs := StartupHSMach.HSM.hole_st nar_182 nast_181.
Local Strategy expand [nast_182].
Definition naq_182 : plan := StartupHSMach.HSM.rest 1 naq_181.
Local Strategy expand [naq_182].
Lemma napc182 : nar_182 = CErr 4 (PHandoff HZ) nast_182.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_182)). Qed.
Lemma naln182 : StartupHSMach.HSM.lin 1 naq_181 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae182 : CK 2940 nast_181 naq_181 = CK 2939 nast_182 naq_182.
Proof. pose proof napc182 as H0. unfold nar_182 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2939 2940 None nast_181 naq_181 nast_182 nahz naln182 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_181) with naq_182 in H. exact H. Qed.
Definition nar_183 : cres := CK 2939 nast_182 (StartupHSMach.HSM.cutl HZ 1 naq_182).
Local Strategy expand [nar_183].
Definition nast_183 : acs := StartupHSMach.HSM.hole_st nar_183 nast_182.
Local Strategy expand [nast_183].
Definition naq_183 : plan := StartupHSMach.HSM.rest 1 naq_182.
Local Strategy expand [naq_183].
Lemma napc183 : nar_183 = CErr 4 (PHandoff HZ) nast_183.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_183)). Qed.
Lemma naln183 : StartupHSMach.HSM.lin 1 naq_182 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae183 : CK 2939 nast_182 naq_182 = CK 2938 nast_183 naq_183.
Proof. pose proof napc183 as H0. unfold nar_183 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2938 2939 None nast_182 naq_182 nast_183 nahz naln183 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_182) with naq_183 in H. exact H. Qed.
Definition nar_184 : cres := CK 2938 nast_183 (StartupHSMach.HSM.cutl HZ 1 naq_183).
Local Strategy expand [nar_184].
Definition nast_184 : acs := StartupHSMach.HSM.hole_st nar_184 nast_183.
Local Strategy expand [nast_184].
Definition naq_184 : plan := StartupHSMach.HSM.rest 1 naq_183.
Local Strategy expand [naq_184].
Lemma napc184 : nar_184 = CErr 4 (PHandoff HZ) nast_184.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_184)). Qed.
Lemma naln184 : StartupHSMach.HSM.lin 1 naq_183 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae184 : CK 2938 nast_183 naq_183 = CK 2937 nast_184 naq_184.
Proof. pose proof napc184 as H0. unfold nar_184 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2937 2938 None nast_183 naq_183 nast_184 nahz naln184 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_183) with naq_184 in H. exact H. Qed.
Definition nar_185 : cres := CK 2937 nast_184 (StartupHSMach.HSM.cutl HZ 1 naq_184).
Local Strategy expand [nar_185].
Definition nast_185 : acs := StartupHSMach.HSM.hole_st nar_185 nast_184.
Local Strategy expand [nast_185].
Definition naq_185 : plan := StartupHSMach.HSM.rest 1 naq_184.
Local Strategy expand [naq_185].
Lemma napc185 : nar_185 = CErr 4 (PHandoff HZ) nast_185.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_185)). Qed.
Lemma naln185 : StartupHSMach.HSM.lin 1 naq_184 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae185 : CK 2937 nast_184 naq_184 = CK 2936 nast_185 naq_185.
Proof. pose proof napc185 as H0. unfold nar_185 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2936 2937 None nast_184 naq_184 nast_185 nahz naln185 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_184) with naq_185 in H. exact H. Qed.
Definition nar_186 : cres := CK 2936 nast_185 (StartupHSMach.HSM.cutl HZ 1 naq_185).
Local Strategy expand [nar_186].
Definition nast_186 : acs := StartupHSMach.HSM.hole_st nar_186 nast_185.
Local Strategy expand [nast_186].
Definition naq_186 : plan := StartupHSMach.HSM.rest 1 naq_185.
Local Strategy expand [naq_186].
Lemma napc186 : nar_186 = CErr 4 (PHandoff HZ) nast_186.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_186)). Qed.
Lemma naln186 : StartupHSMach.HSM.lin 1 naq_185 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae186 : CK 2936 nast_185 naq_185 = CK 2935 nast_186 naq_186.
Proof. pose proof napc186 as H0. unfold nar_186 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2935 2936 None nast_185 naq_185 nast_186 nahz naln186 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_185) with naq_186 in H. exact H. Qed.
Definition nar_187 : cres := CK 2935 nast_186 (StartupHSMach.HSM.cutl HZ 1 naq_186).
Local Strategy expand [nar_187].
Definition nast_187 : acs := StartupHSMach.HSM.hole_st nar_187 nast_186.
Local Strategy expand [nast_187].
Definition naq_187 : plan := StartupHSMach.HSM.rest 1 naq_186.
Local Strategy expand [naq_187].
Lemma napc187 : nar_187 = CErr 4 (PHandoff HZ) nast_187.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_187)). Qed.
Lemma naln187 : StartupHSMach.HSM.lin 1 naq_186 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae187 : CK 2935 nast_186 naq_186 = CK 2934 nast_187 naq_187.
Proof. pose proof napc187 as H0. unfold nar_187 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2934 2935 None nast_186 naq_186 nast_187 nahz naln187 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_186) with naq_187 in H. exact H. Qed.
Lemma nahq3 : naq_187 = PHandoff (StartupHSMach.HSM.leaf_h naq_187).
Proof. vm_cast_no_check (@eq_refl plan naq_187). Qed.
Definition nach_3 : acs := StartupHSMach.HSM.opt_st (HSr (StartupHSMach.HSM.leaf_h naq_187)) nast_187.
Local Strategy expand [nach_3].
Lemma nahh3 : HSr (StartupHSMach.HSM.leaf_h naq_187) = Some nach_3.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some nach_3)). Qed.
Lemma nahp3 : StartupHSMach.HSM.ent_pre nast_187 (Some nach_3) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw3_0 : StartupHSMach.HSM.ent_win nast_187 (Some nach_3) 0 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw3_1 : StartupHSMach.HSM.ent_win nast_187 (Some nach_3) 1 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw3_2 : StartupHSMach.HSM.ent_win nast_187 (Some nach_3) 2 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw3_3 : StartupHSMach.HSM.ent_win nast_187 (Some nach_3) 3 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw3_4 : StartupHSMach.HSM.ent_win nast_187 (Some nach_3) 4 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw3_5 : StartupHSMach.HSM.ent_win nast_187 (Some nach_3) 5 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw3_6 : StartupHSMach.HSM.ent_win nast_187 (Some nach_3) 6 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw3_7 : StartupHSMach.HSM.ent_win nast_187 (Some nach_3) 7 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw3_8 : StartupHSMach.HSM.ent_win nast_187 (Some nach_3) 8 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw3_9 : StartupHSMach.HSM.ent_win nast_187 (Some nach_3) 9 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw3_10 : StartupHSMach.HSM.ent_win nast_187 (Some nach_3) 10 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw3_11 : StartupHSMach.HSM.ent_win nast_187 (Some nach_3) 11 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw3_12 : StartupHSMach.HSM.ent_win nast_187 (Some nach_3) 12 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw3_13 : StartupHSMach.HSM.ent_win nast_187 (Some nach_3) 13 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw3_14 : StartupHSMach.HSM.ent_win nast_187 (Some nach_3) 14 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw3_15 : StartupHSMach.HSM.ent_win nast_187 (Some nach_3) 15 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naha3 : forallb (fun b => b) (map (fun i => StartupHSMach.HSM.ent_win nast_187 (Some nach_3) i 16) (seq 0 16)) = true.
Proof. cbn [seq map forallb]. rewrite nahw3_0, nahw3_1, nahw3_2, nahw3_3, nahw3_4, nahw3_5, nahw3_6, nahw3_7, nahw3_8, nahw3_9, nahw3_10, nahw3_11, nahw3_12, nahw3_13, nahw3_14, nahw3_15. reflexivity. Qed.
Lemma nalf3 : CK 2934 nast_187 naq_187 = COk (AsanStartupCertNCm.NCM.lf_sh naq_187).
Proof. refine (eq_trans (f_equal (fun p => CK 2934 nast_187 p) nahq3) _). refine (eq_trans (AsanStartupCertN2k.N2K.leaf_ok ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2933 nast_187 (StartupHSMach.HSM.leaf_h naq_187) nach_3 16 eq_refl nahh3 nahp3 naha3) _). vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh naq_187))). Qed.
Lemma napt_T_1_1 : CK 2993 naba_2 nabka_2 = COk (AsanStartupCertNCm.NCM.lf_sh naq_64).
Proof. exact (eq_trans nae6 (eq_trans nae7 (eq_trans nae8 (eq_trans nae9 (eq_trans nae10 (eq_trans nae11 (eq_trans nae12 (eq_trans nae13 (eq_trans nae14 (eq_trans nae15 (eq_trans nae16 (eq_trans nae17 (eq_trans nae18 (eq_trans nae19 (eq_trans nae20 (eq_trans nae21 (eq_trans nae22 (eq_trans nae23 (eq_trans nae24 (eq_trans nae25 (eq_trans nae26 (eq_trans nae27 (eq_trans nae28 (eq_trans nae29 (eq_trans nae30 (eq_trans nae31 (eq_trans nae32 (eq_trans nae33 (eq_trans nae34 (eq_trans nae35 (eq_trans nae36 (eq_trans nae37 (eq_trans nae38 (eq_trans nae39 (eq_trans nae40 (eq_trans nae41 (eq_trans nae42 (eq_trans nae43 (eq_trans nae44 (eq_trans nae45 (eq_trans nae46 (eq_trans nae47 (eq_trans nae48 (eq_trans nae49 (eq_trans nae50 (eq_trans nae51 (eq_trans nae52 (eq_trans nae53 (eq_trans nae54 (eq_trans nae55 (eq_trans nae56 (eq_trans nae57 (eq_trans nae58 (eq_trans nae59 (eq_trans nae60 (eq_trans nae61 (eq_trans nae62 (eq_trans nae63 (eq_trans nae64 nalf1))))))))))))))))))))))))))))))))))))))))))))))))))))))))))). Qed.
Lemma napt_T_1_2 : CK 2993 nabb_2 nabkb_2 = COk (AsanStartupCertNCm.NCM.lf_sh naq_122).
Proof. exact (eq_trans nae65 (eq_trans nae66 (eq_trans nae67 (eq_trans nae68 (eq_trans nae69 (eq_trans nae70 (eq_trans nae71 (eq_trans nae72 (eq_trans nae73 (eq_trans nae74 (eq_trans nae75 (eq_trans nae76 (eq_trans nae77 (eq_trans nae78 (eq_trans nae79 (eq_trans nae80 (eq_trans nae81 (eq_trans nae82 (eq_trans nae83 (eq_trans nae84 (eq_trans nae85 (eq_trans nae86 (eq_trans nae87 (eq_trans nae88 (eq_trans nae89 (eq_trans nae90 (eq_trans nae91 (eq_trans nae92 (eq_trans nae93 (eq_trans nae94 (eq_trans nae95 (eq_trans nae96 (eq_trans nae97 (eq_trans nae98 (eq_trans nae99 (eq_trans nae100 (eq_trans nae101 (eq_trans nae102 (eq_trans nae103 (eq_trans nae104 (eq_trans nae105 (eq_trans nae106 (eq_trans nae107 (eq_trans nae108 (eq_trans nae109 (eq_trans nae110 (eq_trans nae111 (eq_trans nae112 (eq_trans nae113 (eq_trans nae114 (eq_trans nae115 (eq_trans nae116 (eq_trans nae117 (eq_trans nae118 (eq_trans nae119 (eq_trans nae120 (eq_trans nae121 (eq_trans nae122 nalf2)))))))))))))))))))))))))))))))))))))))))))))))))))))))))). Qed.
Lemma nabs2 : shape_eqb (AsanStartupCertNCm.NCM.lf_sh naq_64) (AsanStartupCertNCm.NCM.lf_sh naq_122) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma napt_T_1 : CK 2999 nasa_1 naqa_1 = COk (AsanStartupCertNCm.NCM.lf_sh naq_64).
Proof. exact (eq_trans nae1 (eq_trans nae2 (eq_trans nae3 (eq_trans nae4 (eq_trans nae5 (eq_trans (f_equal (fun p => CK 2994 nast_5 p) nabq2) (AsanStartupCertNAk.NAK.brk2_ok ASEGS ITv BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2993 nast_5 nabka_2 nabkb_2 naba_2 nabb_2 (AsanStartupCertNCm.NCM.lf_sh naq_64) (AsanStartupCertNCm.NCM.lf_sh naq_122) nabe2 nabn2 napt_T_1_1 napt_T_1_2 nabs2))))))). Qed.
Lemma napt_T_2 : CK 2999 nasb_1 naqb_1 = COk (AsanStartupCertNCm.NCM.lf_sh naq_187).
Proof. exact (eq_trans nae123 (eq_trans nae124 (eq_trans nae125 (eq_trans nae126 (eq_trans nae127 (eq_trans nae128 (eq_trans nae129 (eq_trans nae130 (eq_trans nae131 (eq_trans nae132 (eq_trans nae133 (eq_trans nae134 (eq_trans nae135 (eq_trans nae136 (eq_trans nae137 (eq_trans nae138 (eq_trans nae139 (eq_trans nae140 (eq_trans nae141 (eq_trans nae142 (eq_trans nae143 (eq_trans nae144 (eq_trans nae145 (eq_trans nae146 (eq_trans nae147 (eq_trans nae148 (eq_trans nae149 (eq_trans nae150 (eq_trans nae151 (eq_trans nae152 (eq_trans nae153 (eq_trans nae154 (eq_trans nae155 (eq_trans nae156 (eq_trans nae157 (eq_trans nae158 (eq_trans nae159 (eq_trans nae160 (eq_trans nae161 (eq_trans nae162 (eq_trans nae163 (eq_trans nae164 (eq_trans nae165 (eq_trans nae166 (eq_trans nae167 (eq_trans nae168 (eq_trans nae169 (eq_trans nae170 (eq_trans nae171 (eq_trans nae172 (eq_trans nae173 (eq_trans nae174 (eq_trans nae175 (eq_trans nae176 (eq_trans nae177 (eq_trans nae178 (eq_trans nae179 (eq_trans nae180 (eq_trans nae181 (eq_trans nae182 (eq_trans nae183 (eq_trans nae184 (eq_trans nae185 (eq_trans nae186 (eq_trans nae187 nalf3))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))). Qed.
Lemma napt_T : CK 3000 nast_0 naq_0 = COk (SCase naE_1 naM_1 (AsanStartupCertNCm.NCM.lf_sh naq_64) (AsanStartupCertNCm.NCM.lf_sh naq_187)).
Proof. exact (eq_trans nasp1 (eq_trans (f_equal2 (AsanStartupCertNCm.NCM.comb naE_1 naM_1) napt_T_1 napt_T_2) (AsanStartupCertNCm.NCM.comb_ok naE_1 naM_1 (AsanStartupCertNCm.NCM.lf_sh naq_64) (AsanStartupCertNCm.NCM.lf_sh naq_187)))). Qed.
Definition nash_f : shape := (SCase naE_1 naM_1 (AsanStartupCertNCm.NCM.lf_sh naq_64) (AsanStartupCertNCm.NCM.lf_sh naq_187)).
Local Strategy expand [nash_f].
Lemma nashE_f : nash_f = shapeD.
Proof. vm_cast_no_check (@eq_refl shape shapeD). Qed.
Lemma certDT_f : check ASEGS AHS.ITDn BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSD false) 0 400048 3000 None (AHC.stD false) startup_plan_segC = COk shapeD.
Proof.
  change (AHC.stD false) with nast_0. change startup_plan_segC with naq_0.
  fold StartupHSMach.HSM.BFUEL. rewrite <- nashE_f. exact napt_T.
Qed.
