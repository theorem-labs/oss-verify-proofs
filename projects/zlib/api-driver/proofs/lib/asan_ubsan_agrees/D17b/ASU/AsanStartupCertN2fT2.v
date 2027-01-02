(* SPDX-License-Identifier: MIT *)
(* Part 2 of 5 of AsanStartupCertN2fT's run (the target-limit twin: the same check at LIMIT_T) on the ASan+UBSan image for CONFIG_RSEQ = false (stage 2, startup2_plan),
   checked in the kernel piece by piece: every piece state is a plain Definition and every piece lemma is about the
   piece's own constant, so each piece is computed once; the pieces are joined by StartupHSMach.cut_step /
   check_split_*, AsanStartupCertNCm.split_both_c and StartupHSRunCut.rcut_prun_step. A state that the next part
   needs is read back once into a literal, with its equation. The literal table of StartupHSTab2_4.HST2L is forced once. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require AxSymExec3B.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlan2Asan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHoleStates. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHSChains.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require StartupHSMach StartupHSRunCut AsanStartupCertNCm AsanStartupCertN2k.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require StartupHSTab2_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require StartupHSMmap AsanStartupCertN2mm.
Import APC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertN2fT1.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Local Notation HZ := StartupHSMach.HSM.HZ.
Local Notation ITv := StartupHSTab2_4.HST2L.IT2L.
Local Notation HSr := (AHC.HS2 false).
(* chk's step budget (AsanHoleStates.chk's bfuel, a nat count, not an address), StartupHSMach's named constant *)
Local Notation BF := StartupHSMach.HSM.BFUEL.
Local Notation LIMIT_T := LinuxProcessSemantics.LinuxProcessSem.State.target_alloc_limit.
Local Notation CK F cs p := (check SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF F None cs p).

Definition n2wt : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTab2_4.HST2L.IT2L.
Lemma hz2 : HSr HZ = None.
Proof. vm_cast_no_check (@eq_refl (option acs) None). Qed.

Definition n2r_227 : cres := CK 2774 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xs_1 (StartupHSMach.HSM.cutl HZ 2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_1).
Local Strategy expand [n2r_227].
Definition n2st_227 : acs := StartupHSMach.HSM.hole_st n2r_227 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xs_1.
Local Strategy expand [n2st_227].
Definition n2q_227 : plan := StartupHSMach.HSM.rest 2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_1.
Local Strategy expand [n2q_227].
Lemma n2pc227 : n2r_227 = CErr 4 (PHandoff HZ) n2st_227.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_227)). Qed.
Lemma n2ln227 : StartupHSMach.HSM.lin 2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e227 : CK 2774 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xs_1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_1 = CK 2772 n2st_227 n2q_227.
Proof. pose proof n2pc227 as H0. unfold n2r_227 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2772 2774 None OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xs_1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_1 n2st_227 hz2 n2ln227 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_1) with n2q_227 in H. exact H. Qed.
Definition n2r_229 : cres := CK 2772 n2st_227 (StartupHSMach.HSM.cutl HZ 2 n2q_227).
Local Strategy expand [n2r_229].
Definition n2st_229 : acs := StartupHSMach.HSM.hole_st n2r_229 n2st_227.
Local Strategy expand [n2st_229].
Definition n2q_229 : plan := StartupHSMach.HSM.rest 2 n2q_227.
Local Strategy expand [n2q_229].
Lemma n2pc229 : n2r_229 = CErr 4 (PHandoff HZ) n2st_229.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_229)). Qed.
Lemma n2ln229 : StartupHSMach.HSM.lin 2 n2q_227 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e229 : CK 2772 n2st_227 n2q_227 = CK 2770 n2st_229 n2q_229.
Proof. pose proof n2pc229 as H0. unfold n2r_229 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2770 2772 None n2st_227 n2q_227 n2st_229 hz2 n2ln229 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_227) with n2q_229 in H. exact H. Qed.
Definition n2r_231 : cres := CK 2770 n2st_229 (StartupHSMach.HSM.cutl HZ 2 n2q_229).
Local Strategy expand [n2r_231].
Definition n2st_231 : acs := StartupHSMach.HSM.hole_st n2r_231 n2st_229.
Local Strategy expand [n2st_231].
Definition n2q_231 : plan := StartupHSMach.HSM.rest 2 n2q_229.
Local Strategy expand [n2q_231].
Lemma n2pc231 : n2r_231 = CErr 4 (PHandoff HZ) n2st_231.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_231)). Qed.
Lemma n2ln231 : StartupHSMach.HSM.lin 2 n2q_229 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e231 : CK 2770 n2st_229 n2q_229 = CK 2768 n2st_231 n2q_231.
Proof. pose proof n2pc231 as H0. unfold n2r_231 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2768 2770 None n2st_229 n2q_229 n2st_231 hz2 n2ln231 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_229) with n2q_231 in H. exact H. Qed.
Definition n2r_233 : cres := CK 2768 n2st_231 (StartupHSMach.HSM.cutl HZ 2 n2q_231).
Local Strategy expand [n2r_233].
Definition n2st_233 : acs := StartupHSMach.HSM.hole_st n2r_233 n2st_231.
Local Strategy expand [n2st_233].
Definition n2q_233 : plan := StartupHSMach.HSM.rest 2 n2q_231.
Local Strategy expand [n2q_233].
Lemma n2pc233 : n2r_233 = CErr 4 (PHandoff HZ) n2st_233.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_233)). Qed.
Lemma n2ln233 : StartupHSMach.HSM.lin 2 n2q_231 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e233 : CK 2768 n2st_231 n2q_231 = CK 2766 n2st_233 n2q_233.
Proof. pose proof n2pc233 as H0. unfold n2r_233 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2766 2768 None n2st_231 n2q_231 n2st_233 hz2 n2ln233 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_231) with n2q_233 in H. exact H. Qed.
Definition n2r_235 : cres := CK 2766 n2st_233 (StartupHSMach.HSM.cutl HZ 2 n2q_233).
Local Strategy expand [n2r_235].
Definition n2st_235 : acs := StartupHSMach.HSM.hole_st n2r_235 n2st_233.
Local Strategy expand [n2st_235].
Definition n2q_235 : plan := StartupHSMach.HSM.rest 2 n2q_233.
Local Strategy expand [n2q_235].
Lemma n2pc235 : n2r_235 = CErr 4 (PHandoff HZ) n2st_235.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_235)). Qed.
Lemma n2ln235 : StartupHSMach.HSM.lin 2 n2q_233 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e235 : CK 2766 n2st_233 n2q_233 = CK 2764 n2st_235 n2q_235.
Proof. pose proof n2pc235 as H0. unfold n2r_235 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2764 2766 None n2st_233 n2q_233 n2st_235 hz2 n2ln235 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_233) with n2q_235 in H. exact H. Qed.
Definition n2r_237 : cres := CK 2764 n2st_235 (StartupHSMach.HSM.cutl HZ 2 n2q_235).
Local Strategy expand [n2r_237].
Definition n2st_237 : acs := StartupHSMach.HSM.hole_st n2r_237 n2st_235.
Local Strategy expand [n2st_237].
Definition n2q_237 : plan := StartupHSMach.HSM.rest 2 n2q_235.
Local Strategy expand [n2q_237].
Lemma n2pc237 : n2r_237 = CErr 4 (PHandoff HZ) n2st_237.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_237)). Qed.
Lemma n2ln237 : StartupHSMach.HSM.lin 2 n2q_235 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e237 : CK 2764 n2st_235 n2q_235 = CK 2762 n2st_237 n2q_237.
Proof. pose proof n2pc237 as H0. unfold n2r_237 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2762 2764 None n2st_235 n2q_235 n2st_237 hz2 n2ln237 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_235) with n2q_237 in H. exact H. Qed.
Definition n2r_239 : cres := CK 2762 n2st_237 (StartupHSMach.HSM.cutl HZ 2 n2q_237).
Local Strategy expand [n2r_239].
Definition n2st_239 : acs := StartupHSMach.HSM.hole_st n2r_239 n2st_237.
Local Strategy expand [n2st_239].
Definition n2q_239 : plan := StartupHSMach.HSM.rest 2 n2q_237.
Local Strategy expand [n2q_239].
Lemma n2pc239 : n2r_239 = CErr 4 (PHandoff HZ) n2st_239.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_239)). Qed.
Lemma n2ln239 : StartupHSMach.HSM.lin 2 n2q_237 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e239 : CK 2762 n2st_237 n2q_237 = CK 2760 n2st_239 n2q_239.
Proof. pose proof n2pc239 as H0. unfold n2r_239 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2760 2762 None n2st_237 n2q_237 n2st_239 hz2 n2ln239 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_237) with n2q_239 in H. exact H. Qed.
Definition n2r_241 : cres := CK 2760 n2st_239 (StartupHSMach.HSM.cutl HZ 2 n2q_239).
Local Strategy expand [n2r_241].
Definition n2st_241 : acs := StartupHSMach.HSM.hole_st n2r_241 n2st_239.
Local Strategy expand [n2st_241].
Definition n2q_241 : plan := StartupHSMach.HSM.rest 2 n2q_239.
Local Strategy expand [n2q_241].
Lemma n2pc241 : n2r_241 = CErr 4 (PHandoff HZ) n2st_241.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_241)). Qed.
Lemma n2ln241 : StartupHSMach.HSM.lin 2 n2q_239 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e241 : CK 2760 n2st_239 n2q_239 = CK 2758 n2st_241 n2q_241.
Proof. pose proof n2pc241 as H0. unfold n2r_241 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2758 2760 None n2st_239 n2q_239 n2st_241 hz2 n2ln241 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_239) with n2q_241 in H. exact H. Qed.
Definition n2r_243 : cres := CK 2758 n2st_241 (StartupHSMach.HSM.cutl HZ 2 n2q_241).
Local Strategy expand [n2r_243].
Definition n2st_243 : acs := StartupHSMach.HSM.hole_st n2r_243 n2st_241.
Local Strategy expand [n2st_243].
Definition n2q_243 : plan := StartupHSMach.HSM.rest 2 n2q_241.
Local Strategy expand [n2q_243].
Lemma n2pc243 : n2r_243 = CErr 4 (PHandoff HZ) n2st_243.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_243)). Qed.
Lemma n2ln243 : StartupHSMach.HSM.lin 2 n2q_241 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e243 : CK 2758 n2st_241 n2q_241 = CK 2756 n2st_243 n2q_243.
Proof. pose proof n2pc243 as H0. unfold n2r_243 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2756 2758 None n2st_241 n2q_241 n2st_243 hz2 n2ln243 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_241) with n2q_243 in H. exact H. Qed.
Definition n2r_245 : cres := CK 2756 n2st_243 (StartupHSMach.HSM.cutl HZ 2 n2q_243).
Local Strategy expand [n2r_245].
Definition n2st_245 : acs := StartupHSMach.HSM.hole_st n2r_245 n2st_243.
Local Strategy expand [n2st_245].
Definition n2q_245 : plan := StartupHSMach.HSM.rest 2 n2q_243.
Local Strategy expand [n2q_245].
Lemma n2pc245 : n2r_245 = CErr 4 (PHandoff HZ) n2st_245.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_245)). Qed.
Lemma n2ln245 : StartupHSMach.HSM.lin 2 n2q_243 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e245 : CK 2756 n2st_243 n2q_243 = CK 2754 n2st_245 n2q_245.
Proof. pose proof n2pc245 as H0. unfold n2r_245 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2754 2756 None n2st_243 n2q_243 n2st_245 hz2 n2ln245 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_243) with n2q_245 in H. exact H. Qed.
Definition n2r_247 : cres := CK 2754 n2st_245 (StartupHSMach.HSM.cutl HZ 2 n2q_245).
Local Strategy expand [n2r_247].
Definition n2st_247 : acs := StartupHSMach.HSM.hole_st n2r_247 n2st_245.
Local Strategy expand [n2st_247].
Definition n2q_247 : plan := StartupHSMach.HSM.rest 2 n2q_245.
Local Strategy expand [n2q_247].
Lemma n2pc247 : n2r_247 = CErr 4 (PHandoff HZ) n2st_247.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_247)). Qed.
Lemma n2ln247 : StartupHSMach.HSM.lin 2 n2q_245 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e247 : CK 2754 n2st_245 n2q_245 = CK 2752 n2st_247 n2q_247.
Proof. pose proof n2pc247 as H0. unfold n2r_247 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2752 2754 None n2st_245 n2q_245 n2st_247 hz2 n2ln247 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_245) with n2q_247 in H. exact H. Qed.
Definition n2r_249 : cres := CK 2752 n2st_247 (StartupHSMach.HSM.cutl HZ 2 n2q_247).
Local Strategy expand [n2r_249].
Definition n2st_249 : acs := StartupHSMach.HSM.hole_st n2r_249 n2st_247.
Local Strategy expand [n2st_249].
Definition n2q_249 : plan := StartupHSMach.HSM.rest 2 n2q_247.
Local Strategy expand [n2q_249].
Lemma n2pc249 : n2r_249 = CErr 4 (PHandoff HZ) n2st_249.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_249)). Qed.
Lemma n2ln249 : StartupHSMach.HSM.lin 2 n2q_247 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e249 : CK 2752 n2st_247 n2q_247 = CK 2750 n2st_249 n2q_249.
Proof. pose proof n2pc249 as H0. unfold n2r_249 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2750 2752 None n2st_247 n2q_247 n2st_249 hz2 n2ln249 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_247) with n2q_249 in H. exact H. Qed.
Definition n2r_251 : cres := CK 2750 n2st_249 (StartupHSMach.HSM.cutl HZ 2 n2q_249).
Local Strategy expand [n2r_251].
Definition n2st_251 : acs := StartupHSMach.HSM.hole_st n2r_251 n2st_249.
Local Strategy expand [n2st_251].
Definition n2q_251 : plan := StartupHSMach.HSM.rest 2 n2q_249.
Local Strategy expand [n2q_251].
Lemma n2pc251 : n2r_251 = CErr 4 (PHandoff HZ) n2st_251.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_251)). Qed.
Lemma n2ln251 : StartupHSMach.HSM.lin 2 n2q_249 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e251 : CK 2750 n2st_249 n2q_249 = CK 2748 n2st_251 n2q_251.
Proof. pose proof n2pc251 as H0. unfold n2r_251 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2748 2750 None n2st_249 n2q_249 n2st_251 hz2 n2ln251 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_249) with n2q_251 in H. exact H. Qed.
Definition n2r_253 : cres := CK 2748 n2st_251 (StartupHSMach.HSM.cutl HZ 2 n2q_251).
Local Strategy expand [n2r_253].
Definition n2st_253 : acs := StartupHSMach.HSM.hole_st n2r_253 n2st_251.
Local Strategy expand [n2st_253].
Definition n2q_253 : plan := StartupHSMach.HSM.rest 2 n2q_251.
Local Strategy expand [n2q_253].
Lemma n2pc253 : n2r_253 = CErr 4 (PHandoff HZ) n2st_253.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_253)). Qed.
Lemma n2ln253 : StartupHSMach.HSM.lin 2 n2q_251 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e253 : CK 2748 n2st_251 n2q_251 = CK 2746 n2st_253 n2q_253.
Proof. pose proof n2pc253 as H0. unfold n2r_253 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2746 2748 None n2st_251 n2q_251 n2st_253 hz2 n2ln253 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_251) with n2q_253 in H. exact H. Qed.
Definition n2r_255 : cres := CK 2746 n2st_253 (StartupHSMach.HSM.cutl HZ 2 n2q_253).
Local Strategy expand [n2r_255].
Definition n2st_255 : acs := StartupHSMach.HSM.hole_st n2r_255 n2st_253.
Local Strategy expand [n2st_255].
Definition n2q_255 : plan := StartupHSMach.HSM.rest 2 n2q_253.
Local Strategy expand [n2q_255].
Lemma n2pc255 : n2r_255 = CErr 4 (PHandoff HZ) n2st_255.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_255)). Qed.
Lemma n2ln255 : StartupHSMach.HSM.lin 2 n2q_253 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e255 : CK 2746 n2st_253 n2q_253 = CK 2744 n2st_255 n2q_255.
Proof. pose proof n2pc255 as H0. unfold n2r_255 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2744 2746 None n2st_253 n2q_253 n2st_255 hz2 n2ln255 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_253) with n2q_255 in H. exact H. Qed.
Definition n2r_257 : cres := CK 2744 n2st_255 (StartupHSMach.HSM.cutl HZ 2 n2q_255).
Local Strategy expand [n2r_257].
Definition n2st_257 : acs := StartupHSMach.HSM.hole_st n2r_257 n2st_255.
Local Strategy expand [n2st_257].
Definition n2q_257 : plan := StartupHSMach.HSM.rest 2 n2q_255.
Local Strategy expand [n2q_257].
Lemma n2pc257 : n2r_257 = CErr 4 (PHandoff HZ) n2st_257.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_257)). Qed.
Lemma n2ln257 : StartupHSMach.HSM.lin 2 n2q_255 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e257 : CK 2744 n2st_255 n2q_255 = CK 2742 n2st_257 n2q_257.
Proof. pose proof n2pc257 as H0. unfold n2r_257 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2742 2744 None n2st_255 n2q_255 n2st_257 hz2 n2ln257 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_255) with n2q_257 in H. exact H. Qed.
Definition n2r_259 : cres := CK 2742 n2st_257 (StartupHSMach.HSM.cutl HZ 2 n2q_257).
Local Strategy expand [n2r_259].
Definition n2st_259 : acs := StartupHSMach.HSM.hole_st n2r_259 n2st_257.
Local Strategy expand [n2st_259].
Definition n2q_259 : plan := StartupHSMach.HSM.rest 2 n2q_257.
Local Strategy expand [n2q_259].
Lemma n2pc259 : n2r_259 = CErr 4 (PHandoff HZ) n2st_259.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_259)). Qed.
Lemma n2ln259 : StartupHSMach.HSM.lin 2 n2q_257 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e259 : CK 2742 n2st_257 n2q_257 = CK 2740 n2st_259 n2q_259.
Proof. pose proof n2pc259 as H0. unfold n2r_259 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2740 2742 None n2st_257 n2q_257 n2st_259 hz2 n2ln259 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_257) with n2q_259 in H. exact H. Qed.
Definition n2r_261 : cres := CK 2740 n2st_259 (StartupHSMach.HSM.cutl HZ 2 n2q_259).
Local Strategy expand [n2r_261].
Definition n2st_261 : acs := StartupHSMach.HSM.hole_st n2r_261 n2st_259.
Local Strategy expand [n2st_261].
Definition n2q_261 : plan := StartupHSMach.HSM.rest 2 n2q_259.
Local Strategy expand [n2q_261].
Lemma n2pc261 : n2r_261 = CErr 4 (PHandoff HZ) n2st_261.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_261)). Qed.
Lemma n2ln261 : StartupHSMach.HSM.lin 2 n2q_259 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e261 : CK 2740 n2st_259 n2q_259 = CK 2738 n2st_261 n2q_261.
Proof. pose proof n2pc261 as H0. unfold n2r_261 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2738 2740 None n2st_259 n2q_259 n2st_261 hz2 n2ln261 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_259) with n2q_261 in H. exact H. Qed.
Definition n2r_263 : cres := CK 2738 n2st_261 (StartupHSMach.HSM.cutl HZ 2 n2q_261).
Local Strategy expand [n2r_263].
Definition n2st_263 : acs := StartupHSMach.HSM.hole_st n2r_263 n2st_261.
Local Strategy expand [n2st_263].
Definition n2q_263 : plan := StartupHSMach.HSM.rest 2 n2q_261.
Local Strategy expand [n2q_263].
Lemma n2pc263 : n2r_263 = CErr 4 (PHandoff HZ) n2st_263.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_263)). Qed.
Lemma n2ln263 : StartupHSMach.HSM.lin 2 n2q_261 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e263 : CK 2738 n2st_261 n2q_261 = CK 2736 n2st_263 n2q_263.
Proof. pose proof n2pc263 as H0. unfold n2r_263 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2736 2738 None n2st_261 n2q_261 n2st_263 hz2 n2ln263 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_261) with n2q_263 in H. exact H. Qed.
Definition n2r_265 : cres := CK 2736 n2st_263 (StartupHSMach.HSM.cutl HZ 2 n2q_263).
Local Strategy expand [n2r_265].
Definition n2st_265 : acs := StartupHSMach.HSM.hole_st n2r_265 n2st_263.
Local Strategy expand [n2st_265].
Definition n2q_265 : plan := StartupHSMach.HSM.rest 2 n2q_263.
Local Strategy expand [n2q_265].
Lemma n2pc265 : n2r_265 = CErr 4 (PHandoff HZ) n2st_265.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_265)). Qed.
Lemma n2ln265 : StartupHSMach.HSM.lin 2 n2q_263 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e265 : CK 2736 n2st_263 n2q_263 = CK 2734 n2st_265 n2q_265.
Proof. pose proof n2pc265 as H0. unfold n2r_265 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2734 2736 None n2st_263 n2q_263 n2st_265 hz2 n2ln265 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_263) with n2q_265 in H. exact H. Qed.
Definition n2r_267 : cres := CK 2734 n2st_265 (StartupHSMach.HSM.cutl HZ 2 n2q_265).
Local Strategy expand [n2r_267].
Definition n2st_267 : acs := StartupHSMach.HSM.hole_st n2r_267 n2st_265.
Local Strategy expand [n2st_267].
Definition n2q_267 : plan := StartupHSMach.HSM.rest 2 n2q_265.
Local Strategy expand [n2q_267].
Lemma n2pc267 : n2r_267 = CErr 4 (PHandoff HZ) n2st_267.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_267)). Qed.
Lemma n2ln267 : StartupHSMach.HSM.lin 2 n2q_265 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e267 : CK 2734 n2st_265 n2q_265 = CK 2732 n2st_267 n2q_267.
Proof. pose proof n2pc267 as H0. unfold n2r_267 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2732 2734 None n2st_265 n2q_265 n2st_267 hz2 n2ln267 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_265) with n2q_267 in H. exact H. Qed.
Definition n2r_269 : cres := CK 2732 n2st_267 (StartupHSMach.HSM.cutl HZ 2 n2q_267).
Local Strategy expand [n2r_269].
Definition n2st_269 : acs := StartupHSMach.HSM.hole_st n2r_269 n2st_267.
Local Strategy expand [n2st_269].
Definition n2q_269 : plan := StartupHSMach.HSM.rest 2 n2q_267.
Local Strategy expand [n2q_269].
Lemma n2pc269 : n2r_269 = CErr 4 (PHandoff HZ) n2st_269.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_269)). Qed.
Lemma n2ln269 : StartupHSMach.HSM.lin 2 n2q_267 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e269 : CK 2732 n2st_267 n2q_267 = CK 2730 n2st_269 n2q_269.
Proof. pose proof n2pc269 as H0. unfold n2r_269 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2730 2732 None n2st_267 n2q_267 n2st_269 hz2 n2ln269 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_267) with n2q_269 in H. exact H. Qed.
Definition n2r_271 : cres := CK 2730 n2st_269 (StartupHSMach.HSM.cutl HZ 2 n2q_269).
Local Strategy expand [n2r_271].
Definition n2st_271 : acs := StartupHSMach.HSM.hole_st n2r_271 n2st_269.
Local Strategy expand [n2st_271].
Definition n2q_271 : plan := StartupHSMach.HSM.rest 2 n2q_269.
Local Strategy expand [n2q_271].
Lemma n2pc271 : n2r_271 = CErr 4 (PHandoff HZ) n2st_271.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_271)). Qed.
Lemma n2ln271 : StartupHSMach.HSM.lin 2 n2q_269 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e271 : CK 2730 n2st_269 n2q_269 = CK 2728 n2st_271 n2q_271.
Proof. pose proof n2pc271 as H0. unfold n2r_271 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2728 2730 None n2st_269 n2q_269 n2st_271 hz2 n2ln271 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_269) with n2q_271 in H. exact H. Qed.
Definition n2r_273 : cres := CK 2728 n2st_271 (StartupHSMach.HSM.cutl HZ 2 n2q_271).
Local Strategy expand [n2r_273].
Definition n2st_273 : acs := StartupHSMach.HSM.hole_st n2r_273 n2st_271.
Local Strategy expand [n2st_273].
Definition n2q_273 : plan := StartupHSMach.HSM.rest 2 n2q_271.
Local Strategy expand [n2q_273].
Lemma n2pc273 : n2r_273 = CErr 4 (PHandoff HZ) n2st_273.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_273)). Qed.
Lemma n2ln273 : StartupHSMach.HSM.lin 2 n2q_271 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e273 : CK 2728 n2st_271 n2q_271 = CK 2726 n2st_273 n2q_273.
Proof. pose proof n2pc273 as H0. unfold n2r_273 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2726 2728 None n2st_271 n2q_271 n2st_273 hz2 n2ln273 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_271) with n2q_273 in H. exact H. Qed.
Definition n2r_275 : cres := CK 2726 n2st_273 (StartupHSMach.HSM.cutl HZ 2 n2q_273).
Local Strategy expand [n2r_275].
Definition n2st_275 : acs := StartupHSMach.HSM.hole_st n2r_275 n2st_273.
Local Strategy expand [n2st_275].
Definition n2q_275 : plan := StartupHSMach.HSM.rest 2 n2q_273.
Local Strategy expand [n2q_275].
Lemma n2pc275 : n2r_275 = CErr 4 (PHandoff HZ) n2st_275.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_275)). Qed.
Lemma n2ln275 : StartupHSMach.HSM.lin 2 n2q_273 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e275 : CK 2726 n2st_273 n2q_273 = CK 2724 n2st_275 n2q_275.
Proof. pose proof n2pc275 as H0. unfold n2r_275 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2724 2726 None n2st_273 n2q_273 n2st_275 hz2 n2ln275 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_273) with n2q_275 in H. exact H. Qed.
Definition n2r_277 : cres := CK 2724 n2st_275 (StartupHSMach.HSM.cutl HZ 2 n2q_275).
Local Strategy expand [n2r_277].
Definition n2st_277 : acs := StartupHSMach.HSM.hole_st n2r_277 n2st_275.
Local Strategy expand [n2st_277].
Definition n2q_277 : plan := StartupHSMach.HSM.rest 2 n2q_275.
Local Strategy expand [n2q_277].
Lemma n2pc277 : n2r_277 = CErr 4 (PHandoff HZ) n2st_277.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_277)). Qed.
Lemma n2ln277 : StartupHSMach.HSM.lin 2 n2q_275 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e277 : CK 2724 n2st_275 n2q_275 = CK 2722 n2st_277 n2q_277.
Proof. pose proof n2pc277 as H0. unfold n2r_277 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2722 2724 None n2st_275 n2q_275 n2st_277 hz2 n2ln277 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_275) with n2q_277 in H. exact H. Qed.
Definition n2r_279 : cres := CK 2722 n2st_277 (StartupHSMach.HSM.cutl HZ 2 n2q_277).
Local Strategy expand [n2r_279].
Definition n2st_279 : acs := StartupHSMach.HSM.hole_st n2r_279 n2st_277.
Local Strategy expand [n2st_279].
Definition n2q_279 : plan := StartupHSMach.HSM.rest 2 n2q_277.
Local Strategy expand [n2q_279].
Lemma n2pc279 : n2r_279 = CErr 4 (PHandoff HZ) n2st_279.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_279)). Qed.
Lemma n2ln279 : StartupHSMach.HSM.lin 2 n2q_277 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e279 : CK 2722 n2st_277 n2q_277 = CK 2720 n2st_279 n2q_279.
Proof. pose proof n2pc279 as H0. unfold n2r_279 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2720 2722 None n2st_277 n2q_277 n2st_279 hz2 n2ln279 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_277) with n2q_279 in H. exact H. Qed.
Definition n2r_281 : cres := CK 2720 n2st_279 (StartupHSMach.HSM.cutl HZ 2 n2q_279).
Local Strategy expand [n2r_281].
Definition n2st_281 : acs := StartupHSMach.HSM.hole_st n2r_281 n2st_279.
Local Strategy expand [n2st_281].
Definition n2q_281 : plan := StartupHSMach.HSM.rest 2 n2q_279.
Local Strategy expand [n2q_281].
Lemma n2pc281 : n2r_281 = CErr 4 (PHandoff HZ) n2st_281.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_281)). Qed.
Lemma n2ln281 : StartupHSMach.HSM.lin 2 n2q_279 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e281 : CK 2720 n2st_279 n2q_279 = CK 2718 n2st_281 n2q_281.
Proof. pose proof n2pc281 as H0. unfold n2r_281 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2718 2720 None n2st_279 n2q_279 n2st_281 hz2 n2ln281 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_279) with n2q_281 in H. exact H. Qed.
Definition n2r_283 : cres := CK 2718 n2st_281 (StartupHSMach.HSM.cutl HZ 2 n2q_281).
Local Strategy expand [n2r_283].
Definition n2st_283 : acs := StartupHSMach.HSM.hole_st n2r_283 n2st_281.
Local Strategy expand [n2st_283].
Definition n2q_283 : plan := StartupHSMach.HSM.rest 2 n2q_281.
Local Strategy expand [n2q_283].
Lemma n2pc283 : n2r_283 = CErr 4 (PHandoff HZ) n2st_283.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_283)). Qed.
Lemma n2ln283 : StartupHSMach.HSM.lin 2 n2q_281 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e283 : CK 2718 n2st_281 n2q_281 = CK 2716 n2st_283 n2q_283.
Proof. pose proof n2pc283 as H0. unfold n2r_283 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2716 2718 None n2st_281 n2q_281 n2st_283 hz2 n2ln283 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_281) with n2q_283 in H. exact H. Qed.
Definition n2r_285 : cres := CK 2716 n2st_283 (StartupHSMach.HSM.cutl HZ 2 n2q_283).
Local Strategy expand [n2r_285].
Definition n2st_285 : acs := StartupHSMach.HSM.hole_st n2r_285 n2st_283.
Local Strategy expand [n2st_285].
Definition n2q_285 : plan := StartupHSMach.HSM.rest 2 n2q_283.
Local Strategy expand [n2q_285].
Lemma n2pc285 : n2r_285 = CErr 4 (PHandoff HZ) n2st_285.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_285)). Qed.
Lemma n2ln285 : StartupHSMach.HSM.lin 2 n2q_283 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e285 : CK 2716 n2st_283 n2q_283 = CK 2714 n2st_285 n2q_285.
Proof. pose proof n2pc285 as H0. unfold n2r_285 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2714 2716 None n2st_283 n2q_283 n2st_285 hz2 n2ln285 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_283) with n2q_285 in H. exact H. Qed.
Definition n2r_287 : cres := CK 2714 n2st_285 (StartupHSMach.HSM.cutl HZ 2 n2q_285).
Local Strategy expand [n2r_287].
Definition n2st_287 : acs := StartupHSMach.HSM.hole_st n2r_287 n2st_285.
Local Strategy expand [n2st_287].
Definition n2q_287 : plan := StartupHSMach.HSM.rest 2 n2q_285.
Local Strategy expand [n2q_287].
Lemma n2pc287 : n2r_287 = CErr 4 (PHandoff HZ) n2st_287.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_287)). Qed.
Lemma n2ln287 : StartupHSMach.HSM.lin 2 n2q_285 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e287 : CK 2714 n2st_285 n2q_285 = CK 2712 n2st_287 n2q_287.
Proof. pose proof n2pc287 as H0. unfold n2r_287 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2712 2714 None n2st_285 n2q_285 n2st_287 hz2 n2ln287 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_285) with n2q_287 in H. exact H. Qed.
Definition n2bc_288 := StartupHSRunCut.RCUT.rcut_bc n2st_287.
Local Strategy expand [n2bc_288].
Definition n2kx_288 := StartupHSRunCut.RCUT.rcut_kx n2st_287.
Local Strategy expand [n2kx_288].
Definition n2l_288_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_288 n2kx_288 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_287 ++ STOPS BOTH) 102 (StartupHSRunCut.RCUT.rcut_start n2st_287).
Local Strategy expand [n2l_288_1].
Lemma n2w288_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_288_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_288_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_288 n2kx_288 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_287 ++ STOPS BOTH) 102 n2l_288_1.
Local Strategy expand [n2l_288_2].
Lemma n2w288_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_288_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_288_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_288 n2kx_288 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_287 ++ STOPS BOTH) 102 n2l_288_2.
Local Strategy expand [n2l_288_3].
Lemma n2w288_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_288_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_288_4 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_288 n2kx_288 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_287 ++ STOPS BOTH) 102 n2l_288_3.
Local Strategy expand [n2l_288_4].
Lemma n2w288_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_288_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_288 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_288 n2kx_288 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_287 ++ STOPS BOTH) (BF - (102 + (102 + (102 + (102))))%nat) n2l_288_4.
Local Strategy expand [n2fs_288].
Lemma n2wf288 : StartupHSMach.HSM.warm_ss n2fs_288 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_288 : list sentry := StartupHSMach.HSM.cl_log n2fs_288.
Local Strategy expand [n2lg_288].
Lemma n2wg288 : StartupHSMach.HSM.warm_list n2lg_288 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_288_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_288_8].
Definition n2xc_288_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_288 (StartupHSMach.HSM.win n2lg_288 7 8 (length n2lg_288)) n2xc_288_8.
Local Strategy expand [n2xc_288_7].
Lemma n2wx288_7 : StartupHSMach.HSM.warm_pair n2xc_288_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_288_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_288 (StartupHSMach.HSM.win n2lg_288 6 8 (length n2lg_288)) n2xc_288_7.
Local Strategy expand [n2xc_288_6].
Lemma n2wx288_6 : StartupHSMach.HSM.warm_pair n2xc_288_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_288_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_288 (StartupHSMach.HSM.win n2lg_288 5 8 (length n2lg_288)) n2xc_288_6.
Local Strategy expand [n2xc_288_5].
Lemma n2wx288_5 : StartupHSMach.HSM.warm_pair n2xc_288_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_288_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_288 (StartupHSMach.HSM.win n2lg_288 4 8 (length n2lg_288)) n2xc_288_5.
Local Strategy expand [n2xc_288_4].
Lemma n2wx288_4 : StartupHSMach.HSM.warm_pair n2xc_288_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_288_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_288 (StartupHSMach.HSM.win n2lg_288 3 8 (length n2lg_288)) n2xc_288_4.
Local Strategy expand [n2xc_288_3].
Lemma n2wx288_3 : StartupHSMach.HSM.warm_pair n2xc_288_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_288_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_288 (StartupHSMach.HSM.win n2lg_288 2 8 (length n2lg_288)) n2xc_288_3.
Local Strategy expand [n2xc_288_2].
Lemma n2wx288_2 : StartupHSMach.HSM.warm_pair n2xc_288_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_288_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_288 (StartupHSMach.HSM.win n2lg_288 1 8 (length n2lg_288)) n2xc_288_2.
Local Strategy expand [n2xc_288_1].
Lemma n2wx288_1 : StartupHSMach.HSM.warm_pair n2xc_288_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_288_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_288 (StartupHSMach.HSM.win n2lg_288 0 8 (length n2lg_288)) n2xc_288_1.
Local Strategy expand [n2xc_288_0].
Lemma n2wx288_0 : StartupHSMach.HSM.warm_pair n2xc_288_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE288 : AxSymExec3B.AX2B.mk_stxs n2bc_288 n2lg_288 AxSymExec3B.AX2B.nt_empty = n2xc_288_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_288 n2lg_288 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_288 := StartupHSMach.HSM.cl_scan n2bc_288 n2fs_288 n2xc_288_0.
Local Strategy expand [n2sc_288].
Lemma n2ws288 : StartupHSMach.HSM.warm_pair n2sc_288 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_288 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_288)) (fst n2xc_288_0).
Local Strategy expand [n2gl_288].
Lemma n2wl288 : AsanStartupCertN2k.N2K.warm_pt n2gl_288 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_288_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_288 (fst n2xc_288_0) n2gl_288 (StartupHSMach.HSM.win (s_know n2fs_288) 0 16 (length (s_know n2fs_288))) (StartupHSMach.HSM.win (fst (fst n2sc_288)) 0 16 (length (s_know n2fs_288))).
Local Strategy expand [n2en_288_0].
Lemma n2we288_0 : StartupHSMach.HSM.warm_list n2en_288_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_288_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_288 (fst n2xc_288_0) n2gl_288 (StartupHSMach.HSM.win (s_know n2fs_288) 1 16 (length (s_know n2fs_288))) (StartupHSMach.HSM.win (fst (fst n2sc_288)) 1 16 (length (s_know n2fs_288))).
Local Strategy expand [n2en_288_1].
Lemma n2we288_1 : StartupHSMach.HSM.warm_list n2en_288_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_288_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_288 (fst n2xc_288_0) n2gl_288 (StartupHSMach.HSM.win (s_know n2fs_288) 2 16 (length (s_know n2fs_288))) (StartupHSMach.HSM.win (fst (fst n2sc_288)) 2 16 (length (s_know n2fs_288))).
Local Strategy expand [n2en_288_2].
Lemma n2we288_2 : StartupHSMach.HSM.warm_list n2en_288_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_288_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_288 (fst n2xc_288_0) n2gl_288 (StartupHSMach.HSM.win (s_know n2fs_288) 3 16 (length (s_know n2fs_288))) (StartupHSMach.HSM.win (fst (fst n2sc_288)) 3 16 (length (s_know n2fs_288))).
Local Strategy expand [n2en_288_3].
Lemma n2we288_3 : StartupHSMach.HSM.warm_list n2en_288_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_288_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_288 (fst n2xc_288_0) n2gl_288 (StartupHSMach.HSM.win (s_know n2fs_288) 4 16 (length (s_know n2fs_288))) (StartupHSMach.HSM.win (fst (fst n2sc_288)) 4 16 (length (s_know n2fs_288))).
Local Strategy expand [n2en_288_4].
Lemma n2we288_4 : StartupHSMach.HSM.warm_list n2en_288_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_288_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_288 (fst n2xc_288_0) n2gl_288 (StartupHSMach.HSM.win (s_know n2fs_288) 5 16 (length (s_know n2fs_288))) (StartupHSMach.HSM.win (fst (fst n2sc_288)) 5 16 (length (s_know n2fs_288))).
Local Strategy expand [n2en_288_5].
Lemma n2we288_5 : StartupHSMach.HSM.warm_list n2en_288_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_288_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_288 (fst n2xc_288_0) n2gl_288 (StartupHSMach.HSM.win (s_know n2fs_288) 6 16 (length (s_know n2fs_288))) (StartupHSMach.HSM.win (fst (fst n2sc_288)) 6 16 (length (s_know n2fs_288))).
Local Strategy expand [n2en_288_6].
Lemma n2we288_6 : StartupHSMach.HSM.warm_list n2en_288_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_288_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_288 (fst n2xc_288_0) n2gl_288 (StartupHSMach.HSM.win (s_know n2fs_288) 7 16 (length (s_know n2fs_288))) (StartupHSMach.HSM.win (fst (fst n2sc_288)) 7 16 (length (s_know n2fs_288))).
Local Strategy expand [n2en_288_7].
Lemma n2we288_7 : StartupHSMach.HSM.warm_list n2en_288_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_288_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_288 (fst n2xc_288_0) n2gl_288 (StartupHSMach.HSM.win (s_know n2fs_288) 8 16 (length (s_know n2fs_288))) (StartupHSMach.HSM.win (fst (fst n2sc_288)) 8 16 (length (s_know n2fs_288))).
Local Strategy expand [n2en_288_8].
Lemma n2we288_8 : StartupHSMach.HSM.warm_list n2en_288_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_288_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_288 (fst n2xc_288_0) n2gl_288 (StartupHSMach.HSM.win (s_know n2fs_288) 9 16 (length (s_know n2fs_288))) (StartupHSMach.HSM.win (fst (fst n2sc_288)) 9 16 (length (s_know n2fs_288))).
Local Strategy expand [n2en_288_9].
Lemma n2we288_9 : StartupHSMach.HSM.warm_list n2en_288_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_288_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_288 (fst n2xc_288_0) n2gl_288 (StartupHSMach.HSM.win (s_know n2fs_288) 10 16 (length (s_know n2fs_288))) (StartupHSMach.HSM.win (fst (fst n2sc_288)) 10 16 (length (s_know n2fs_288))).
Local Strategy expand [n2en_288_10].
Lemma n2we288_10 : StartupHSMach.HSM.warm_list n2en_288_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_288_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_288 (fst n2xc_288_0) n2gl_288 (StartupHSMach.HSM.win (s_know n2fs_288) 11 16 (length (s_know n2fs_288))) (StartupHSMach.HSM.win (fst (fst n2sc_288)) 11 16 (length (s_know n2fs_288))).
Local Strategy expand [n2en_288_11].
Lemma n2we288_11 : StartupHSMach.HSM.warm_list n2en_288_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_288_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_288 (fst n2xc_288_0) n2gl_288 (StartupHSMach.HSM.win (s_know n2fs_288) 12 16 (length (s_know n2fs_288))) (StartupHSMach.HSM.win (fst (fst n2sc_288)) 12 16 (length (s_know n2fs_288))).
Local Strategy expand [n2en_288_12].
Lemma n2we288_12 : StartupHSMach.HSM.warm_list n2en_288_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_288_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_288 (fst n2xc_288_0) n2gl_288 (StartupHSMach.HSM.win (s_know n2fs_288) 13 16 (length (s_know n2fs_288))) (StartupHSMach.HSM.win (fst (fst n2sc_288)) 13 16 (length (s_know n2fs_288))).
Local Strategy expand [n2en_288_13].
Lemma n2we288_13 : StartupHSMach.HSM.warm_list n2en_288_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_288_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_288 (fst n2xc_288_0) n2gl_288 (StartupHSMach.HSM.win (s_know n2fs_288) 14 16 (length (s_know n2fs_288))) (StartupHSMach.HSM.win (fst (fst n2sc_288)) 14 16 (length (s_know n2fs_288))).
Local Strategy expand [n2en_288_14].
Lemma n2we288_14 : StartupHSMach.HSM.warm_list n2en_288_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_288_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_288 (fst n2xc_288_0) n2gl_288 (StartupHSMach.HSM.win (s_know n2fs_288) 15 16 (length (s_know n2fs_288))) (StartupHSMach.HSM.win (fst (fst n2sc_288)) 15 16 (length (s_know n2fs_288))).
Local Strategy expand [n2en_288_15].
Lemma n2we288_15 : StartupHSMach.HSM.warm_list n2en_288_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_288 : list kentry := concat [n2en_288_0; n2en_288_1; n2en_288_2; n2en_288_3; n2en_288_4; n2en_288_5; n2en_288_6; n2en_288_7; n2en_288_8; n2en_288_9; n2en_288_10; n2en_288_11; n2en_288_12; n2en_288_13; n2en_288_14; n2en_288_15].
Local Strategy expand [n2en_288].
Lemma n2eE288 : AxSymExec3B.AX2B.entriesG n2bc_288 (fst n2xc_288_0) n2gl_288 (s_know n2fs_288) (fst (fst n2sc_288)) = n2en_288.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_288 (fst n2xc_288_0) n2gl_288 (s_know n2fs_288) (fst (fst n2sc_288)) 16 eq_refl). reflexivity. Qed.
Definition n2st_288 : acs := StartupHSMach.HSM.cl_mk 453 n2st_287 n2fs_288 (StartupHSMach.HSM.cl_kn n2fs_288 n2lg_288 (StartupHSMach.HSM.cl_sp n2bc_288 n2xc_288_0) n2en_288).
Local Strategy expand [n2st_288].
Lemma n2wt288 : StartupHSMach.HSM.warm_acs n2st_288 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_288 : plan := StartupHSMach.HSM.rest 1 n2q_287.
Local Strategy expand [n2q_288].
Lemma n2gE288 : StartupHSMach.HSM.cl_log n2fs_288 = n2lg_288.
Proof. exact eq_refl. Qed.
Lemma n2xF288 : StartupHSMach.HSM.cl_stx n2bc_288 n2lg_288 = n2xc_288_0.
Proof. exact n2xE288. Qed.
Lemma n2sE288 : StartupHSMach.HSM.cl_scan n2bc_288 n2fs_288 n2xc_288_0 = n2sc_288.
Proof. exact eq_refl. Qed.
Lemma n2lE288 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_288)) (fst n2xc_288_0) = n2gl_288.
Proof. exact eq_refl. Qed.
Lemma n2eF288 : StartupHSMach.HSM.cl_en n2bc_288 n2fs_288 n2xc_288_0 (StartupHSMach.HSM.cl_scan n2bc_288 n2fs_288 n2xc_288_0) = n2en_288.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE288. rewrite n2lE288. exact n2eE288. Qed.
Lemma n2cc288 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_288 n2st_287 n2fs_288 = Some n2st_288.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_288 n2st_287 n2fs_288). rewrite n2gE288. rewrite n2xF288. rewrite n2eF288. exact eq_refl. Qed.
Lemma n2ra288 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_288 n2kx_288 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_287 ++ STOPS BOTH) (102 + (102 + (102 + (102))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_287) = n2l_288_4.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_288_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_288_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_288_3; reflexivity|]. unfold n2l_288_4; reflexivity. Qed.
Lemma n2bk288 : StartupHSRunCut.RCUT.rcut_bc n2st_287 = n2bc_288.
Proof. unfold n2bc_288. reflexivity. Qed.
Lemma n2kk288 : StartupHSRunCut.RCUT.rcut_kx n2st_287 = n2kx_288.
Proof. unfold n2kx_288. reflexivity. Qed.
Lemma n2qr288 : n2q_287 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_287) (AsanStartupCertNCm.NCM.pr_k n2q_287).
Proof. vm_cast_no_check (@eq_refl plan n2q_287). Qed.
Lemma n2fk288 : fresh_ok 453 n2st_287 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq288 : Nat.leb (102 + (102 + (102 + (102))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e288 : CK 2712 n2st_287 n2q_287 = CK 2711 n2st_288 n2q_288.
Proof. pose proof n2cc288 as H0. unfold n2fs_288 in H0. refine (eq_trans (f_equal (fun p => CK 2712 n2st_287 p) n2qr288) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF 2711 n2st_287 (AsanStartupCertNCm.NCM.pr_stops n2q_287) (AsanStartupCertNCm.NCM.pr_k n2q_287) (102 + (102 + (102 + (102))))%nat n2bc_288 n2kx_288 n2l_288_4 n2st_288 n2bk288 n2kk288 n2fk288 n2lq288 n2ra288 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_287) with n2q_288 in H. exact H. Qed.
Definition n2ma_289 := StartupHSMmap.HMM.mn_args BOTH 453 LIMIT_T n2st_288 true.
Local Strategy expand [n2ma_289].
Lemma n2wma289 : StartupHSMach.HSM.warm_opt n2ma_289 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mf_289 := StartupHSMmap.HMM.mo_kf BOTH n2st_288 n2ma_289.
Local Strategy expand [n2mf_289].
Lemma n2wmf289 : StartupHSMach.HSM.warm_list n2mf_289 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mgq_289_0 := StartupHSMmap.HMM.gk_part BOTH (kn n2st_288) (a_maps n2st_288) (StartupHSMmap.HMM.hq 0 (kn n2st_288)).
Local Strategy expand [n2mgq_289_0].
Lemma n2wmq289_0 : StartupHSMach.HSM.warm_list n2mgq_289_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mgq_289_1 := StartupHSMmap.HMM.gk_part BOTH (kn n2st_288) (a_maps n2st_288) (StartupHSMmap.HMM.hq 1 (kn n2st_288)).
Local Strategy expand [n2mgq_289_1].
Lemma n2wmq289_1 : StartupHSMach.HSM.warm_list n2mgq_289_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mgq_289_2 := StartupHSMmap.HMM.gk_part BOTH (kn n2st_288) (a_maps n2st_288) (StartupHSMmap.HMM.hq 2 (kn n2st_288)).
Local Strategy expand [n2mgq_289_2].
Lemma n2wmq289_2 : StartupHSMach.HSM.warm_list n2mgq_289_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mgq_289_3 := StartupHSMmap.HMM.gk_part BOTH (kn n2st_288) (a_maps n2st_288) (StartupHSMmap.HMM.hq 3 (kn n2st_288)).
Local Strategy expand [n2mgq_289_3].
Lemma n2wmq289_3 : StartupHSMach.HSM.warm_list n2mgq_289_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mg_289 := StartupHSMmap.HMM.gk_join BOTH [n2mgq_289_0; n2mgq_289_1; n2mgq_289_2; n2mgq_289_3].
Local Strategy expand [n2mg_289].
Lemma n2wmg289 : StartupHSMach.HSM.warm_list n2mg_289 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mc_289 : acs := StartupHSMmap.HMM.mo_c1 n2st_288 KRW true n2ma_289 n2mf_289 n2mg_289.
Local Strategy expand [n2mc_289].
Lemma n2wmc289 : StartupHSMach.HSM.warm_acs n2mc_289 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mo_289 := StartupHSMmap.HMM.mo_fin BOTH LIMIT_T n2st_288 true n2ma_289 n2mc_289.
Local Strategy expand [n2mo_289].
Lemma n2wmo289 : StartupHSMach.HSM.warm_opt n2mo_289 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2st_289 : acs := StartupHSMmap.HMM.optd n2mo_289 n2st_288.
Local Strategy expand [n2st_289].
Lemma n2wt289 : StartupHSMach.HSM.warm_acs n2st_289 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_289 : plan := StartupHSMach.HSM.rest 1 n2q_288.
Local Strategy expand [n2q_289].
Definition n2ka_289 : plan := AsanStartupCertN2mm.N2MM.pm_ka n2q_288.
Local Strategy expand [n2ka_289].
Lemma n2cq289 : StartupHSMach.HSM.cutl HZ 1 n2q_288 = PMmap n2ka_289 (PHandoff HZ).
Proof. vm_cast_no_check (@eq_refl plan (PMmap n2ka_289 (PHandoff HZ))). Qed.
Lemma n2gt289 : mmap_gate n2st_288 = Some (3%Z, 34%Z, true).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z * bool)) (Some (3%Z, 34%Z, true))). Qed.
Lemma n2ec289 : is_ecall_at SEGS n2st_288 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2moe289 : n2mo_289 = Some n2st_289.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some n2st_289)). Qed.
Lemma n2mn289 : mmap_null BOTH 453 LIMIT_T n2st_288 KRW true true = Some n2st_289.
Proof. rewrite (StartupHSMmap.HMM.mmap_null_staged_o BOTH 453 LIMIT_T n2st_288 KRW true true). rewrite (StartupHSMmap.HMM.mn_kg_windows BOTH n2st_288). exact n2moe289. Qed.
Lemma n2pc289 : CK 2711 n2st_288 (StartupHSMach.HSM.cutl HZ 1 n2q_288) = CErr 4 (PHandoff HZ) n2st_289.
Proof. rewrite n2cq289. refine (AsanStartupCertN2mm.N2MM.pmmap_handoff SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF 2709 n2st_288 n2ka_289 HZ n2st_289 n2ec289 _ hz2). rewrite (AsanStartupCertN2mm.N2MM.node_mmap2_null BOTH 453 LIMIT_T n2st_288 n2gt289). rewrite n2mn289. reflexivity. Qed.
Lemma n2ln289 : StartupHSMach.HSM.lin 1 n2q_288 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e289 : CK 2711 n2st_288 n2q_288 = CK 2710 n2st_289 n2q_289.
Proof. pose proof n2pc289 as H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2710 2711 None n2st_288 n2q_288 n2st_289 hz2 n2ln289 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_288) with n2q_289 in H. exact H. Qed.
Definition n2bc_290 := StartupHSRunCut.RCUT.rcut_bc n2st_289.
Local Strategy expand [n2bc_290].
Definition n2kx_290 := StartupHSRunCut.RCUT.rcut_kx n2st_289.
Local Strategy expand [n2kx_290].
Definition n2l_290_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 (StartupHSRunCut.RCUT.rcut_start n2st_289).
Local Strategy expand [n2l_290_1].
Lemma n2w290_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_290_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 n2l_290_1.
Local Strategy expand [n2l_290_2].
Lemma n2w290_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_290_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 n2l_290_2.
Local Strategy expand [n2l_290_3].
Lemma n2w290_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_290_4 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 n2l_290_3.
Local Strategy expand [n2l_290_4].
Lemma n2w290_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_290_5 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 n2l_290_4.
Local Strategy expand [n2l_290_5].
Lemma n2w290_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_290_6 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 n2l_290_5.
Local Strategy expand [n2l_290_6].
Lemma n2w290_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_290_7 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 n2l_290_6.
Local Strategy expand [n2l_290_7].
Lemma n2w290_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_290_8 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 n2l_290_7.
Local Strategy expand [n2l_290_8].
Lemma n2w290_8 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_290_9 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 n2l_290_8.
Local Strategy expand [n2l_290_9].
Lemma n2w290_9 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_290_10 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 n2l_290_9.
Local Strategy expand [n2l_290_10].
Lemma n2w290_10 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_290_11 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 n2l_290_10.
Local Strategy expand [n2l_290_11].
Lemma n2w290_11 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_290_12 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 n2l_290_11.
Local Strategy expand [n2l_290_12].
Lemma n2w290_12 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_290_13 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 n2l_290_12.
Local Strategy expand [n2l_290_13].
Lemma n2w290_13 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_290_14 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 n2l_290_13.
Local Strategy expand [n2l_290_14].
Lemma n2w290_14 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_290_15 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 n2l_290_14.
Local Strategy expand [n2l_290_15].
Lemma n2w290_15 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_290_16 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 n2l_290_15.
Local Strategy expand [n2l_290_16].
Lemma n2w290_16 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_290_17 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 n2l_290_16.
Local Strategy expand [n2l_290_17].
Lemma n2w290_17 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_290_18 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 n2l_290_17.
Local Strategy expand [n2l_290_18].
Lemma n2w290_18 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_290_19 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 n2l_290_18.
Local Strategy expand [n2l_290_19].
Lemma n2w290_19 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_290_20 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) 40 n2l_290_19.
Local Strategy expand [n2l_290_20].
Lemma n2w290_20 : AsanStartupCertNCm.NCM.warm_rcl n2l_290_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_290 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) (BF - (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat) n2l_290_20.
Local Strategy expand [n2fs_290].
Lemma n2wf290 : StartupHSMach.HSM.warm_ss n2fs_290 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_290 : list sentry := StartupHSMach.HSM.cl_log n2fs_290.
Local Strategy expand [n2lg_290].
Lemma n2wg290 : StartupHSMach.HSM.warm_list n2lg_290 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_290_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_290_8].
Definition n2xc_290_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_290 (StartupHSMach.HSM.win n2lg_290 7 8 (length n2lg_290)) n2xc_290_8.
Local Strategy expand [n2xc_290_7].
Lemma n2wx290_7 : StartupHSMach.HSM.warm_pair n2xc_290_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_290_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_290 (StartupHSMach.HSM.win n2lg_290 6 8 (length n2lg_290)) n2xc_290_7.
Local Strategy expand [n2xc_290_6].
Lemma n2wx290_6 : StartupHSMach.HSM.warm_pair n2xc_290_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_290_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_290 (StartupHSMach.HSM.win n2lg_290 5 8 (length n2lg_290)) n2xc_290_6.
Local Strategy expand [n2xc_290_5].
Lemma n2wx290_5 : StartupHSMach.HSM.warm_pair n2xc_290_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_290_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_290 (StartupHSMach.HSM.win n2lg_290 4 8 (length n2lg_290)) n2xc_290_5.
Local Strategy expand [n2xc_290_4].
Lemma n2wx290_4 : StartupHSMach.HSM.warm_pair n2xc_290_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_290_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_290 (StartupHSMach.HSM.win n2lg_290 3 8 (length n2lg_290)) n2xc_290_4.
Local Strategy expand [n2xc_290_3].
Lemma n2wx290_3 : StartupHSMach.HSM.warm_pair n2xc_290_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_290_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_290 (StartupHSMach.HSM.win n2lg_290 2 8 (length n2lg_290)) n2xc_290_3.
Local Strategy expand [n2xc_290_2].
Lemma n2wx290_2 : StartupHSMach.HSM.warm_pair n2xc_290_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_290_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_290 (StartupHSMach.HSM.win n2lg_290 1 8 (length n2lg_290)) n2xc_290_2.
Local Strategy expand [n2xc_290_1].
Lemma n2wx290_1 : StartupHSMach.HSM.warm_pair n2xc_290_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_290_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_290 (StartupHSMach.HSM.win n2lg_290 0 8 (length n2lg_290)) n2xc_290_1.
Local Strategy expand [n2xc_290_0].
Lemma n2wx290_0 : StartupHSMach.HSM.warm_pair n2xc_290_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE290 : AxSymExec3B.AX2B.mk_stxs n2bc_290 n2lg_290 AxSymExec3B.AX2B.nt_empty = n2xc_290_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_290 n2lg_290 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_290 := StartupHSMach.HSM.cl_scan n2bc_290 n2fs_290 n2xc_290_0.
Local Strategy expand [n2sc_290].
Lemma n2ws290 : StartupHSMach.HSM.warm_pair n2sc_290 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_290 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_290)) (fst n2xc_290_0).
Local Strategy expand [n2gl_290].
Lemma n2wl290 : AsanStartupCertN2k.N2K.warm_pt n2gl_290 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_290_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_290 (fst n2xc_290_0) n2gl_290 (StartupHSMach.HSM.win (s_know n2fs_290) 0 16 (length (s_know n2fs_290))) (StartupHSMach.HSM.win (fst (fst n2sc_290)) 0 16 (length (s_know n2fs_290))).
Local Strategy expand [n2en_290_0].
Lemma n2we290_0 : StartupHSMach.HSM.warm_list n2en_290_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_290_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_290 (fst n2xc_290_0) n2gl_290 (StartupHSMach.HSM.win (s_know n2fs_290) 1 16 (length (s_know n2fs_290))) (StartupHSMach.HSM.win (fst (fst n2sc_290)) 1 16 (length (s_know n2fs_290))).
Local Strategy expand [n2en_290_1].
Lemma n2we290_1 : StartupHSMach.HSM.warm_list n2en_290_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_290_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_290 (fst n2xc_290_0) n2gl_290 (StartupHSMach.HSM.win (s_know n2fs_290) 2 16 (length (s_know n2fs_290))) (StartupHSMach.HSM.win (fst (fst n2sc_290)) 2 16 (length (s_know n2fs_290))).
Local Strategy expand [n2en_290_2].
Lemma n2we290_2 : StartupHSMach.HSM.warm_list n2en_290_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_290_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_290 (fst n2xc_290_0) n2gl_290 (StartupHSMach.HSM.win (s_know n2fs_290) 3 16 (length (s_know n2fs_290))) (StartupHSMach.HSM.win (fst (fst n2sc_290)) 3 16 (length (s_know n2fs_290))).
Local Strategy expand [n2en_290_3].
Lemma n2we290_3 : StartupHSMach.HSM.warm_list n2en_290_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_290_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_290 (fst n2xc_290_0) n2gl_290 (StartupHSMach.HSM.win (s_know n2fs_290) 4 16 (length (s_know n2fs_290))) (StartupHSMach.HSM.win (fst (fst n2sc_290)) 4 16 (length (s_know n2fs_290))).
Local Strategy expand [n2en_290_4].
Lemma n2we290_4 : StartupHSMach.HSM.warm_list n2en_290_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_290_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_290 (fst n2xc_290_0) n2gl_290 (StartupHSMach.HSM.win (s_know n2fs_290) 5 16 (length (s_know n2fs_290))) (StartupHSMach.HSM.win (fst (fst n2sc_290)) 5 16 (length (s_know n2fs_290))).
Local Strategy expand [n2en_290_5].
Lemma n2we290_5 : StartupHSMach.HSM.warm_list n2en_290_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_290_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_290 (fst n2xc_290_0) n2gl_290 (StartupHSMach.HSM.win (s_know n2fs_290) 6 16 (length (s_know n2fs_290))) (StartupHSMach.HSM.win (fst (fst n2sc_290)) 6 16 (length (s_know n2fs_290))).
Local Strategy expand [n2en_290_6].
Lemma n2we290_6 : StartupHSMach.HSM.warm_list n2en_290_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_290_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_290 (fst n2xc_290_0) n2gl_290 (StartupHSMach.HSM.win (s_know n2fs_290) 7 16 (length (s_know n2fs_290))) (StartupHSMach.HSM.win (fst (fst n2sc_290)) 7 16 (length (s_know n2fs_290))).
Local Strategy expand [n2en_290_7].
Lemma n2we290_7 : StartupHSMach.HSM.warm_list n2en_290_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_290_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_290 (fst n2xc_290_0) n2gl_290 (StartupHSMach.HSM.win (s_know n2fs_290) 8 16 (length (s_know n2fs_290))) (StartupHSMach.HSM.win (fst (fst n2sc_290)) 8 16 (length (s_know n2fs_290))).
Local Strategy expand [n2en_290_8].
Lemma n2we290_8 : StartupHSMach.HSM.warm_list n2en_290_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_290_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_290 (fst n2xc_290_0) n2gl_290 (StartupHSMach.HSM.win (s_know n2fs_290) 9 16 (length (s_know n2fs_290))) (StartupHSMach.HSM.win (fst (fst n2sc_290)) 9 16 (length (s_know n2fs_290))).
Local Strategy expand [n2en_290_9].
Lemma n2we290_9 : StartupHSMach.HSM.warm_list n2en_290_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_290_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_290 (fst n2xc_290_0) n2gl_290 (StartupHSMach.HSM.win (s_know n2fs_290) 10 16 (length (s_know n2fs_290))) (StartupHSMach.HSM.win (fst (fst n2sc_290)) 10 16 (length (s_know n2fs_290))).
Local Strategy expand [n2en_290_10].
Lemma n2we290_10 : StartupHSMach.HSM.warm_list n2en_290_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_290_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_290 (fst n2xc_290_0) n2gl_290 (StartupHSMach.HSM.win (s_know n2fs_290) 11 16 (length (s_know n2fs_290))) (StartupHSMach.HSM.win (fst (fst n2sc_290)) 11 16 (length (s_know n2fs_290))).
Local Strategy expand [n2en_290_11].
Lemma n2we290_11 : StartupHSMach.HSM.warm_list n2en_290_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_290_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_290 (fst n2xc_290_0) n2gl_290 (StartupHSMach.HSM.win (s_know n2fs_290) 12 16 (length (s_know n2fs_290))) (StartupHSMach.HSM.win (fst (fst n2sc_290)) 12 16 (length (s_know n2fs_290))).
Local Strategy expand [n2en_290_12].
Lemma n2we290_12 : StartupHSMach.HSM.warm_list n2en_290_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_290_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_290 (fst n2xc_290_0) n2gl_290 (StartupHSMach.HSM.win (s_know n2fs_290) 13 16 (length (s_know n2fs_290))) (StartupHSMach.HSM.win (fst (fst n2sc_290)) 13 16 (length (s_know n2fs_290))).
Local Strategy expand [n2en_290_13].
Lemma n2we290_13 : StartupHSMach.HSM.warm_list n2en_290_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_290_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_290 (fst n2xc_290_0) n2gl_290 (StartupHSMach.HSM.win (s_know n2fs_290) 14 16 (length (s_know n2fs_290))) (StartupHSMach.HSM.win (fst (fst n2sc_290)) 14 16 (length (s_know n2fs_290))).
Local Strategy expand [n2en_290_14].
Lemma n2we290_14 : StartupHSMach.HSM.warm_list n2en_290_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_290_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_290 (fst n2xc_290_0) n2gl_290 (StartupHSMach.HSM.win (s_know n2fs_290) 15 16 (length (s_know n2fs_290))) (StartupHSMach.HSM.win (fst (fst n2sc_290)) 15 16 (length (s_know n2fs_290))).
Local Strategy expand [n2en_290_15].
Lemma n2we290_15 : StartupHSMach.HSM.warm_list n2en_290_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_290 : list kentry := concat [n2en_290_0; n2en_290_1; n2en_290_2; n2en_290_3; n2en_290_4; n2en_290_5; n2en_290_6; n2en_290_7; n2en_290_8; n2en_290_9; n2en_290_10; n2en_290_11; n2en_290_12; n2en_290_13; n2en_290_14; n2en_290_15].
Local Strategy expand [n2en_290].
Lemma n2eE290 : AxSymExec3B.AX2B.entriesG n2bc_290 (fst n2xc_290_0) n2gl_290 (s_know n2fs_290) (fst (fst n2sc_290)) = n2en_290.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_290 (fst n2xc_290_0) n2gl_290 (s_know n2fs_290) (fst (fst n2sc_290)) 16 eq_refl). reflexivity. Qed.
Definition n2st_290 : acs := StartupHSMach.HSM.cl_mk 453 n2st_289 n2fs_290 (StartupHSMach.HSM.cl_kn n2fs_290 n2lg_290 (StartupHSMach.HSM.cl_sp n2bc_290 n2xc_290_0) n2en_290).
Local Strategy expand [n2st_290].
Lemma n2wt290 : StartupHSMach.HSM.warm_acs n2st_290 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_290 : plan := StartupHSMach.HSM.rest 1 n2q_289.
Local Strategy expand [n2q_290].
Lemma n2gE290 : StartupHSMach.HSM.cl_log n2fs_290 = n2lg_290.
Proof. exact eq_refl. Qed.
Lemma n2xF290 : StartupHSMach.HSM.cl_stx n2bc_290 n2lg_290 = n2xc_290_0.
Proof. exact n2xE290. Qed.
Lemma n2sE290 : StartupHSMach.HSM.cl_scan n2bc_290 n2fs_290 n2xc_290_0 = n2sc_290.
Proof. exact eq_refl. Qed.
Lemma n2lE290 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_290)) (fst n2xc_290_0) = n2gl_290.
Proof. exact eq_refl. Qed.
Lemma n2eF290 : StartupHSMach.HSM.cl_en n2bc_290 n2fs_290 n2xc_290_0 (StartupHSMach.HSM.cl_scan n2bc_290 n2fs_290 n2xc_290_0) = n2en_290.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE290. rewrite n2lE290. exact n2eE290. Qed.
Lemma n2cc290 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_290 n2st_289 n2fs_290 = Some n2st_290.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_290 n2st_289 n2fs_290). rewrite n2gE290. rewrite n2xF290. rewrite n2eF290. exact eq_refl. Qed.
Lemma n2ra290 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_290 n2kx_290 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_289 ++ STOPS BOTH) (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_289) = n2l_290_20.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_290_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_290_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_290_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_290_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_290_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_290_6; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_290_7; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_290_8; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_290_9; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_290_10; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_290_11; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_290_12; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_290_13; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_290_14; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_290_15; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_290_16; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_290_17; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_290_18; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_290_19; reflexivity|]. unfold n2l_290_20; reflexivity. Qed.
Lemma n2bk290 : StartupHSRunCut.RCUT.rcut_bc n2st_289 = n2bc_290.
Proof. unfold n2bc_290. reflexivity. Qed.
Lemma n2kk290 : StartupHSRunCut.RCUT.rcut_kx n2st_289 = n2kx_290.
Proof. unfold n2kx_290. reflexivity. Qed.
Lemma n2qr290 : n2q_289 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_289) (AsanStartupCertNCm.NCM.pr_k n2q_289).
Proof. vm_cast_no_check (@eq_refl plan n2q_289). Qed.
Lemma n2fk290 : fresh_ok 453 n2st_289 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq290 : Nat.leb (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e290 : CK 2710 n2st_289 n2q_289 = CK 2709 n2st_290 n2q_290.
Proof. pose proof n2cc290 as H0. unfold n2fs_290 in H0. refine (eq_trans (f_equal (fun p => CK 2710 n2st_289 p) n2qr290) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF 2709 n2st_289 (AsanStartupCertNCm.NCM.pr_stops n2q_289) (AsanStartupCertNCm.NCM.pr_k n2q_289) (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat n2bc_290 n2kx_290 n2l_290_20 n2st_290 n2bk290 n2kk290 n2fk290 n2lq290 n2ra290 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_289) with n2q_290 in H. exact H. Qed.
Definition n2r_291 : cres := CK 2709 n2st_290 (StartupHSMach.HSM.cutl HZ 1 n2q_290).
Local Strategy expand [n2r_291].
Definition n2st_291 : acs := StartupHSMach.HSM.hole_st n2r_291 n2st_290.
Local Strategy expand [n2st_291].
Definition n2q_291 : plan := StartupHSMach.HSM.rest 1 n2q_290.
Local Strategy expand [n2q_291].
Lemma n2pc291 : n2r_291 = CErr 4 (PHandoff HZ) n2st_291.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_291)). Qed.
Lemma n2ln291 : StartupHSMach.HSM.lin 1 n2q_290 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e291 : CK 2709 n2st_290 n2q_290 = CK 2708 n2st_291 n2q_291.
Proof. pose proof n2pc291 as H0. unfold n2r_291 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2708 2709 None n2st_290 n2q_290 n2st_291 hz2 n2ln291 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_290) with n2q_291 in H. exact H. Qed.
Definition n2bc_292 := StartupHSRunCut.RCUT.rcut_bc n2st_291.
Local Strategy expand [n2bc_292].
Definition n2kx_292 := StartupHSRunCut.RCUT.rcut_kx n2st_291.
Local Strategy expand [n2kx_292].
Definition n2l_292_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_292 n2kx_292 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_291 ++ STOPS BOTH) 120 (StartupHSRunCut.RCUT.rcut_start n2st_291).
Local Strategy expand [n2l_292_1].
Lemma n2w292_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_292_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_292_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_292 n2kx_292 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_291 ++ STOPS BOTH) 120 n2l_292_1.
Local Strategy expand [n2l_292_2].
Lemma n2w292_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_292_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_292_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_292 n2kx_292 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_291 ++ STOPS BOTH) 120 n2l_292_2.
Local Strategy expand [n2l_292_3].
Lemma n2w292_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_292_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_292 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_292 n2kx_292 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_291 ++ STOPS BOTH) (BF - (120 + (120 + (120)))%nat) n2l_292_3.
Local Strategy expand [n2fs_292].
Lemma n2wf292 : StartupHSMach.HSM.warm_ss n2fs_292 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_292 : list sentry := StartupHSMach.HSM.cl_log n2fs_292.
Local Strategy expand [n2lg_292].
Lemma n2wg292 : StartupHSMach.HSM.warm_list n2lg_292 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_292_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_292_8].
Definition n2xc_292_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_292 (StartupHSMach.HSM.win n2lg_292 7 8 (length n2lg_292)) n2xc_292_8.
Local Strategy expand [n2xc_292_7].
Lemma n2wx292_7 : StartupHSMach.HSM.warm_pair n2xc_292_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_292_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_292 (StartupHSMach.HSM.win n2lg_292 6 8 (length n2lg_292)) n2xc_292_7.
Local Strategy expand [n2xc_292_6].
Lemma n2wx292_6 : StartupHSMach.HSM.warm_pair n2xc_292_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_292_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_292 (StartupHSMach.HSM.win n2lg_292 5 8 (length n2lg_292)) n2xc_292_6.
Local Strategy expand [n2xc_292_5].
Lemma n2wx292_5 : StartupHSMach.HSM.warm_pair n2xc_292_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_292_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_292 (StartupHSMach.HSM.win n2lg_292 4 8 (length n2lg_292)) n2xc_292_5.
Local Strategy expand [n2xc_292_4].
Lemma n2wx292_4 : StartupHSMach.HSM.warm_pair n2xc_292_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_292_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_292 (StartupHSMach.HSM.win n2lg_292 3 8 (length n2lg_292)) n2xc_292_4.
Local Strategy expand [n2xc_292_3].
Lemma n2wx292_3 : StartupHSMach.HSM.warm_pair n2xc_292_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_292_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_292 (StartupHSMach.HSM.win n2lg_292 2 8 (length n2lg_292)) n2xc_292_3.
Local Strategy expand [n2xc_292_2].
Lemma n2wx292_2 : StartupHSMach.HSM.warm_pair n2xc_292_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_292_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_292 (StartupHSMach.HSM.win n2lg_292 1 8 (length n2lg_292)) n2xc_292_2.
Local Strategy expand [n2xc_292_1].
Lemma n2wx292_1 : StartupHSMach.HSM.warm_pair n2xc_292_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_292_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_292 (StartupHSMach.HSM.win n2lg_292 0 8 (length n2lg_292)) n2xc_292_1.
Local Strategy expand [n2xc_292_0].
Lemma n2wx292_0 : StartupHSMach.HSM.warm_pair n2xc_292_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE292 : AxSymExec3B.AX2B.mk_stxs n2bc_292 n2lg_292 AxSymExec3B.AX2B.nt_empty = n2xc_292_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_292 n2lg_292 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_292 := StartupHSMach.HSM.cl_scan n2bc_292 n2fs_292 n2xc_292_0.
Local Strategy expand [n2sc_292].
Lemma n2ws292 : StartupHSMach.HSM.warm_pair n2sc_292 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_292 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_292)) (fst n2xc_292_0).
Local Strategy expand [n2gl_292].
Lemma n2wl292 : AsanStartupCertN2k.N2K.warm_pt n2gl_292 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_292_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_292 (fst n2xc_292_0) n2gl_292 (StartupHSMach.HSM.win (s_know n2fs_292) 0 16 (length (s_know n2fs_292))) (StartupHSMach.HSM.win (fst (fst n2sc_292)) 0 16 (length (s_know n2fs_292))).
Local Strategy expand [n2en_292_0].
Lemma n2we292_0 : StartupHSMach.HSM.warm_list n2en_292_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_292_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_292 (fst n2xc_292_0) n2gl_292 (StartupHSMach.HSM.win (s_know n2fs_292) 1 16 (length (s_know n2fs_292))) (StartupHSMach.HSM.win (fst (fst n2sc_292)) 1 16 (length (s_know n2fs_292))).
Local Strategy expand [n2en_292_1].
Lemma n2we292_1 : StartupHSMach.HSM.warm_list n2en_292_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_292_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_292 (fst n2xc_292_0) n2gl_292 (StartupHSMach.HSM.win (s_know n2fs_292) 2 16 (length (s_know n2fs_292))) (StartupHSMach.HSM.win (fst (fst n2sc_292)) 2 16 (length (s_know n2fs_292))).
Local Strategy expand [n2en_292_2].
Lemma n2we292_2 : StartupHSMach.HSM.warm_list n2en_292_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_292_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_292 (fst n2xc_292_0) n2gl_292 (StartupHSMach.HSM.win (s_know n2fs_292) 3 16 (length (s_know n2fs_292))) (StartupHSMach.HSM.win (fst (fst n2sc_292)) 3 16 (length (s_know n2fs_292))).
Local Strategy expand [n2en_292_3].
Lemma n2we292_3 : StartupHSMach.HSM.warm_list n2en_292_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_292_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_292 (fst n2xc_292_0) n2gl_292 (StartupHSMach.HSM.win (s_know n2fs_292) 4 16 (length (s_know n2fs_292))) (StartupHSMach.HSM.win (fst (fst n2sc_292)) 4 16 (length (s_know n2fs_292))).
Local Strategy expand [n2en_292_4].
Lemma n2we292_4 : StartupHSMach.HSM.warm_list n2en_292_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_292_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_292 (fst n2xc_292_0) n2gl_292 (StartupHSMach.HSM.win (s_know n2fs_292) 5 16 (length (s_know n2fs_292))) (StartupHSMach.HSM.win (fst (fst n2sc_292)) 5 16 (length (s_know n2fs_292))).
Local Strategy expand [n2en_292_5].
Lemma n2we292_5 : StartupHSMach.HSM.warm_list n2en_292_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_292_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_292 (fst n2xc_292_0) n2gl_292 (StartupHSMach.HSM.win (s_know n2fs_292) 6 16 (length (s_know n2fs_292))) (StartupHSMach.HSM.win (fst (fst n2sc_292)) 6 16 (length (s_know n2fs_292))).
Local Strategy expand [n2en_292_6].
Lemma n2we292_6 : StartupHSMach.HSM.warm_list n2en_292_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_292_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_292 (fst n2xc_292_0) n2gl_292 (StartupHSMach.HSM.win (s_know n2fs_292) 7 16 (length (s_know n2fs_292))) (StartupHSMach.HSM.win (fst (fst n2sc_292)) 7 16 (length (s_know n2fs_292))).
Local Strategy expand [n2en_292_7].
Lemma n2we292_7 : StartupHSMach.HSM.warm_list n2en_292_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_292_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_292 (fst n2xc_292_0) n2gl_292 (StartupHSMach.HSM.win (s_know n2fs_292) 8 16 (length (s_know n2fs_292))) (StartupHSMach.HSM.win (fst (fst n2sc_292)) 8 16 (length (s_know n2fs_292))).
Local Strategy expand [n2en_292_8].
Lemma n2we292_8 : StartupHSMach.HSM.warm_list n2en_292_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_292_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_292 (fst n2xc_292_0) n2gl_292 (StartupHSMach.HSM.win (s_know n2fs_292) 9 16 (length (s_know n2fs_292))) (StartupHSMach.HSM.win (fst (fst n2sc_292)) 9 16 (length (s_know n2fs_292))).
Local Strategy expand [n2en_292_9].
Lemma n2we292_9 : StartupHSMach.HSM.warm_list n2en_292_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_292_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_292 (fst n2xc_292_0) n2gl_292 (StartupHSMach.HSM.win (s_know n2fs_292) 10 16 (length (s_know n2fs_292))) (StartupHSMach.HSM.win (fst (fst n2sc_292)) 10 16 (length (s_know n2fs_292))).
Local Strategy expand [n2en_292_10].
Lemma n2we292_10 : StartupHSMach.HSM.warm_list n2en_292_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_292_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_292 (fst n2xc_292_0) n2gl_292 (StartupHSMach.HSM.win (s_know n2fs_292) 11 16 (length (s_know n2fs_292))) (StartupHSMach.HSM.win (fst (fst n2sc_292)) 11 16 (length (s_know n2fs_292))).
Local Strategy expand [n2en_292_11].
Lemma n2we292_11 : StartupHSMach.HSM.warm_list n2en_292_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_292_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_292 (fst n2xc_292_0) n2gl_292 (StartupHSMach.HSM.win (s_know n2fs_292) 12 16 (length (s_know n2fs_292))) (StartupHSMach.HSM.win (fst (fst n2sc_292)) 12 16 (length (s_know n2fs_292))).
Local Strategy expand [n2en_292_12].
Lemma n2we292_12 : StartupHSMach.HSM.warm_list n2en_292_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_292_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_292 (fst n2xc_292_0) n2gl_292 (StartupHSMach.HSM.win (s_know n2fs_292) 13 16 (length (s_know n2fs_292))) (StartupHSMach.HSM.win (fst (fst n2sc_292)) 13 16 (length (s_know n2fs_292))).
Local Strategy expand [n2en_292_13].
Lemma n2we292_13 : StartupHSMach.HSM.warm_list n2en_292_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_292_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_292 (fst n2xc_292_0) n2gl_292 (StartupHSMach.HSM.win (s_know n2fs_292) 14 16 (length (s_know n2fs_292))) (StartupHSMach.HSM.win (fst (fst n2sc_292)) 14 16 (length (s_know n2fs_292))).
Local Strategy expand [n2en_292_14].
Lemma n2we292_14 : StartupHSMach.HSM.warm_list n2en_292_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_292_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_292 (fst n2xc_292_0) n2gl_292 (StartupHSMach.HSM.win (s_know n2fs_292) 15 16 (length (s_know n2fs_292))) (StartupHSMach.HSM.win (fst (fst n2sc_292)) 15 16 (length (s_know n2fs_292))).
Local Strategy expand [n2en_292_15].
Lemma n2we292_15 : StartupHSMach.HSM.warm_list n2en_292_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_292 : list kentry := concat [n2en_292_0; n2en_292_1; n2en_292_2; n2en_292_3; n2en_292_4; n2en_292_5; n2en_292_6; n2en_292_7; n2en_292_8; n2en_292_9; n2en_292_10; n2en_292_11; n2en_292_12; n2en_292_13; n2en_292_14; n2en_292_15].
Local Strategy expand [n2en_292].
Lemma n2eE292 : AxSymExec3B.AX2B.entriesG n2bc_292 (fst n2xc_292_0) n2gl_292 (s_know n2fs_292) (fst (fst n2sc_292)) = n2en_292.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_292 (fst n2xc_292_0) n2gl_292 (s_know n2fs_292) (fst (fst n2sc_292)) 16 eq_refl). reflexivity. Qed.
Definition n2st_292 : acs := StartupHSMach.HSM.cl_mk 453 n2st_291 n2fs_292 (StartupHSMach.HSM.cl_kn n2fs_292 n2lg_292 (StartupHSMach.HSM.cl_sp n2bc_292 n2xc_292_0) n2en_292).
Local Strategy expand [n2st_292].
Lemma n2wt292 : StartupHSMach.HSM.warm_acs n2st_292 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_292 : plan := StartupHSMach.HSM.rest 1 n2q_291.
Local Strategy expand [n2q_292].
Lemma n2gE292 : StartupHSMach.HSM.cl_log n2fs_292 = n2lg_292.
Proof. exact eq_refl. Qed.
Lemma n2xF292 : StartupHSMach.HSM.cl_stx n2bc_292 n2lg_292 = n2xc_292_0.
Proof. exact n2xE292. Qed.
Lemma n2sE292 : StartupHSMach.HSM.cl_scan n2bc_292 n2fs_292 n2xc_292_0 = n2sc_292.
Proof. exact eq_refl. Qed.
Lemma n2lE292 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_292)) (fst n2xc_292_0) = n2gl_292.
Proof. exact eq_refl. Qed.
Lemma n2eF292 : StartupHSMach.HSM.cl_en n2bc_292 n2fs_292 n2xc_292_0 (StartupHSMach.HSM.cl_scan n2bc_292 n2fs_292 n2xc_292_0) = n2en_292.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE292. rewrite n2lE292. exact n2eE292. Qed.
Lemma n2cc292 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_292 n2st_291 n2fs_292 = Some n2st_292.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_292 n2st_291 n2fs_292). rewrite n2gE292. rewrite n2xF292. rewrite n2eF292. exact eq_refl. Qed.
Lemma n2ra292 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_292 n2kx_292 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_291 ++ STOPS BOTH) (120 + (120 + (120)))%nat (StartupHSRunCut.RCUT.rcut_start n2st_291) = n2l_292_3.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_292_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_292_2; reflexivity|]. unfold n2l_292_3; reflexivity. Qed.
Lemma n2bk292 : StartupHSRunCut.RCUT.rcut_bc n2st_291 = n2bc_292.
Proof. unfold n2bc_292. reflexivity. Qed.
Lemma n2kk292 : StartupHSRunCut.RCUT.rcut_kx n2st_291 = n2kx_292.
Proof. unfold n2kx_292. reflexivity. Qed.
Lemma n2qr292 : n2q_291 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_291) (AsanStartupCertNCm.NCM.pr_k n2q_291).
Proof. vm_cast_no_check (@eq_refl plan n2q_291). Qed.
Lemma n2fk292 : fresh_ok 453 n2st_291 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq292 : Nat.leb (120 + (120 + (120)))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e292 : CK 2708 n2st_291 n2q_291 = CK 2707 n2st_292 n2q_292.
Proof. pose proof n2cc292 as H0. unfold n2fs_292 in H0. refine (eq_trans (f_equal (fun p => CK 2708 n2st_291 p) n2qr292) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF 2707 n2st_291 (AsanStartupCertNCm.NCM.pr_stops n2q_291) (AsanStartupCertNCm.NCM.pr_k n2q_291) (120 + (120 + (120)))%nat n2bc_292 n2kx_292 n2l_292_3 n2st_292 n2bk292 n2kk292 n2fk292 n2lq292 n2ra292 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_291) with n2q_292 in H. exact H. Qed.
Definition n2r_293 : cres := CK 2707 n2st_292 (StartupHSMach.HSM.cutl HZ 1 n2q_292).
Local Strategy expand [n2r_293].
Definition n2st_293 : acs := StartupHSMach.HSM.hole_st n2r_293 n2st_292.
Local Strategy expand [n2st_293].
Definition n2q_293 : plan := StartupHSMach.HSM.rest 1 n2q_292.
Local Strategy expand [n2q_293].
Lemma n2pc293 : n2r_293 = CErr 4 (PHandoff HZ) n2st_293.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_293)). Qed.
Lemma n2ln293 : StartupHSMach.HSM.lin 1 n2q_292 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e293 : CK 2707 n2st_292 n2q_292 = CK 2706 n2st_293 n2q_293.
Proof. pose proof n2pc293 as H0. unfold n2r_293 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2706 2707 None n2st_292 n2q_292 n2st_293 hz2 n2ln293 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_292) with n2q_293 in H. exact H. Qed.
Definition n2r_294 : cres := CK 2706 n2st_293 (StartupHSMach.HSM.cutl HZ 1 n2q_293).
Local Strategy expand [n2r_294].
Definition n2st_294 : acs := StartupHSMach.HSM.hole_st n2r_294 n2st_293.
Local Strategy expand [n2st_294].
Definition n2q_294 : plan := StartupHSMach.HSM.rest 1 n2q_293.
Local Strategy expand [n2q_294].
Lemma n2pc294 : n2r_294 = CErr 4 (PHandoff HZ) n2st_294.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_294)). Qed.
Lemma n2ln294 : StartupHSMach.HSM.lin 1 n2q_293 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e294 : CK 2706 n2st_293 n2q_293 = CK 2705 n2st_294 n2q_294.
Proof. pose proof n2pc294 as H0. unfold n2r_294 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2705 2706 None n2st_293 n2q_293 n2st_294 hz2 n2ln294 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_293) with n2q_294 in H. exact H. Qed.
Definition n2r_295 : cres := CK 2705 n2st_294 (StartupHSMach.HSM.cutl HZ 1 n2q_294).
Local Strategy expand [n2r_295].
Definition n2st_295 : acs := StartupHSMach.HSM.hole_st n2r_295 n2st_294.
Local Strategy expand [n2st_295].
Definition n2q_295 : plan := StartupHSMach.HSM.rest 1 n2q_294.
Local Strategy expand [n2q_295].
Lemma n2pc295 : n2r_295 = CErr 4 (PHandoff HZ) n2st_295.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_295)). Qed.
Lemma n2ln295 : StartupHSMach.HSM.lin 1 n2q_294 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e295 : CK 2705 n2st_294 n2q_294 = CK 2704 n2st_295 n2q_295.
Proof. pose proof n2pc295 as H0. unfold n2r_295 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2704 2705 None n2st_294 n2q_294 n2st_295 hz2 n2ln295 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_294) with n2q_295 in H. exact H. Qed.
Definition n2r_296 : cres := CK 2704 n2st_295 (StartupHSMach.HSM.cutl HZ 1 n2q_295).
Local Strategy expand [n2r_296].
Definition n2st_296 : acs := StartupHSMach.HSM.hole_st n2r_296 n2st_295.
Local Strategy expand [n2st_296].
Definition n2q_296 : plan := StartupHSMach.HSM.rest 1 n2q_295.
Local Strategy expand [n2q_296].
Lemma n2pc296 : n2r_296 = CErr 4 (PHandoff HZ) n2st_296.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_296)). Qed.
Lemma n2ln296 : StartupHSMach.HSM.lin 1 n2q_295 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e296 : CK 2704 n2st_295 n2q_295 = CK 2703 n2st_296 n2q_296.
Proof. pose proof n2pc296 as H0. unfold n2r_296 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2703 2704 None n2st_295 n2q_295 n2st_296 hz2 n2ln296 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_295) with n2q_296 in H. exact H. Qed.
Definition n2r_297 : cres := CK 2703 n2st_296 (StartupHSMach.HSM.cutl HZ 1 n2q_296).
Local Strategy expand [n2r_297].
Definition n2st_297 : acs := StartupHSMach.HSM.hole_st n2r_297 n2st_296.
Local Strategy expand [n2st_297].
Definition n2q_297 : plan := StartupHSMach.HSM.rest 1 n2q_296.
Local Strategy expand [n2q_297].
Lemma n2pc297 : n2r_297 = CErr 4 (PHandoff HZ) n2st_297.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_297)). Qed.
Lemma n2ln297 : StartupHSMach.HSM.lin 1 n2q_296 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e297 : CK 2703 n2st_296 n2q_296 = CK 2702 n2st_297 n2q_297.
Proof. pose proof n2pc297 as H0. unfold n2r_297 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2702 2703 None n2st_296 n2q_296 n2st_297 hz2 n2ln297 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_296) with n2q_297 in H. exact H. Qed.
Definition n2r_298 : cres := CK 2702 n2st_297 (StartupHSMach.HSM.cutl HZ 1 n2q_297).
Local Strategy expand [n2r_298].
Definition n2st_298 : acs := StartupHSMach.HSM.hole_st n2r_298 n2st_297.
Local Strategy expand [n2st_298].
Definition n2q_298 : plan := StartupHSMach.HSM.rest 1 n2q_297.
Local Strategy expand [n2q_298].
Lemma n2pc298 : n2r_298 = CErr 4 (PHandoff HZ) n2st_298.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_298)). Qed.
Lemma n2ln298 : StartupHSMach.HSM.lin 1 n2q_297 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e298 : CK 2702 n2st_297 n2q_297 = CK 2701 n2st_298 n2q_298.
Proof. pose proof n2pc298 as H0. unfold n2r_298 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2701 2702 None n2st_297 n2q_297 n2st_298 hz2 n2ln298 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_297) with n2q_298 in H. exact H. Qed.
Definition n2r_299 : cres := CK 2701 n2st_298 (StartupHSMach.HSM.cutl HZ 1 n2q_298).
Local Strategy expand [n2r_299].
Definition n2st_299 : acs := StartupHSMach.HSM.hole_st n2r_299 n2st_298.
Local Strategy expand [n2st_299].
Definition n2q_299 : plan := StartupHSMach.HSM.rest 1 n2q_298.
Local Strategy expand [n2q_299].
Lemma n2pc299 : n2r_299 = CErr 4 (PHandoff HZ) n2st_299.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_299)). Qed.
Lemma n2ln299 : StartupHSMach.HSM.lin 1 n2q_298 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e299 : CK 2701 n2st_298 n2q_298 = CK 2700 n2st_299 n2q_299.
Proof. pose proof n2pc299 as H0. unfold n2r_299 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2700 2701 None n2st_298 n2q_298 n2st_299 hz2 n2ln299 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_298) with n2q_299 in H. exact H. Qed.
Definition n2r_300 : cres := CK 2700 n2st_299 (StartupHSMach.HSM.cutl HZ 1 n2q_299).
Local Strategy expand [n2r_300].
Definition n2st_300 : acs := StartupHSMach.HSM.hole_st n2r_300 n2st_299.
Local Strategy expand [n2st_300].
Definition n2q_300 : plan := StartupHSMach.HSM.rest 1 n2q_299.
Local Strategy expand [n2q_300].
Lemma n2pc300 : n2r_300 = CErr 4 (PHandoff HZ) n2st_300.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_300)). Qed.
Lemma n2ln300 : StartupHSMach.HSM.lin 1 n2q_299 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e300 : CK 2700 n2st_299 n2q_299 = CK 2699 n2st_300 n2q_300.
Proof. pose proof n2pc300 as H0. unfold n2r_300 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2699 2700 None n2st_299 n2q_299 n2st_300 hz2 n2ln300 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_299) with n2q_300 in H. exact H. Qed.
Definition n2r_301 : cres := CK 2699 n2st_300 (StartupHSMach.HSM.cutl HZ 1 n2q_300).
Local Strategy expand [n2r_301].
Definition n2st_301 : acs := StartupHSMach.HSM.hole_st n2r_301 n2st_300.
Local Strategy expand [n2st_301].
Definition n2q_301 : plan := StartupHSMach.HSM.rest 1 n2q_300.
Local Strategy expand [n2q_301].
Lemma n2pc301 : n2r_301 = CErr 4 (PHandoff HZ) n2st_301.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_301)). Qed.
Lemma n2ln301 : StartupHSMach.HSM.lin 1 n2q_300 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e301 : CK 2699 n2st_300 n2q_300 = CK 2698 n2st_301 n2q_301.
Proof. pose proof n2pc301 as H0. unfold n2r_301 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2698 2699 None n2st_300 n2q_300 n2st_301 hz2 n2ln301 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_300) with n2q_301 in H. exact H. Qed.
Definition n2r_302 : cres := CK 2698 n2st_301 (StartupHSMach.HSM.cutl HZ 1 n2q_301).
Local Strategy expand [n2r_302].
Definition n2st_302 : acs := StartupHSMach.HSM.hole_st n2r_302 n2st_301.
Local Strategy expand [n2st_302].
Definition n2q_302 : plan := StartupHSMach.HSM.rest 1 n2q_301.
Local Strategy expand [n2q_302].
Lemma n2pc302 : n2r_302 = CErr 4 (PHandoff HZ) n2st_302.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_302)). Qed.
Lemma n2ln302 : StartupHSMach.HSM.lin 1 n2q_301 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e302 : CK 2698 n2st_301 n2q_301 = CK 2697 n2st_302 n2q_302.
Proof. pose proof n2pc302 as H0. unfold n2r_302 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2697 2698 None n2st_301 n2q_301 n2st_302 hz2 n2ln302 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_301) with n2q_302 in H. exact H. Qed.
Definition n2r_303 : cres := CK 2697 n2st_302 (StartupHSMach.HSM.cutl HZ 1 n2q_302).
Local Strategy expand [n2r_303].
Definition n2st_303 : acs := StartupHSMach.HSM.hole_st n2r_303 n2st_302.
Local Strategy expand [n2st_303].
Definition n2q_303 : plan := StartupHSMach.HSM.rest 1 n2q_302.
Local Strategy expand [n2q_303].
Lemma n2pc303 : n2r_303 = CErr 4 (PHandoff HZ) n2st_303.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_303)). Qed.
Lemma n2ln303 : StartupHSMach.HSM.lin 1 n2q_302 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e303 : CK 2697 n2st_302 n2q_302 = CK 2696 n2st_303 n2q_303.
Proof. pose proof n2pc303 as H0. unfold n2r_303 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2696 2697 None n2st_302 n2q_302 n2st_303 hz2 n2ln303 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_302) with n2q_303 in H. exact H. Qed.
Definition n2r_304 : cres := CK 2696 n2st_303 (StartupHSMach.HSM.cutl HZ 1 n2q_303).
Local Strategy expand [n2r_304].
Definition n2st_304 : acs := StartupHSMach.HSM.hole_st n2r_304 n2st_303.
Local Strategy expand [n2st_304].
Definition n2q_304 : plan := StartupHSMach.HSM.rest 1 n2q_303.
Local Strategy expand [n2q_304].
Lemma n2pc304 : n2r_304 = CErr 4 (PHandoff HZ) n2st_304.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_304)). Qed.
Lemma n2ln304 : StartupHSMach.HSM.lin 1 n2q_303 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e304 : CK 2696 n2st_303 n2q_303 = CK 2695 n2st_304 n2q_304.
Proof. pose proof n2pc304 as H0. unfold n2r_304 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2695 2696 None n2st_303 n2q_303 n2st_304 hz2 n2ln304 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_303) with n2q_304 in H. exact H. Qed.
Definition n2r_305 : cres := CK 2695 n2st_304 (StartupHSMach.HSM.cutl HZ 1 n2q_304).
Local Strategy expand [n2r_305].
Definition n2st_305 : acs := StartupHSMach.HSM.hole_st n2r_305 n2st_304.
Local Strategy expand [n2st_305].
Definition n2q_305 : plan := StartupHSMach.HSM.rest 1 n2q_304.
Local Strategy expand [n2q_305].
Lemma n2pc305 : n2r_305 = CErr 4 (PHandoff HZ) n2st_305.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_305)). Qed.
Lemma n2ln305 : StartupHSMach.HSM.lin 1 n2q_304 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e305 : CK 2695 n2st_304 n2q_304 = CK 2694 n2st_305 n2q_305.
Proof. pose proof n2pc305 as H0. unfold n2r_305 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2694 2695 None n2st_304 n2q_304 n2st_305 hz2 n2ln305 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_304) with n2q_305 in H. exact H. Qed.
Definition n2r_306 : cres := CK 2694 n2st_305 (StartupHSMach.HSM.cutl HZ 1 n2q_305).
Local Strategy expand [n2r_306].
Definition n2st_306 : acs := StartupHSMach.HSM.hole_st n2r_306 n2st_305.
Local Strategy expand [n2st_306].
Definition n2q_306 : plan := StartupHSMach.HSM.rest 1 n2q_305.
Local Strategy expand [n2q_306].
Lemma n2pc306 : n2r_306 = CErr 4 (PHandoff HZ) n2st_306.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_306)). Qed.
Lemma n2ln306 : StartupHSMach.HSM.lin 1 n2q_305 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e306 : CK 2694 n2st_305 n2q_305 = CK 2693 n2st_306 n2q_306.
Proof. pose proof n2pc306 as H0. unfold n2r_306 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2693 2694 None n2st_305 n2q_305 n2st_306 hz2 n2ln306 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_305) with n2q_306 in H. exact H. Qed.
Definition n2r_307 : cres := CK 2693 n2st_306 (StartupHSMach.HSM.cutl HZ 1 n2q_306).
Local Strategy expand [n2r_307].
Definition n2st_307 : acs := StartupHSMach.HSM.hole_st n2r_307 n2st_306.
Local Strategy expand [n2st_307].
Definition n2q_307 : plan := StartupHSMach.HSM.rest 1 n2q_306.
Local Strategy expand [n2q_307].
Lemma n2pc307 : n2r_307 = CErr 4 (PHandoff HZ) n2st_307.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_307)). Qed.
Lemma n2ln307 : StartupHSMach.HSM.lin 1 n2q_306 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e307 : CK 2693 n2st_306 n2q_306 = CK 2692 n2st_307 n2q_307.
Proof. pose proof n2pc307 as H0. unfold n2r_307 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2692 2693 None n2st_306 n2q_306 n2st_307 hz2 n2ln307 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_306) with n2q_307 in H. exact H. Qed.
Definition n2r_308 : cres := CK 2692 n2st_307 (StartupHSMach.HSM.cutl HZ 1 n2q_307).
Local Strategy expand [n2r_308].
Definition n2st_308 : acs := StartupHSMach.HSM.hole_st n2r_308 n2st_307.
Local Strategy expand [n2st_308].
Definition n2q_308 : plan := StartupHSMach.HSM.rest 1 n2q_307.
Local Strategy expand [n2q_308].
Lemma n2pc308 : n2r_308 = CErr 4 (PHandoff HZ) n2st_308.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_308)). Qed.
Lemma n2ln308 : StartupHSMach.HSM.lin 1 n2q_307 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e308 : CK 2692 n2st_307 n2q_307 = CK 2691 n2st_308 n2q_308.
Proof. pose proof n2pc308 as H0. unfold n2r_308 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2691 2692 None n2st_307 n2q_307 n2st_308 hz2 n2ln308 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_307) with n2q_308 in H. exact H. Qed.
Definition n2r_309 : cres := CK 2691 n2st_308 (StartupHSMach.HSM.cutl HZ 1 n2q_308).
Local Strategy expand [n2r_309].
Definition n2st_309 : acs := StartupHSMach.HSM.hole_st n2r_309 n2st_308.
Local Strategy expand [n2st_309].
Definition n2q_309 : plan := StartupHSMach.HSM.rest 1 n2q_308.
Local Strategy expand [n2q_309].
Lemma n2pc309 : n2r_309 = CErr 4 (PHandoff HZ) n2st_309.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_309)). Qed.
Lemma n2ln309 : StartupHSMach.HSM.lin 1 n2q_308 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e309 : CK 2691 n2st_308 n2q_308 = CK 2690 n2st_309 n2q_309.
Proof. pose proof n2pc309 as H0. unfold n2r_309 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2690 2691 None n2st_308 n2q_308 n2st_309 hz2 n2ln309 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_308) with n2q_309 in H. exact H. Qed.
Definition n2r_310 : cres := CK 2690 n2st_309 (StartupHSMach.HSM.cutl HZ 1 n2q_309).
Local Strategy expand [n2r_310].
Definition n2st_310 : acs := StartupHSMach.HSM.hole_st n2r_310 n2st_309.
Local Strategy expand [n2st_310].
Definition n2q_310 : plan := StartupHSMach.HSM.rest 1 n2q_309.
Local Strategy expand [n2q_310].
Lemma n2pc310 : n2r_310 = CErr 4 (PHandoff HZ) n2st_310.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_310)). Qed.
Lemma n2ln310 : StartupHSMach.HSM.lin 1 n2q_309 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e310 : CK 2690 n2st_309 n2q_309 = CK 2689 n2st_310 n2q_310.
Proof. pose proof n2pc310 as H0. unfold n2r_310 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2689 2690 None n2st_309 n2q_309 n2st_310 hz2 n2ln310 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_309) with n2q_310 in H. exact H. Qed.
Definition n2r_311 : cres := CK 2689 n2st_310 (StartupHSMach.HSM.cutl HZ 1 n2q_310).
Local Strategy expand [n2r_311].
Definition n2st_311 : acs := StartupHSMach.HSM.hole_st n2r_311 n2st_310.
Local Strategy expand [n2st_311].
Definition n2q_311 : plan := StartupHSMach.HSM.rest 1 n2q_310.
Local Strategy expand [n2q_311].
Lemma n2pc311 : n2r_311 = CErr 4 (PHandoff HZ) n2st_311.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_311)). Qed.
Lemma n2ln311 : StartupHSMach.HSM.lin 1 n2q_310 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e311 : CK 2689 n2st_310 n2q_310 = CK 2688 n2st_311 n2q_311.
Proof. pose proof n2pc311 as H0. unfold n2r_311 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2688 2689 None n2st_310 n2q_310 n2st_311 hz2 n2ln311 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_310) with n2q_311 in H. exact H. Qed.
Definition n2r_312 : cres := CK 2688 n2st_311 (StartupHSMach.HSM.cutl HZ 1 n2q_311).
Local Strategy expand [n2r_312].
Definition n2st_312 : acs := StartupHSMach.HSM.hole_st n2r_312 n2st_311.
Local Strategy expand [n2st_312].
Definition n2q_312 : plan := StartupHSMach.HSM.rest 1 n2q_311.
Local Strategy expand [n2q_312].
Lemma n2pc312 : n2r_312 = CErr 4 (PHandoff HZ) n2st_312.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_312)). Qed.
Lemma n2ln312 : StartupHSMach.HSM.lin 1 n2q_311 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e312 : CK 2688 n2st_311 n2q_311 = CK 2687 n2st_312 n2q_312.
Proof. pose proof n2pc312 as H0. unfold n2r_312 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2687 2688 None n2st_311 n2q_311 n2st_312 hz2 n2ln312 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_311) with n2q_312 in H. exact H. Qed.
Definition n2r_313 : cres := CK 2687 n2st_312 (StartupHSMach.HSM.cutl HZ 1 n2q_312).
Local Strategy expand [n2r_313].
Definition n2st_313 : acs := StartupHSMach.HSM.hole_st n2r_313 n2st_312.
Local Strategy expand [n2st_313].
Definition n2q_313 : plan := StartupHSMach.HSM.rest 1 n2q_312.
Local Strategy expand [n2q_313].
Lemma n2pc313 : n2r_313 = CErr 4 (PHandoff HZ) n2st_313.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_313)). Qed.
Lemma n2ln313 : StartupHSMach.HSM.lin 1 n2q_312 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e313 : CK 2687 n2st_312 n2q_312 = CK 2686 n2st_313 n2q_313.
Proof. pose proof n2pc313 as H0. unfold n2r_313 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2686 2687 None n2st_312 n2q_312 n2st_313 hz2 n2ln313 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_312) with n2q_313 in H. exact H. Qed.
Definition n2r_314 : cres := CK 2686 n2st_313 (StartupHSMach.HSM.cutl HZ 1 n2q_313).
Local Strategy expand [n2r_314].
Definition n2st_314 : acs := StartupHSMach.HSM.hole_st n2r_314 n2st_313.
Local Strategy expand [n2st_314].
Definition n2q_314 : plan := StartupHSMach.HSM.rest 1 n2q_313.
Local Strategy expand [n2q_314].
Lemma n2pc314 : n2r_314 = CErr 4 (PHandoff HZ) n2st_314.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_314)). Qed.
Lemma n2ln314 : StartupHSMach.HSM.lin 1 n2q_313 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e314 : CK 2686 n2st_313 n2q_313 = CK 2685 n2st_314 n2q_314.
Proof. pose proof n2pc314 as H0. unfold n2r_314 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2685 2686 None n2st_313 n2q_313 n2st_314 hz2 n2ln314 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_313) with n2q_314 in H. exact H. Qed.
Definition n2r_315 : cres := CK 2685 n2st_314 (StartupHSMach.HSM.cutl HZ 1 n2q_314).
Local Strategy expand [n2r_315].
Definition n2st_315 : acs := StartupHSMach.HSM.hole_st n2r_315 n2st_314.
Local Strategy expand [n2st_315].
Definition n2q_315 : plan := StartupHSMach.HSM.rest 1 n2q_314.
Local Strategy expand [n2q_315].
Lemma n2pc315 : n2r_315 = CErr 4 (PHandoff HZ) n2st_315.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_315)). Qed.
Lemma n2ln315 : StartupHSMach.HSM.lin 1 n2q_314 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e315 : CK 2685 n2st_314 n2q_314 = CK 2684 n2st_315 n2q_315.
Proof. pose proof n2pc315 as H0. unfold n2r_315 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2684 2685 None n2st_314 n2q_314 n2st_315 hz2 n2ln315 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_314) with n2q_315 in H. exact H. Qed.
Definition n2r_316 : cres := CK 2684 n2st_315 (StartupHSMach.HSM.cutl HZ 1 n2q_315).
Local Strategy expand [n2r_316].
Definition n2st_316 : acs := StartupHSMach.HSM.hole_st n2r_316 n2st_315.
Local Strategy expand [n2st_316].
Definition n2q_316 : plan := StartupHSMach.HSM.rest 1 n2q_315.
Local Strategy expand [n2q_316].
Lemma n2pc316 : n2r_316 = CErr 4 (PHandoff HZ) n2st_316.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_316)). Qed.
Lemma n2ln316 : StartupHSMach.HSM.lin 1 n2q_315 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e316 : CK 2684 n2st_315 n2q_315 = CK 2683 n2st_316 n2q_316.
Proof. pose proof n2pc316 as H0. unfold n2r_316 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2683 2684 None n2st_315 n2q_315 n2st_316 hz2 n2ln316 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_315) with n2q_316 in H. exact H. Qed.
Definition n2r_317 : cres := CK 2683 n2st_316 (StartupHSMach.HSM.cutl HZ 1 n2q_316).
Local Strategy expand [n2r_317].
Definition n2st_317 : acs := StartupHSMach.HSM.hole_st n2r_317 n2st_316.
Local Strategy expand [n2st_317].
Definition n2q_317 : plan := StartupHSMach.HSM.rest 1 n2q_316.
Local Strategy expand [n2q_317].
Lemma n2pc317 : n2r_317 = CErr 4 (PHandoff HZ) n2st_317.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_317)). Qed.
Lemma n2ln317 : StartupHSMach.HSM.lin 1 n2q_316 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e317 : CK 2683 n2st_316 n2q_316 = CK 2682 n2st_317 n2q_317.
Proof. pose proof n2pc317 as H0. unfold n2r_317 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2682 2683 None n2st_316 n2q_316 n2st_317 hz2 n2ln317 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_316) with n2q_317 in H. exact H. Qed.
Definition n2r_318 : cres := CK 2682 n2st_317 (StartupHSMach.HSM.cutl HZ 1 n2q_317).
Local Strategy expand [n2r_318].
Definition n2st_318 : acs := StartupHSMach.HSM.hole_st n2r_318 n2st_317.
Local Strategy expand [n2st_318].
Definition n2q_318 : plan := StartupHSMach.HSM.rest 1 n2q_317.
Local Strategy expand [n2q_318].
Lemma n2pc318 : n2r_318 = CErr 4 (PHandoff HZ) n2st_318.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_318)). Qed.
Lemma n2ln318 : StartupHSMach.HSM.lin 1 n2q_317 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e318 : CK 2682 n2st_317 n2q_317 = CK 2681 n2st_318 n2q_318.
Proof. pose proof n2pc318 as H0. unfold n2r_318 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2681 2682 None n2st_317 n2q_317 n2st_318 hz2 n2ln318 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_317) with n2q_318 in H. exact H. Qed.
Definition n2r_319 : cres := CK 2681 n2st_318 (StartupHSMach.HSM.cutl HZ 1 n2q_318).
Local Strategy expand [n2r_319].
Definition n2st_319 : acs := StartupHSMach.HSM.hole_st n2r_319 n2st_318.
Local Strategy expand [n2st_319].
Definition n2q_319 : plan := StartupHSMach.HSM.rest 1 n2q_318.
Local Strategy expand [n2q_319].
Lemma n2pc319 : n2r_319 = CErr 4 (PHandoff HZ) n2st_319.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_319)). Qed.
Lemma n2ln319 : StartupHSMach.HSM.lin 1 n2q_318 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e319 : CK 2681 n2st_318 n2q_318 = CK 2680 n2st_319 n2q_319.
Proof. pose proof n2pc319 as H0. unfold n2r_319 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2680 2681 None n2st_318 n2q_318 n2st_319 hz2 n2ln319 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_318) with n2q_319 in H. exact H. Qed.
Definition n2r_320 : cres := CK 2680 n2st_319 (StartupHSMach.HSM.cutl HZ 1 n2q_319).
Local Strategy expand [n2r_320].
Definition n2st_320 : acs := StartupHSMach.HSM.hole_st n2r_320 n2st_319.
Local Strategy expand [n2st_320].
Definition n2q_320 : plan := StartupHSMach.HSM.rest 1 n2q_319.
Local Strategy expand [n2q_320].
Lemma n2pc320 : n2r_320 = CErr 4 (PHandoff HZ) n2st_320.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_320)). Qed.
Lemma n2ln320 : StartupHSMach.HSM.lin 1 n2q_319 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e320 : CK 2680 n2st_319 n2q_319 = CK 2679 n2st_320 n2q_320.
Proof. pose proof n2pc320 as H0. unfold n2r_320 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2679 2680 None n2st_319 n2q_319 n2st_320 hz2 n2ln320 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_319) with n2q_320 in H. exact H. Qed.
Definition n2r_321 : cres := CK 2679 n2st_320 (StartupHSMach.HSM.cutl HZ 1 n2q_320).
Local Strategy expand [n2r_321].
Definition n2st_321 : acs := StartupHSMach.HSM.hole_st n2r_321 n2st_320.
Local Strategy expand [n2st_321].
Definition n2q_321 : plan := StartupHSMach.HSM.rest 1 n2q_320.
Local Strategy expand [n2q_321].
Lemma n2pc321 : n2r_321 = CErr 4 (PHandoff HZ) n2st_321.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_321)). Qed.
Lemma n2ln321 : StartupHSMach.HSM.lin 1 n2q_320 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e321 : CK 2679 n2st_320 n2q_320 = CK 2678 n2st_321 n2q_321.
Proof. pose proof n2pc321 as H0. unfold n2r_321 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2678 2679 None n2st_320 n2q_320 n2st_321 hz2 n2ln321 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_320) with n2q_321 in H. exact H. Qed.
Definition n2r_322 : cres := CK 2678 n2st_321 (StartupHSMach.HSM.cutl HZ 1 n2q_321).
Local Strategy expand [n2r_322].
Definition n2st_322 : acs := StartupHSMach.HSM.hole_st n2r_322 n2st_321.
Local Strategy expand [n2st_322].
Definition n2q_322 : plan := StartupHSMach.HSM.rest 1 n2q_321.
Local Strategy expand [n2q_322].
Lemma n2pc322 : n2r_322 = CErr 4 (PHandoff HZ) n2st_322.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_322)). Qed.
Lemma n2ln322 : StartupHSMach.HSM.lin 1 n2q_321 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e322 : CK 2678 n2st_321 n2q_321 = CK 2677 n2st_322 n2q_322.
Proof. pose proof n2pc322 as H0. unfold n2r_322 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2677 2678 None n2st_321 n2q_321 n2st_322 hz2 n2ln322 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_321) with n2q_322 in H. exact H. Qed.
Definition n2r_323 : cres := CK 2677 n2st_322 (StartupHSMach.HSM.cutl HZ 1 n2q_322).
Local Strategy expand [n2r_323].
Definition n2st_323 : acs := StartupHSMach.HSM.hole_st n2r_323 n2st_322.
Local Strategy expand [n2st_323].
Definition n2q_323 : plan := StartupHSMach.HSM.rest 1 n2q_322.
Local Strategy expand [n2q_323].
Lemma n2pc323 : n2r_323 = CErr 4 (PHandoff HZ) n2st_323.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_323)). Qed.
Lemma n2ln323 : StartupHSMach.HSM.lin 1 n2q_322 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e323 : CK 2677 n2st_322 n2q_322 = CK 2676 n2st_323 n2q_323.
Proof. pose proof n2pc323 as H0. unfold n2r_323 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2676 2677 None n2st_322 n2q_322 n2st_323 hz2 n2ln323 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_322) with n2q_323 in H. exact H. Qed.
Definition n2r_324 : cres := CK 2676 n2st_323 (StartupHSMach.HSM.cutl HZ 1 n2q_323).
Local Strategy expand [n2r_324].
Definition n2st_324 : acs := StartupHSMach.HSM.hole_st n2r_324 n2st_323.
Local Strategy expand [n2st_324].
Definition n2q_324 : plan := StartupHSMach.HSM.rest 1 n2q_323.
Local Strategy expand [n2q_324].
Lemma n2pc324 : n2r_324 = CErr 4 (PHandoff HZ) n2st_324.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_324)). Qed.
Lemma n2ln324 : StartupHSMach.HSM.lin 1 n2q_323 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e324 : CK 2676 n2st_323 n2q_323 = CK 2675 n2st_324 n2q_324.
Proof. pose proof n2pc324 as H0. unfold n2r_324 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2675 2676 None n2st_323 n2q_323 n2st_324 hz2 n2ln324 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_323) with n2q_324 in H. exact H. Qed.
Definition n2r_325 : cres := CK 2675 n2st_324 (StartupHSMach.HSM.cutl HZ 1 n2q_324).
Local Strategy expand [n2r_325].
Definition n2st_325 : acs := StartupHSMach.HSM.hole_st n2r_325 n2st_324.
Local Strategy expand [n2st_325].
Definition n2q_325 : plan := StartupHSMach.HSM.rest 1 n2q_324.
Local Strategy expand [n2q_325].
Lemma n2pc325 : n2r_325 = CErr 4 (PHandoff HZ) n2st_325.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_325)). Qed.
Lemma n2ln325 : StartupHSMach.HSM.lin 1 n2q_324 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e325 : CK 2675 n2st_324 n2q_324 = CK 2674 n2st_325 n2q_325.
Proof. pose proof n2pc325 as H0. unfold n2r_325 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2674 2675 None n2st_324 n2q_324 n2st_325 hz2 n2ln325 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_324) with n2q_325 in H. exact H. Qed.
Definition n2xz_2 : acs := Eval vm_compute in StartupHSMach.HSM.kn_set_exact n2st_325 [].
Definition n2xk_2_0 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_325) 0 8 (length (kn n2st_325)).
Definition n2xk_2_1 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_325) 1 8 (length (kn n2st_325)).
Definition n2xk_2_2 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_325) 2 8 (length (kn n2st_325)).
Definition n2xk_2_3 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_325) 3 8 (length (kn n2st_325)).
Definition n2xk_2_4 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_325) 4 8 (length (kn n2st_325)).
Definition n2xk_2_5 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_325) 5 8 (length (kn n2st_325)).
Definition n2xk_2_6 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_325) 6 8 (length (kn n2st_325)).
Definition n2xk_2_7 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_325) 7 8 (length (kn n2st_325)).
Definition n2xs_2 : acs := StartupHSMach.HSM.kn_set_exact n2xz_2 (concat [n2xk_2_0; n2xk_2_1; n2xk_2_2; n2xk_2_3; n2xk_2_4; n2xk_2_5; n2xk_2_6; n2xk_2_7]).
Definition n2xq_2 : plan := Eval vm_compute in n2q_325.
Lemma n2xsE_2 : n2st_325 = n2xs_2.
Proof. vm_cast_no_check (@eq_refl acs n2xs_2). Qed.
Lemma n2xqE_2 : n2q_325 = n2xq_2.
Proof. vm_cast_no_check (@eq_refl plan n2xq_2). Qed.
Lemma n2xe_2 : CK 2674 n2st_325 n2q_325 = CK 2674 n2xs_2 n2xq_2.
Proof. exact (f_equal2 (fun s q => CK 2674 s q) n2xsE_2 n2xqE_2). Qed.
