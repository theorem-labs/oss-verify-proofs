(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP RuntimeInsertionA DriverRuntimeKitA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU ArmStmtSAUx.
Local Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.

Definition distinct (d:DS) (ps:list Z) pv := forall j, (j<16)%nat -> h_p (nth j (d_h d) h_empty)<>None -> nth j ps 0<>pv.
Definition view (bs:list Z) pv (m:mem) (d:DS) ps LA LBL := exists tab,
 lr tab m d ps LA LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.in_lib_arenaA LA pv (zlength bs) /\ bytes_at psegsAUS m pv (to_bytes bs) /\
 (forall a, pv<=a<pv+zlength bs -> ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA (d_t d) LA tab a) /\ distinct d ps pv.

Lemma bytes_keep bs pv LA (m mx:mem) :
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.in_lib_arenaA LA pv (zlength bs) -> bytes_at psegsAUS m pv (to_bytes bs) ->
 (forall x, 0<=x<2^64 -> in_ablk3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) x -> pv<=x<pv+zlength bs -> mx (wa x)=m (wa x)) ->
 bytes_at psegsAUS mx pv (to_bytes bs).
Proof.
 intros (b & pay & E & size) (low & high & read) keep. assert (len:length (to_bytes bs)=length bs) by apply length_map.
 split;[exact low|]. split;[exact high|]. intros k K. rewrite <- (read k K).
 unfold mrd. rewrite keep;try reflexivity;unfold zlength in *;try lia.
 exists b. split;[now apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.pay_arenaA_sub|lia].
Qed.

Lemma clear_words i d ps pv : distinct d ps pv -> distinct (hclr i d) (set_nthN i ps 0) pv.
Proof.
 unfold distinct;intros old j J occupied. change (h_p (nth j (set_nthN i (d_h d) h_empty) h_empty)<>None) in occupied.
 rewrite !set_nthN_set_nth in *. destruct (Nat.eq_dec j (N.to_nat i)) as [->|NE].
 - exfalso;apply occupied. destruct (Nat.lt_ge_cases (N.to_nat i) (length (d_h d))) as [L|L].
   + rewrite nth_set_nth_same by assumption;reflexivity.
   + rewrite nth_overflow;[reflexivity|rewrite length_set_nth;exact L].
 - rewrite !nth_set_nth_other in * by exact NE. now apply old.
Qed.

Section Insert.
 Context {rc:runConstT}. Variable resv:list (Z*Z). Variable depth:Z.
 Local Notation site := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeInsertionA.kill_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) hp AI depth resv).
 Lemma laws bs pv kind o : 0<pv<2^64 -> (kind=K_RAW /\ o=ZO_raw bs) \/ (kind=K_ZBUF /\ o=ZO_zbuf bs) ->
  (forall F d i victim,site (view bs pv) victim F i d) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeInsertionA.pend_lawsA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep hp AI depth resv (view bs pv) kind o pv (zlength bs).
 Proof.
  intros range kind_ok kill. constructor.
  - exact range.
  - intros m mx d ps LA LBL (tab & rep & inside & data & apart & words) keep arena.
    exists tab. split;[eapply (DriverAstrStreamLawsAU.fixed_frame tab);eassumption|].
    split;[exact inside|]. split;[eapply bytes_keep;[exact inside|exact data|intros x X B _;exact (proj1 (keep x X (or_intror (or_introl B)) ))]|tauto].
  - intros m d dx ps LA LBL (tab & rep & inside & data & apart & words) dh dt db da.
    exists tab. split;[eapply (DriverAstrStreamLawsAU.fixed_vm tab);eassumption|].
    unfold distinct in *. rewrite dh, dt;tauto.
  - intros m d ps LA LBL e (tab & rep & _) member.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_kindsA _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsAH_full tab) m d ps LA LBL e (proj1 rep) member).
  - intros m d ps LA LBL i obj (tab & rep & _) idx get kind'.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_zstrmA _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsAH_full tab) m d ps LA LBL i obj (proj1 rep) idx get kind').
  - intros m d ps LA LBL i (tab & rep & inside & data & apart & words) clear.
    exists tab. split;[split;[|exact (proj2 rep)];eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_clearA _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsAH_full tab));first [exact (proj1 rep)|eassumption]|].
    split;[exact inside|]. split;[exact data|]. split;[exact apart|now apply clear_words].
  - exact kill.
  - intros m d ps LA LBL i (tab & rep & inside & data & apart & words) idx empty. destruct rep as [rep valid]. split;[exists tab|exact valid].
    rewrite !set_nthN_set_nth. rewrite nthN_nth in empty.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.lu_file_bytesA;first [exact rep|exact empty|exact kind_ok|exact range|exact data|exact inside|exact apart
       |solve [intros;apply words;assumption]|reflexivity|lia].
 Qed.
End Insert.
