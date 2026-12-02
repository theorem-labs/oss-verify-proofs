(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Prelim ZApi ZInst ZApiC ZHarnessC.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd Zlib_iface Z_kit Z_dview Z_drep Z_zrd Zg_defl_path2 Zg_defl_pathi2 Zg_defl_path3 Zg_defl_pathi3 Zc_zrd.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe RefDeflateRel RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI4 BoundFw BoundCall.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel ZApiInst ZTaint HarnessSmall HarnessCompress ZApiInstC ZTaintC.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition DREL_zdc3_stmt : Prop :=
  forall s_a inp x aout flush, DREL s_a x -> dcall_wf (mkZCall inp aout (dz_z x)) ->
    flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_FULL_FLUSH ->
  let r_a := deflate_m s_a (mkZCall inp aout (dz_z x)) flush in
  let '(x', consumed, bs, rc) := zdc_deflate inp x aout flush in
  DREL (fst r_a) x' /\ zr_strm (snd r_a) = dz_z x'
  /\ consumed = zr_consumed (snd r_a) /\ bs = zr_output (snd r_a) /\ rc = zr_rc (snd r_a).

(* the 0 / 4 half is compress's *)
Lemma DREL_zdc3_of : (forall s_a inp x aout, DREL s_a x -> dcall_wf (mkZCall inp aout (dz_z x)) ->
    let r_a := deflate_m s_a (mkZCall inp aout (dz_z x)) Z_FULL_FLUSH in
    let '(x', consumed, bs, rc) := zdc_deflate inp x aout Z_FULL_FLUSH in
    DREL (fst r_a) x' /\ zr_strm (snd r_a) = dz_z x'
    /\ consumed = zr_consumed (snd r_a) /\ bs = zr_output (snd r_a) /\ rc = zr_rc (snd r_a)) ->
  DREL_zdc3_stmt.
Proof.
  intros H3. unfold DREL_zdc3_stmt. intros s_a inp x aout flush DR Hz [F|[F|F]].
  - exact (DREL_zdc s_a inp x aout flush DR Hz (or_introl F)).
  - exact (DREL_zdc s_a inp x aout flush DR Hz (or_intror F)).
  - subst flush. exact (H3 s_a inp x aout DR Hz).
Qed.

Section PURE_D3.
  Hypothesis DRZ3 : DREL_zdc3_stmt.
  Variables (sa : deflate_state) (inp : list Z) (x : dstream) (ao flush : Z).
  Hypothesis DR : DREL sa x.
  Hypothesis PT : PATG2 sa.
  Hypothesis ZOK : zstrm_okP (dz_z x).
  Hypothesis HIL : zlength inp < 2 ^ 31.
  Hypothesis HTIN : zs_total_in (dz_z x) + zlength inp < 2 ^ 63.
  Hypothesis HAO : 0 <= ao < 2 ^ 31.
  Hypothesis HD : Forall (fun c => 0 <= c < 256) inp.
  Hypothesis HFL : flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_FULL_FLUSH.

  Definition czcF : ZCall := mkZCall inp ao (dz_z x).
  Definition cd0F : deflate_state := set_strm sa (cstrm_of_call czcF).

  Lemma czcF_wf : dcall_wf czcF.
  Proof.
    unfold dcall_wf, czcF. cbn [zc_strm zc_avail_out zc_input]. split; [exact ZOK|]. split; [lia|]. split; [lia|]. exact HD.
  Qed.

  Lemma HFL4C : flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK \/ flush = Z_FULL_FLUSH.
  Proof. destruct HFL as [F|[F|F]]; [left| right; left| right; right; right]; exact F. Qed.

  Lemma czcF_path : defl_pathg3 inp flush (deflate_core cd0F flush) cd0F.
  Proof.
    destruct (DREL_sizes sa x DR) as (HDD & _ & _ & WS & HS & LBS).
    exact (defl_pathg3_intro sa czcF flush HDD czcF_wf PT WS HS LBS HFL4C HIL (proj2 HAO)).
  Qed.

  Lemma czcF_SV : SV (cstrm_of_call czcF) (fst (deflate_core cd0F flush)) /\ PATG2 (fst (deflate_core cd0F flush))
                  /\ fwT (fst (deflate_core cd0F flush)) = zs_total_in (dz_z x).
  Proof.
    destruct (DREL_sizes sa x DR) as (HDD & _ & _ & WS & HS & LBS).
    destruct (deflate_core_P2g3 sa czcF flush HDD czcF_wf PT WS HS LBS HFL4C HIL (proj2 HAO)) as [PF [DCF _]].
    split; [exact (proj2 DCF)|]. split; [exact PF|].
    destruct czcF_path as [[_ E] _]. rewrite E. unfold fwT, cd0F. cbn [ds_strm set_strm cstrm_of_call cs_total_in cs_next_in].
    unfold czcF. cbn [zc_strm]. rewrite Z.sub_0_r. rewrite wrap64_mod. apply Z.mod_small. destruct ZOK as ((T0 & T1) & _). lia.
  Qed.

  Lemma zdf_call_facts :
    let sF := fst (deflate_core cd0F flush) in let cF := ds_strm sF in
    let '(x', consumed, bs, rc) := zdc_deflate inp x ao flush in
    DREL sF x' /\ PATG2 sF /\ zstrm_okP (dz_z x')
    /\ rc = snd (deflate_core cd0F flush) /\ bs = rev (cs_out_rev cF)
    /\ zs_total_in (dz_z x') = cs_total_in cF /\ zs_total_out (dz_z x') = cs_total_out cF
    /\ zs_msg (dz_z x') = cs_msg cF /\ zs_data_type (dz_z x') = cs_data_type cF /\ zs_adler (dz_z x') = cs_adler cF
    /\ cs_total_in cF = zs_total_in (dz_z x) + cs_next_in cF
    /\ 0 <= cs_next_in cF <= zlength inp /\ cs_avail_in cF = zlength inp - cs_next_in cF /\ consumed = cs_next_in cF
    /\ cs_total_out cF = wrap64 (zs_total_out (dz_z x) + Z.of_nat (length (cs_out_rev cF)))
    /\ cs_avail_out cF = ao - Z.of_nat (length (cs_out_rev cF))
    /\ zlength bs = Z.of_nat (length (cs_out_rev cF)) /\ Z.of_nat (length (cs_out_rev cF)) <= ao
    /\ Forall (fun c => 0 <= c < 256) bs.
  Proof.
    cbv zeta. pose proof czcF_wf as Hzc.
    pose proof (DRZ3 sa inp x ao flush DR Hzc HFL) as ZD. cbv zeta in ZD. fold czcF in ZD.
    destruct (zdc_deflate inp x ao flush) as [[[x' consumed] bs] rc].
    destruct czcF_SV as (SVF & PATF & FT).
    unfold deflate_m in ZD. fold cd0F in ZD.
    destruct (deflate_core cd0F flush) as [sF rcF] eqn:EC. cbn [fst snd] in *.
    destruct ZD as (DR' & EZ & ECO & EBS & ERC).
    unfold zret_of_cs in EZ, ECO, EBS, ERC. cbn [zr_strm zr_consumed zr_output zr_rc] in EZ, ECO, EBS, ERC.
    pose proof (sv_inlen _ _ SVF) as I1. pose proof (sv_nin _ _ SVF) as I2. pose proof (sv_ain _ _ SVF) as I3.
    pose proof (sv_out _ _ SVF) as O1. pose proof (sv_aout _ _ SVF) as O2. pose proof (sv_tout _ _ SVF) as O3.
    pose proof (sv_tin _ _ SVF) as T1. pose proof (sv_outb _ _ SVF) as OB.
    assert (IL : arr_len (cs_input (cstrm_of_call czcF)) = zlength inp) by (cbn [cstrm_of_call cs_input]; rewrite arr_len_of_list; reflexivity).
    rewrite IL in I1.
    assert (EO0 : cs_out_rev (cstrm_of_call czcF) = [] /\ cs_avail_out (cstrm_of_call czcF) = ao /\ cs_total_out (cstrm_of_call czcF) = zs_total_out (dz_z x))
      by (unfold czcF; cbn; repeat split; reflexivity).
    destruct EO0 as (EO1 & EO2 & EO3). rewrite EO1, EO2 in O1. rewrite EO1, EO3 in O3. cbn [zlen length Z.of_nat] in O1, O3. rewrite Z.sub_0_r in O3.
    assert (LBS : zlength bs = Z.of_nat (length (cs_out_rev (ds_strm sF)))).
    { rewrite EBS. unfold cs_output. rewrite rev_append_rev, app_nil_r. unfold zlength. rewrite length_rev. reflexivity. }
    unfold zlen in O1, O3. cbn [length Z.of_nat] in O1.
    unfold fwT in FT.
    assert (TI : cs_total_in (ds_strm sF) = zs_total_in (dz_z x) + cs_next_in (ds_strm sF)).
    { apply (BoundCall.wrap64_sub_inj _ _ _ ltac:(rewrite FT; symmetry; apply wrap64_id; destruct ZOK as ((A0 & A1) & _); lia) T1).
      destruct ZOK as ((A0 & A1) & _). unfold zlength in HIL, HTIN, I1. lia. }
    split; [exact DR'|]. split; [exact PATF|].
    split. { rewrite <- EZ. unfold zstrm_okP, zstrm_of_cs. cbn [zs_total_in zs_total_out zs_adler zs_data_type].
             split; [exact T1|]. split; [rewrite O3; apply wrap64_range|]. split; [exact (sv_adler _ _ SVF)| exact (sv_dt _ _ SVF)]. }
    split; [exact ERC|].
    split; [rewrite EBS; unfold cs_output; rewrite rev_append_rev, app_nil_r; reflexivity|].
    rewrite <- EZ. unfold zstrm_of_cs. cbn [zs_total_in zs_total_out zs_msg zs_data_type zs_adler].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact TI|]. split; [lia|]. split; [lia|]. split; [exact ECO|]. split; [exact O3|]. split; [lia|]. split; [exact LBS|]. split; [lia|].
    rewrite EBS. unfold cs_output. rewrite rev_append_rev, app_nil_r. apply Forall_rev. exact OB.
  Qed.
End PURE_D3.
