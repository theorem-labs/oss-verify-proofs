(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS GzWrite_m GzWriteRun StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts GzVprintfRunW6 GzReadLfrS GzCompRunCPf GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorRun GzReadRun GzRunS GzPathS GzWriteRunPf GzPrintfRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_model2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt GzCallP GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzVacateS GzDpostSeqP SysCellsP GzStateRebuildP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsP GzKeepSeqP GzRpresFreshP GzCstoreP ZliftSTailP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzVprintfS RoLitP StdioFiles GzWriteDS GzWriteAtSc GzRheapSsp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_pop_arg F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzVprintfPhases.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzVprintfWalkP GzVprintfPfTail GzVprintfArgsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWordLawS.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMZ A := (ZIface.SM ZHooksS.zgS A).
Module HVW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzVprintfRunW6.
Module HRF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunFacts.
Module HCR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.
Module HPR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintfRunPf.
Module HWR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRunPf.
Module HWW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.
Module HPM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
Module HPM2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model2.
Module HTL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzVprintfPfTail.

 
Definition hd_k4 (out : list Z) (r : Z) (pv : Z * gzst) (hk : GH) : SMZ (Z * gzst) :=
  let '(v, g) := pv in
  if negb (gz_err g =? Z_OK) && (gz_again g =? 0) then ZIface.sret (gz_err g, g)
  else if negb (gz_err g =? Z_OK) && (v =? 1) then gzv_stall hk g else gzv_body hk g out r.
Definition hd_k3 (out : list Z) (r : Z) (pz : Z * gzst) (hk : GH) : SMZ (Z * gzst) :=
  let '(rz, g) := pz in
  if rz =? -1 then ZIface.sret (gz_err g, g) else ZIface.sbind (vacate_x hk g) (fun p => hd_k4 out r p hk).
Definition hd_z (g : gzst) (hk : GH) : SMZ (Z * gzst) :=
  if negb (gz_skip g =? 0) then GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g
  else ZIface.sret (0, g).
Definition hd_k2 (out : list Z) (r : Z) (pi : Z * gzst) (hk : GH) : SMZ (Z * gzst) :=
  let '(ri, g) := pi in
  if ri =? -1 then ZIface.sret (gz_err g, g) else ZIface.sbind (hd_z g hk) (fun p => hd_k3 out r p hk).
Definition hd_i (g : gzst) (hk : GH) : SMZ (Z * gzst) :=
  if gz_size g =? 0 then GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g else ZIface.sret (0, g).
Definition hd_k1 (out : list Z) (r : Z) (g : gzst) (hk : GH) : SMZ (Z * gzst) :=
  ZIface.sbind (hd_i g hk) (fun p => hd_k2 out r p hk).

Lemma hd_split : forall (hk : GH) g out r,
  (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))) = false ->
  gzvprintf_x hk g out r = ZIface.sbind (GzErrorS.gz_error_h hk g Z_OK None) (fun g1 => hd_k1 out r g1 hk).
Proof. intros hk g out r E. unfold gzvprintf_x. rewrite E. reflexivity. Qed.

 
Lemma hd_vac_lfr : forall g, HRF.gz_lfr ZHooksD.G0 (fun hk => vacate_x hk g).
Proof.
  intros g. unfold vacate_x. destruct (gz_next_in g) as [q | a].
  - destruct (q + gz_avail_in g <=? gz_size g); [apply HRF.gz_lfr_ret |].
    apply HRF.gz_lfr_bind; [apply HWR.lfr_comp_x |].
    intros [[x g1] e]. cbv beta iota zeta. destruct (gz_avail_in g1 =? 0); apply HRF.gz_lfr_ret.
  - apply HRF.gz_lfr_ret.
Qed.

Lemma hd_tail_lfr : forall g r, HRF.gz_lfr ZHooksD.G0 (fun hk => gzv_tail hk g r).
Proof.
  intros g r. exact (HRF.gz_lfr_bind ZHooksD.G0 _ _ (hd_vac_lfr (HTL.tl_adv g r)) (HTL.tl_k_lfr r)).
Qed.

Lemma hd_body_lfr : forall g out r, HRF.gz_lfr ZHooksD.G0 (fun hk => gzv_body hk g out r).
Proof.
  intros g out r. unfold gzv_body. cbv zeta.
  apply HRF.gz_lfr_if; [apply HRF.gz_lfr_ret | apply hd_tail_lfr].
Qed.

Lemma hd_k4_lfr : forall out r pv, HRF.gz_lfr ZHooksD.G0 (hd_k4 out r pv).
Proof.
  intros out r [v g]. unfold hd_k4. cbv beta iota.
  apply HRF.gz_lfr_if; [apply HRF.gz_lfr_ret |].
  apply HRF.gz_lfr_if; [| apply hd_body_lfr].
  unfold gzv_stall. apply HRF.gz_lfr_bind; [apply HWR.lfr_error_h | intros; apply HRF.gz_lfr_ret].
Qed.

Lemma hd_k3_lfr : forall out r pz, HRF.gz_lfr ZHooksD.G0 (hd_k3 out r pz).
Proof.
  intros out r [rz g]. unfold hd_k3. cbv beta iota.
  apply HRF.gz_lfr_if; [apply HRF.gz_lfr_ret |].
  exact (HRF.gz_lfr_bind ZHooksD.G0 _ _ (hd_vac_lfr g) (hd_k4_lfr out r)).
Qed.

Lemma hd_z_lfr : forall g, HRF.gz_lfr ZHooksD.G0 (hd_z g).
Proof. intros g. unfold hd_z. apply HRF.gz_lfr_if; [apply HWR.lfr_zero | apply HRF.gz_lfr_ret]. Qed.

Lemma hd_k2_lfr : forall out r pi, HRF.gz_lfr ZHooksD.G0 (hd_k2 out r pi).
Proof.
  intros out r [ri g]. unfold hd_k2. cbv beta iota.
  apply HRF.gz_lfr_if; [apply HRF.gz_lfr_ret |].
  exact (HRF.gz_lfr_bind ZHooksD.G0 _ _ (hd_z_lfr g) (hd_k3_lfr out r)).
Qed.

Lemma hd_i_lfr : forall g, HRF.gz_lfr ZHooksD.G0 (hd_i g).
Proof. intros g. unfold hd_i. apply HRF.gz_lfr_if; [apply HWR.lfr_init | apply HRF.gz_lfr_ret]. Qed.

Lemma hd_k1_lfr : forall out r g, HRF.gz_lfr ZHooksD.G0 (hd_k1 out r g).
Proof. intros out r g. exact (HRF.gz_lfr_bind ZHooksD.G0 _ _ (hd_i_lfr g) (hd_k2_lfr out r)). Qed.

 
Lemma hd_k4_run : forall g3 v g4 out r kept, HWW.gz_wokw g3 -> gz_size g3 <> 0 -> gz_s32 (gz_err g3) ->
  HVW.vw_post g3 (v, g4) kept -> GzWrite_m.byte_list out ->
  HRF.gz_runL 2 2 ZHooksD.G0 (hd_k4 out r (v, g4)) kept (fun _ _ => True).
Proof.
  intros g3 v g4 out r kept W3 NZ3 ES3 (P4 & W4c & SF4 & AV4 & V01 & V0 & V1 & SZ4 & ES4 & _ & _ & HV4) BO.
  cbn [fst snd] in *.
  destruct (HPR.pr_wok_bounds g3 W3 NZ3) as (_ & _ & AV3).
  assert (Ev : v = 0).
  { destruct V01 as [Ev | Ev]; [exact Ev | exfalso]. destruct (V1 Ev) as (_ & L). lia. }
  subst v. destruct (V0 eq_refl) as (NUL4 & BQ4).
  assert (W4 : HWW.gz_wokw g4) by (apply HVW.vw_wokwc_strict; [exact W4c | intros _; split; [exact NUL4 | exact BQ4]]).
  assert (NZ4 : gz_size g4 <> 0) by (rewrite SZ4; exact NZ3).
  assert (ES4' : gz_s32 (gz_err g4)) by exact (ES4 ES3).
  destruct (HPR.pr_wok_bounds g4 W4 NZ4) as (NUL4' & BQ4' & AV4').
  unfold hd_k4. cbv beta iota.
  destruct (negb (gz_err g4 =? Z_OK) && (gz_again g4 =? 0)).
  { apply HRF.gz_runL_ret; [lia | lia | exact I]. }
  change (0 =? 1) with false. rewrite andb_false_r. cbv iota.
  unfold gzv_body.
  destruct (Z.eqb_spec (gz_avail_in g4) 0) as [A4 | A4].
  - apply (HRF.gz_runL_weaken 2 2 2 2 ZHooksD.G0 _ _ (HPR.pr_wpost g4)); [lia | lia | intros p k _; exact I |].
    exact (HPR.pr_last g4 (gz_set_next_in (GpBuf 0) g4) out r kept 0
             (HVW.vw_wokwc_avail0 g4 W4c A4) NZ4 eq_refl ltac:(lia) ltac:(cbn; lia) ltac:(cbn; lia)
             P4 eq_refl ES4' eq_refl BO).
  - assert (XQ : exists q4, gz_next_in g4 = GpBuf q4).
    { destruct (gz_next_in g4) as [q4 | a4] eqn:NX4; [exists q4; reflexivity |].
      exfalso. destruct (NUL4' a4 eq_refl) as (_ & A0). exact (A4 A0). }
    destruct XQ as (q4 & NX4). destruct (BQ4' q4 NX4 ltac:(lia)) as (Q4 & QA4).
    apply (HRF.gz_runL_weaken 2 2 2 2 ZHooksD.G0 _ _ (HPR.pr_wpost g4)); [lia | lia | intros p k _; exact I |].
    exact (HPR.pr_last g4 g4 out r kept q4 W4c NZ4 NX4 Q4 ltac:(lia) QA4 P4 eq_refl ES4' eq_refl BO).
Qed.

Lemma hd_k3_run : forall g2 own rz g3 kept out r, HCR.zrel_pb g2 own (rz, g3) kept -> gz_size g2 <> 0 ->
  gz_s32 (gz_err g2) -> GzWrite_m.byte_list out ->
  HRF.gz_runL 3 3 ZHooksD.G0 (hd_k3 out r (rz, g3)) kept (fun _ _ => True).
Proof.
  intros g2 own rz g3 kept out r ((W3 & P3 & SF3 & SZ3 & ES3 & _ & _) & _ & HV3) NZ2 ES2 BO.
  cbn [fst snd] in *. unfold hd_k3. cbv beta iota.
  destruct (rz =? -1). { apply HRF.gz_runL_ret; [lia | lia | exact I]. }
  assert (NZ3 : gz_size g3 <> 0) by (rewrite SZ3; exact NZ2).
  destruct (HPR.pr_wok_bounds g3 W3 NZ3) as (NUL3 & _ & AV3).
  apply (HRF.gz_runL_bind 1 1 2 2) with (R1 := HVW.vw_post g3); [lia | |].
  { eapply HRF.gz_runL_perm; [exact P3 | intros a k k' Pk (Pa & X); exact (conj (perm_trans Pa Pk) X) |].
    exact (HVW.vw_vacate_runL GzCompRunCPf.gz_comp_run_bufs_c g3 (HWW.gz_wokw_wokwc g3 W3) NZ3 NUL3). }
  intros [v g4] kept4 H4. exact (hd_k4_run g3 v g4 out r kept4 W3 NZ3 (ES3 ES2) H4 BO).
Qed.

Lemma hd_z_run : forall g2 kept, HWW.gz_wokw g2 -> gz_size g2 <> 0 -> Permutation (gz_blks g2) kept ->
  HRF.gz_runL 1 1 ZHooksD.G0 (hd_z g2) kept (HCR.zrel_pb g2 kept).
Proof.
  intros g2 kept W2 NZ2 P2. unfold hd_z.
  destruct (gz_skip g2 =? 0) eqn:SKZ; cbn [negb].
  - apply HRF.gz_runL_ret; [lia | lia |]. unfold HCR.zrel_pb, HCR.zrel. cbn [fst snd].
    split; [| split; [intros PB U; split; [exact PB | split; [exact U | reflexivity]] | reflexivity]].
    split; [exact W2 |]. split; [exact P2 |]. split; [reflexivity |]. split; [reflexivity |].
    split; [intros H; exact H |].
    split; [intros B U; split; [exact B | split; [exact U | reflexivity]] | left; split; reflexivity].
  - unfold GzWrite_m.gz_zero_m. rewrite (proj2 (Z.eqb_neq _ _) NZ2).
    apply (HRF.gz_runL_weaken (0 + 1) (0 + 1) 1 1 ZHooksD.G0 _ _ (HCR.zrel_pb g2 kept));
      [lia | lia | intros a k H; exact H |].
    apply (HRF.gz_runL_bind 0 0 1 1) with (R1 := fun p k => p = (0, g2) /\ k = kept); [lia | |].
    { apply HRF.gz_runL_ret; [lia | lia | split; reflexivity]. }
    intros p k (-> & ->). cbv beta iota. change (0 =? -1) with false. cbv iota.
    apply (HRF.gz_runL_of_runLd HCR.ntz 1); [intros a; unfold HCR.ntz; destruct (fst a =? -1); lia |].
    exact (HCR.zero_rest_pb g2 kept W2 NZ2 P2).
Qed.

Lemma hd_k2_run : forall g1 ri g2 kept out r, HCR.irel g1 (ri, g2) kept -> gz_s32 (gz_err g1) ->
  GzWrite_m.byte_list out ->
  HRF.gz_runL 4 4 ZHooksD.G0 (hd_k2 out r (ri, g2)) kept (fun _ _ => True).
Proof.
  intros g1 ri g2 kept out r (WR2 & RS2 & SK2 & PO2 & HV2) ES1 BO. cbn [fst snd] in *.
  destruct WR2 as (W2 & P2 & SF2 & ES2). cbn [snd] in W2, P2, SF2, ES2.
  unfold hd_k2. cbv beta iota.
  destruct (Z.eqb_spec ri (-1)) as [RI | RI]. { apply HRF.gz_runL_ret; [lia | lia | exact I]. }
  destruct RS2 as [[RI' _] | [RI0 NZ2]]; [exfalso; exact (RI RI') |].
  apply (HRF.gz_runL_bind 1 1 3 3) with (R1 := HCR.zrel_pb g2 kept); [lia | exact (hd_z_run g2 kept W2 NZ2 P2) |].
  intros [rz g3] kept3 H3. exact (hd_k3_run g2 kept rz g3 kept3 out r H3 NZ2 (ES2 ES1) BO).
Qed.

Lemma hd_i_run : forall g1 kept, HWW.gz_wokw g1 -> Permutation (gz_blks g1) kept ->
  HRF.gz_runL 7 7 ZHooksD.G0 (hd_i g1) kept (HCR.irel g1).
Proof.
  intros g1 kept W1 P1. unfold hd_i.
  destruct (Z.eqb_spec (gz_size g1) 0) as [SZ | SZ].
  - eapply HRF.gz_runL_perm; [exact P1 | intros a k k' Pk (WR & X); exact (conj (HPR.pr_wrel_perm _ _ _ _ WR Pk) X) |].
    apply HCR.init_runL6; [exact W1 | exact SZ].
  - apply HRF.gz_runL_ret; [lia | lia |]. unfold HCR.irel. cbn [fst snd].
    split; [split; [exact W1 | split; [exact P1 | split; [reflexivity | intros H; exact H]]] |].
    split; [right; split; [reflexivity | exact SZ] |]. split; [reflexivity | split; reflexivity].
Qed.

Lemma hd_k1_run : forall g1 kept out r, HWW.gz_wokw g1 -> Permutation (gz_blks g1) kept -> gz_s32 (gz_err g1) ->
  GzWrite_m.byte_list out ->
  HRF.gz_runL 11 11 ZHooksD.G0 (hd_k1 out r g1) kept (fun _ _ => True).
Proof.
  intros g1 kept out r W1 P1 ES1 BO. unfold hd_k1.
  apply (HRF.gz_runL_bind 7 7 4 4) with (R1 := HCR.irel g1); [lia | exact (hd_i_run g1 kept W1 P1) |].
  intros [ri g2] kept2 H2. exact (hd_k2_run g1 ri g2 kept2 out r H2 ES1 BO).
Qed.



Lemma hd_lit_forall : forall (P : Z -> Prop) s, Forall P s -> Forall P (HPM.lit_run s).
Proof.
  intros P s. induction s as [|c s IH]; intros H; cbn [HPM.lit_run]; [constructor |].
  inversion H as [|c' s' Hc Hs]; subst.
  destruct ((c =? 0) || (c =? 37)); [constructor | constructor; [exact Hc | exact (IH Hs)]].
Qed.

Lemma hd_flags_forall : forall (P : Z -> Prop) s fl, Forall P s -> Forall P (snd (HPM.parse_flags s fl)).
Proof.
  intros P s. induction s as [|c s IH]; intros fl H; cbn [HPM.parse_flags]; [exact H |].
  destruct (HPM.flag_bit c); [| exact H]. inversion H; subst. apply IH. assumption.
Qed.

Lemma hd_getint_forall : forall (P : Z -> Prop) s i w s', Forall P s -> HPM.getint s i = Some (w, s') -> Forall P s'.
Proof.
  intros P s. induction s as [|c s IH]; intros i w s' H E; cbn [HPM.getint] in E.
  - injection E as _ <-. exact H.
  - destruct (HPM.is_digit c).
    + match type of E with context [if ?b then _ else _] => destruct b end; [discriminate E |].
      inversion H; subst. eapply IH; [eassumption | exact E].
    + injection E as _ <-. exact H.
Qed.

Lemma hd_pdir_forall : forall (P : Z -> Prop) s d s3, Forall P s -> HPM.parse_dir s = Some (d, s3) -> Forall P s3.
Proof.
  intros P s d s3 H E. unfold HPM.parse_dir in E. cbv zeta in E.
  match type of E with context [if ?b then _ else _] => destruct b end; [discriminate E |].
  pose proof (hd_flags_forall P s 0 H) as F1.
  destruct (HPM.parse_flags s 0) as [fl s1] eqn:EF. cbn [snd] in F1. cbv beta iota in E.
  destruct s1 as [|c1 s1']; [discriminate E |].
  destruct (c1 =? 42); [discriminate E |]. cbv beta iota in E.
  destruct (HPM.getint (c1 :: s1') 0) as [[w s2]|] eqn:EG; [| discriminate E]. cbv beta iota in E.
  pose proof (hd_getint_forall P _ _ _ _ F1 EG) as F2.
  destruct s2 as [|c2 s2']; [discriminate E |].
  destruct (c2 =? 46); cbv beta iota in E.
  - destruct s2' as [|c3 s3']; [discriminate E |].
    destruct (c3 =? 42); cbv beta iota in E; [discriminate E |].
    destruct (HPM.getint (c3 :: s3') 0) as [[pp s3x]|] eqn:EG2; [| discriminate E]. cbv beta iota in E.
    pose proof (hd_getint_forall P _ _ _ _ (Forall_inv_tail F2) EG2) as F3.
    destruct (HPM.conv_state s3x) as [[[ty ps] n]|]; [| discriminate E].
    injection E as _ <-. apply HVW.vw_forall_skipn. exact F3.
  - destruct (HPM.conv_state (c2 :: s2')) as [[[ty ps] n]|]; [| discriminate E].
    injection E as _ <-. apply HVW.vw_forall_skipn. exact F2.
Qed.

Lemma hd_pdir2_forall : forall (P : Z -> Prop) s d st s3, Forall P s -> HPM2.parse_dir_new s = Some (d, st, s3) ->
  Forall P s3.
Proof.
  intros P s d st s3 H E. unfold HPM2.parse_dir_new in E. cbv zeta in E.
  match type of E with context [if ?b then _ else _] => destruct b end; [discriminate E |].
  pose proof (hd_flags_forall P s 0 H) as F1.
  destruct (HPM.parse_flags s 0) as [fl s1] eqn:EF. cbn [snd] in F1. cbv beta iota in E.
  destruct s1 as [|c1 s1']; [discriminate E |].
  destruct (c1 =? 42); [discriminate E |]. cbv beta iota in E.
  destruct (HPM.getint (c1 :: s1') 0) as [[w s2]|] eqn:EG; [| discriminate E]. cbv beta iota in E.
  pose proof (hd_getint_forall P _ _ _ _ F1 EG) as F2.
  destruct s2 as [|c2 s2']; [discriminate E |].
  destruct (c2 =? 46); cbv beta iota in E.
  - destruct s2' as [|c3 s3']; [discriminate E |].
    pose proof (Forall_inv_tail F2) as F2'.
    destruct (c3 =? 42); cbv beta iota in E.
    + assert (F3 : Forall P s3') by exact (Forall_inv_tail F2').
      destruct s3' as [|c4 [|c5 s5]]; cbv beta iota in E;
        [| | match type of E with context [if ?b then _ else _] => destruct b end; cbv beta iota in E;
             [discriminate E |]];
        (match type of E with context [HPM2.conv_state2 ?x] => destruct (HPM2.conv_state2 x) as [[[ty ps] n]|] end;
         [| discriminate E]);
        injection E as _ _ <-; apply HVW.vw_forall_skipn; exact F3.
    + destruct (HPM.getint (c3 :: s3') 0) as [[pp s3x]|] eqn:EG2; [| discriminate E]. cbv beta iota in E.
      pose proof (hd_getint_forall P _ _ _ _ F2' EG2) as F3.
      destruct (HPM2.conv_state2 s3x) as [[[ty ps] n]|]; [| discriminate E].
      injection E as _ _ <-. apply HVW.vw_forall_skipn. exact F3.
  - destruct (HPM2.conv_state2 (c2 :: s2')) as [[[ty ps] n]|]; [| discriminate E].
    injection E as _ _ <-. apply HVW.vw_forall_skipn. exact F2.
Qed.

Lemma hd_loop2_bl : forall f s args cnt ps r, Forall (fun c => 0 <= c < 256) s -> Forall HPR.pp_argok args ->
  HPM2.printf_pieces_loop2 f s args cnt = Some (ps, r) -> Forall GzWrite_m.byte_list ps.
Proof.
  induction f as [|f IH]; intros s args cnt ps r Hs Ha H; [discriminate H |].
  destruct s as [|c s']; [discriminate H |].
  rewrite HPR.pp_loop2_step in H. cbv beta iota zeta in H.
  destruct (c =? 0); [injection H as <- _; constructor |].
  pose proof (hd_lit_forall _ _ Hs) as FL.
  match type of H with context [skipn ?n (c :: s')] =>
    pose proof (HVW.vw_forall_skipn _ n _ Hs) as FS; destruct (skipn n (c :: s')) as [|c1 s2] eqn:ES;
    [discriminate H |]; try rewrite ES in FS end.
  cbv beta iota in H.
  match type of H with context [if ?b then _ else _] => destruct b end; [discriminate H |]. cbv beta iota in H.
  match type of H with context [if ?b then _ else _] => destruct b end; cbv beta iota in H.
  - match type of H with context [if ?b then _ else _] => destruct b end; [discriminate H |]. cbv beta iota in H.
    match type of H with context [HPM2.printf_pieces_loop2 f ?x ?y ?z] =>
      destruct (HPM2.printf_pieces_loop2 f x y z) as [[ps' r']|] eqn:ER; [| discriminate H] end.
    injection H as <- _. constructor; [exact FL | exact (IH _ _ _ _ _ FS Ha ER)].
  - pose proof (Forall_inv_tail FS) as FS2.
    destruct (HPM.parse_dir s2) as [[d s3]|] eqn:EP; cbv beta iota in H.
    + destruct args as [|a args']; [discriminate H |].
      destruct (HPM.conv_pieces cnt d a) as [[ps1 cnt']|] eqn:EC; [| discriminate H]. cbv beta iota in H.
      destruct (HPM2.printf_pieces_loop2 f s3 args' cnt') as [[ps' r']|] eqn:ER; [| discriminate H].
      injection H as <- _.
      constructor; [constructor |]. apply Forall_app. split.
      * exact (HPR.pp_conv _ _ _ _ _ (Forall_inv Ha) EC).
      * exact (IH _ _ _ _ _ (hd_pdir_forall _ _ _ _ FS2 EP) (Forall_inv_tail Ha) ER).
    + destruct (HPM2.parse_dir_new s2) as [[[d st] s3]|] eqn:EP2; [| discriminate H].
      pose proof (hd_pdir2_forall _ _ _ _ _ FS2 EP2) as FS3.
      destruct st; cbv beta iota in H.
      * destruct args as [|a0 args0]; [discriminate H |].
        destruct a0; cbv beta iota in H; try discriminate H.
        destruct args0 as [|a args']; [discriminate H |].
        match type of H with context [HPM2.conv_pieces2 ?c ?dd ?x] =>
          destruct (HPM2.conv_pieces2 c dd x) as [[ps1 cnt']|] eqn:EC; [| discriminate H] end.
        cbv beta iota in H.
        destruct (HPM2.printf_pieces_loop2 f s3 args' cnt') as [[ps' r']|] eqn:ER; [| discriminate H].
        injection H as <- _.
        pose proof (Forall_inv_tail Ha) as Ha1.
        constructor; [constructor |]. apply Forall_app. split.
        -- exact (HPR.pp_conv2 _ _ _ _ _ (Forall_inv Ha1) EC).
        -- exact (IH _ _ _ _ _ FS3 (Forall_inv_tail Ha1) ER).
      * destruct args as [|a args']; [discriminate H |].
        destruct (HPM2.conv_pieces2 cnt d a) as [[ps1 cnt']|] eqn:EC; [| discriminate H]. cbv beta iota in H.
        destruct (HPM2.printf_pieces_loop2 f s3 args' cnt') as [[ps' r']|] eqn:ER; [| discriminate H].
        injection H as <- _.
        constructor; [constructor |]. apply Forall_app. split.
        -- exact (HPR.pp_conv2 _ _ _ _ _ (Forall_inv Ha) EC).
        -- exact (IH _ _ _ _ _ FS3 (Forall_inv_tail Ha) ER).
Qed.

Lemma hd_pieces_bl : forall fmt args ps r, Forall (fun c => 0 <= c < 256) fmt -> Forall HPR.pp_argok args ->
  HPM2.printf_pieces2 fmt args = Some (ps, r) -> GzWrite_m.byte_list (concat ps).
Proof.
  intros fmt args ps r Hf Ha H. apply HPR.pp_bl_concat. unfold HPM2.printf_pieces2 in H.
  exact (hd_loop2_bl _ _ _ _ _ _ Hf Ha H).
Qed.

 


Lemma hd_seq : forall {A Bt : Type} (m1 : GH -> SMZ A) (k : A -> GH -> SMZ Bt) (d : DS) (st : PState)
    (n1 j1 n2 j2 : Z) (own1 : list N) (R1 : A -> list N -> Prop) (own2 : A -> list N) (R2 : A -> Bt -> list N -> Prop)
    (Qc : A * DS -> PState -> machine_state -> Prop) (Q : Bt * DS -> PState -> machine_state -> Prop)
    (ms : machine_state),
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  HRF.gz_runL n1 j1 ZHooksD.G0 m1 own1 R1 ->
  (forall a kept, R1 a kept -> HRF.gz_runL n2 j2 ZHooksD.G0 (k a) (own2 a) (R2 a)) ->
  (forall a, HRF.gz_lfr ZHooksD.G0 (k a)) ->
  List.NoDup own1 -> incl own1 (map fst (DState.d_blocks d)) ->
  List.NoDup (map fst (DState.d_blocks d)) -> Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
  0 <= DState.d_alloc_n d -> DState.d_alloc_n d + n1 < 2^31 ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st Qc ms ->
  (forall a1 d1 st1 ms1, Qc (a1, d1) st1 ms1 ->
     (exists kept, R1 a1 kept /\ (forall b, In b kept -> In b own1 \/ DState.d_alloc_n d <= Z.of_N b)) ->
     GzKeepSeqP.gz_oldkeep d d1 ->
     DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + n1 ->
     SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
     implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k a1) d1) st1 Q ms1) ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => k a hk)) d)
    st Q ms.
Proof.
  intros A Bt m1 k d st n1 j1 n2 j2 own1 R1 own2 R2 Qc Q ms SW RL1 RL2 LF2 NDO INC ND LT T0 TB CALL CONT.
  destruct (RL1 (ZHooksS.gs0 d) SW) as (ar & gr & esr & E1 & L1 & _ & _ & EV1 & T1e & N1 & _ & _ & SWr & HRr).
  set (LV := fun (r0 : A) (d' : DS) => r0 = ar /\ DState.d_sched32 d' = DState.d_sched32 d
               /\ DState.d_cfg d' = DState.d_cfg d /\ DState.d_alloc_n d' = ZHooksS.gs_tick gr
               /\ DslZlibS.zt_sys (DState.d_t d') = ZHooksS.gs_sys gr
               /\ DslZlibS.zt_errno (DState.d_t d') = ZHooksS.gs_errno gr).
  eapply (GzLiftSeqP.gzl_seq raw_malloc raw_free psegsS A Bt ZHooksD.G0 m1 k d n1 j1 n2 j2 own1 R1 own2 R2 st
            (fun res s' ms' => (Qc res s' ms' /\ LV (fst res) (snd res)) /\ GzKeepSeqP.gz_oldkeep d (snd res)) Q ms
            SW RL1 RL2 LF2).
  - apply (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free psegsS A ZHooksD.G0 m1 n1 d own1 st
             (fun res s' ms' => Qc res s' ms' /\ LV (fst res) (snd res)) ms ar gr esr E1).
    + cbn [ZHooksS.gs_log ZHooksS.gs0] in L1. rewrite app_nil_r in L1. exact L1.
    + cbn [ZHooksS.gs_tick ZHooksS.gs0] in EV1. exact EV1.
    + exact N1.
    + exact NDO.
    + exact INC.
    + exact ND.
    + exact LT.
    + exact T0.
    + lia.
    + apply (GzLiftSeqP.gzl_implM_leaves psegsS A (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1) d st Qc LV);
        [exact CALL | exact (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free A ZHooksD.G0 m1 d ar gr E1)].
  - intros a1 d1 st1 ms1 [[HQ (Ea & Esch & Ecfg & Ealloc & Esys & Eerr)] OLDK]. cbn [fst snd] in *. subst a1.
    apply (CONT ar d1 st1 ms1 HQ).
    + exists (GzRunS.gz_kept own1 esr). split; [exact HRr |].
      intros b Hb. cbn [ZHooksS.gs_tick ZHooksS.gs0] in EV1.
      exact (HTL.gzerr_kept_fresh esr (DState.d_alloc_n d) own1 b T0 ltac:(lia) EV1 Hb).
    + exact OLDK.
    + exact Esch.
    + exact Ecfg.
    + rewrite Ealloc, T1e. unfold HRF.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia.
    + rewrite Esys. exact SWr.
Qed.

 
Lemma hd_zl_eqrun : forall {A : Type} (m m' : GH -> SMZ A) (d : DS) (st : PState) (Q : A * DS -> PState -> machine_state -> Prop)
    (ms : machine_state),
  m (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = m' (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m' d) st Q ms ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m d) st Q ms.
Proof.
  intros A m m' d st Q ms E H.
  rewrite (ZliftSKitP.zliftS_gs0 raw_malloc raw_free) in H |- *. rewrite E. exact H.
Qed.

 
Definition hd_vtail (pr : Z * gzst * list Z) : Z * gzst :=
  let '(_, g1, _) := pr in
  if gz_avail_in g1 =? 0 then (0, gz_set_next_in (GpBuf 0) g1) else
  let bs := gzv_inb g1 in
  let moved := firstn (Z.to_nat (gz_avail_in g1))
                 (skipn (Z.to_nat (match gz_next_in g1 with GpBuf k => k | GpAt _ => 0 end)) bs) in
  (if gz_size g1 <? gz_avail_in g1 then 1 else 0, gz_set_next_in (GpBuf 0) (gzv_set_inb (moved ++ skipn (length moved) bs) g1)).

 
Lemma hd_get136 : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsS m (p + 136) [c8 (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g))].
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc.
  rewrite HTL.gzc_split in Hc. apply rw_cells_app in Hc as [_ H2]. apply rw_cells_app in H2 as [H3 _].
  rewrite HTL.gzc_pre_size in H3. exact H3.
Qed.

 
Lemma hd_ro : forall x, 65536 <= x < AddrPS.seg1_lo -> Mem.ro_addr psegsS (Mem.wa x) = true.
Proof.
  intros x Hx. assert (S1 : AddrPS.seg1_lo < 2^64) by (apply Z.ltb_lt; vm_compute; reflexivity).
  unfold Mem.ro_addr, Mem.wa. rewrite unsigned_lit by lia.
  rewrite DPSImg.p_find_segment_1 by lia.
  match goal with |- context [if ?b then _ else _] =>
    replace b with true by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia) end.
  reflexivity.
Qed.

Lemma hd_fmt_keep : forall (m m' : mem) A bs, bytes_at psegsS m A bs -> mem_inv psegsS m -> mem_inv psegsS m' ->
  65536 <= A -> A + Z.of_nat (length bs) <= AddrPS.seg1_lo -> bytes_at psegsS m' A bs.
Proof.
  intros m m' A bs (H0 & H1 & H2) MI MI' HA HB. split; [lia|]. split; [lia|]. intros i Hi. rewrite <- (H2 i Hi).
  assert (RO : Mem.ro_addr psegsS (Mem.wa (A + Z.of_nat i)) = true) by (apply hd_ro; lia).
  rewrite (RoLitP.ro_mrd_romP m' _ MI' RO), (RoLitP.ro_mrd_romP m _ MI RO). reflexivity.
Qed.

 
Lemma hd_bytes_agree : forall (m m' : mem) A bs, bytes_at psegsS m A bs ->
  (forall a, A <= a < A + Z.of_nat (length bs) -> m' (wa a) = m (wa a)) -> bytes_at psegsS m' A bs.
Proof.
  intros m m' A bs (H0 & H1 & H2) E. split; [lia|]. split; [lia|]. intros i Hi. rewrite <- (H2 i Hi).
  unfold mrd. rewrite (E (A + Z.of_nat i)) by lia. reflexivity.
Qed.

Lemma hd_bkeep_mono : forall (d d' : DS) LBL (X X' : Z -> Prop), gz_bkeep d d' LBL X -> (forall a, X a -> X' a) ->
  gz_bkeep d d' LBL X'.
Proof.
  intros d d' LBL X X' BK HX x e Lx. destruct (BK x e Lx) as [L | K]; [left; exact L | right].
  intros k Hk Hid a Ha. exact (HX a (K k Hk Hid a Ha)).
Qed.

Section GzVprintfHead.
  Context {rc : runConstT}.
   
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop.
  Variable GZERROR_STACK_S : Z.
  #[local] Abbreviation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).
  #[local] Abbreviation STK := (GzVprintfS.GZVPRINTF_STACK_S GZERROR_STACK_S).
  #[local] Abbreviation whandle := (gz_whandle psegsS bmapS gz_defrep gz_infrep).

  

  Hypothesis RHB : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis SCF : GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp.
  Hypothesis SCB : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis RHH : GzCallP.GZ_RHEAP_HSTORE psegsS RHEAP.
  Hypothesis RXH : GzCallP.GZ_RAUXV_HSTORE psegsS RHEAP rauxv_okS.
  Hypothesis PRH : GzCallP.GZ_PRELRO_HSTORE psegsS RHEAP prelro0S.
  Hypothesis APX : GzCallP.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis RPX : GzCallP.GZ_RPRES_X psegsS rpresS.
  Hypothesis RPC : GzCallP.GZ_RPRES_CLIENT psegsS rpresS rclientS.
  Hypothesis RCA : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis TLC : GzCallP.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
  Hypothesis RHT : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis BMI : GzCallP.BMAP_IN bmapS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsS gz_infrep.
  Hypothesis RTR : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis RWK : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis RLS : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis RRS : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis RCB : GzCstoreP.GZ_RCLIENT_BLK rclientS.
  Hypothesis BMK : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis RND : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis PRR : GzCallP.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis RPB : GzCallP.GZ_RPRES_BLK psegsS rpresS.
  Hypothesis RCF : GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS.
  Hypothesis FPK : forall (st' : PState) (d d' : DS) (LB LBL LBL' : list block) (m' : mem) (p : Z) (gc g2 : gzst)
                     (X : Z -> Prop),
    RHEAP st' (LB ++ LBL') m' ->
    lbl_relS (DState.d_blocks d) LBL -> List.NoDup (map fst (DState.d_blocks d)) ->
    lbl_relS (DState.d_blocks d') LBL' -> List.NoDup (map fst (DState.d_blocks d')) ->
    (forall k, In k LBL -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a)) ->
    gz_bkeep d d' LBL X ->
    gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d) ->
    gz_self g2 = gz_self gc ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
    forall a, gzfp (Lof d' LBL') p g2 a -> gzfp (Lof d LBL) p gc a \/ X a \/ ~ gz_in_blks (LB ++ LBL) a.
  Hypothesis RHF : GzCallP.GZ_RHEAP_FRAME psegsS RHEAP.
  Hypothesis RPS : GzCallP.GZ_RPRES_STK psegsS rpresS.
  Hypothesis RXF : GzCallP.GZ_RAUXV_FRAME psegsS rauxv_okS.
  Hypothesis RHP : GzCallP.GZ_RHEAP_POS RHEAP.
  Hypothesis RHI : GZ_RHINV_FRAME psegsS gz_rhinv.
  Hypothesis GZ_RHEAP_SSP0 : GzRheapSsp.GZ_RHEAP_SSP RHEAP.

   
  Hypothesis HERR : @GzOpenS.gz_error_spec_s_stmtD rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    str_out RATPS prelro0S rclientS AddrPS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
  Hypothesis HINIT : @GzWriteDS.gz_init_stmtD rc psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS
    RATPS prelro0S gz_defrep gz_infrep.
  Hypothesis HZERO : @GzWriteDS.gz_zero_stmtD rc psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS
    RATPS prelro0S gz_defrep gz_infrep.
  Hypothesis HCOMP : GzWriteAtSc.zcomp_at5S_c psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS
    prelro0S rclientS gz_defrep gz_infrep GZCOMP_STACK_S GZCOMP_TICKS_S.

  

  Hypothesis RWD : GzWordLawS.GZ_RHEAP_WORD psegsS RHEAP.
  Hypothesis SWD : GzWordLawS.GZ_STATIC_WORD psegsS RHEAP rclientS.
  Hypothesis TSB : @GzCallP.GZ_TSYS_BELOW rc SYS_B RATPS.

   
  #[local] Abbreviation vcp := (@HTL.vac_callee_pre rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                                  prelro0S rclientS RHB SCF SCB RHH RXH PRH APX RPX RPC TLC RHT).
  #[local] Abbreviation kfr := (HTL.keep_frameP SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS RPC RCA).
  #[local] Abbreviation fnx := (@HTL.frame_not_xsys rc SYS_B RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                                  SCB).
  #[local] Abbreviation tcl := (HTL.tl_close SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS rclientS RTR
                                  RWK RLS RRS RCB BMK RND).
  #[local] Abbreviation twa := (HTL.tl_whandle_agree bmapS gz_defrep gz_infrep FDH FIH).
  #[local] Abbreviation esn := (@HTL.gz_error_call_seg_next rc SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp
                                  rauxv_okS str_out RATPS prelro0S rclientS gz_defrep gz_infrep GZERROR_STACK_S RPC RCA BMI
                                  LOOKUP HERR).
  #[local] Abbreviation cpf := (@GzDpostSeqP.gz_call_post_frame rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
                                  rauxv_okS RATPS prelro0S RHF RHB RPS RXF SCF SCB).
  #[local] Abbreviation cpsw := (@GzDpostSeqP.gz_call_post_seq_w rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
                                   rauxv_okS RATPS prelro0S RHH RHB RPX RXH SCF SCB APX RTR RWK).
  #[local] Abbreviation cpn := (@GzDpostSeqP.gz_call_pre_next rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
                                  rauxv_okS RATPS prelro0S rclientS PRR RPC TLC).
  #[local] Abbreviation kbl := (HTL.keep_blkP SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS APX RPB).

   
  Lemma hd_fp_below : forall st LB LBL (m : mem) L p g a,
    RHEAP st (LB ++ LBL) m -> gz_in_heap L g LBL -> blk_is L (gz_self g) p 248 -> gzfp L p g a -> 0 <= a < ATOP.
  Proof using RHB.
    intros st LB LBL m L p g a HR (ND & HIN & HID) (ks & Hks & HA & HN) [Ha | (b & k & Hb & Hbs & Hk & Ha)].
    - destruct (HIN (gz_self g) ltac:(change (gz_blks g) with (gz_self g :: gz_owned g); left; reflexivity))
        as (k' & Hk' & Hin).
      rewrite Hks in Hk'. injection Hk' as <-.
      destruct (RHB st (LB ++ LBL) m ks HR ltac:(apply in_or_app; right; exact Hin)) as (A0 & A1 & A2). lia.
    - destruct (HIN b Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
      destruct (RHB st (LB ++ LBL) m k HR ltac:(apply in_or_app; right; exact Hin)) as (A0 & A1 & A2). lia.
  Qed.

  Lemma hd_fp_blks : forall (LB LBL : list block) L p g a,
    gz_in_heap L g LBL -> blk_is L (gz_self g) p 248 -> gzfp L p g a -> gz_in_blks (LB ++ LBL) a.
  Proof using.
    intros LB LBL L p g a (ND & HIN & HID) (ks & Hks & HA & HN) [Ha | (b & k & Hb & Hbs & Hk & Ha)].
    - destruct (HIN (gz_self g) ltac:(change (gz_blks g) with (gz_self g :: gz_owned g); left; reflexivity))
        as (k' & Hk' & Hin).
      rewrite Hks in Hk'. injection Hk' as <-. exists ks. split; [apply in_or_app; right; exact Hin | lia].
    - destruct (HIN b Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
      exists k. split; [apply in_or_app; right; exact Hin | lia].
  Qed.

   
  Lemma hd_errx_fp : forall L p g LBL a, gz_in_heap L g LBL -> GzOpenS.gz_error_x L p g a -> gzfp L p g a.
  Proof using.
    intros L p g LBL a IH [H | [H | (b & Hf & (b' & k' & Hb' & Lk' & Hk'))]]; [left; lia | left; lia |].
    destruct Hb' as [Eb | []]. subst b'.
    assert (Hown : In b (gz_owned g)).
    { unfold gz_msg_freed in Hf. destruct (gz_msg g) as [|b0 sm0] eqn:Em; [discriminate Hf|].
      destruct (gz_err g =? Z_MEM_ERROR); [discriminate Hf|]. injection Hf as <-.
      exact (in_owned_msg g b0 sm0 Em). }
    right. exists b, k'. split; [change (gz_blks g) with (gz_self g :: gz_owned g); right; exact Hown |].
    split; [| split; [exact Lk' | exact Hk']].
    intros Es. pose proof IH as (NDh & _). apply NoDup_ListNoDup in NDh.
    change (gz_blks g) with (gz_self g :: gz_owned g) in NDh.
    apply NoDup_cons_iff in NDh as [NI _]. apply NI. rewrite <- Es. exact Hown.
  Qed.

   
  Lemma hd_ahandle_agree : forall (m m' : mem) (d : DS) LBL p g,
    gz_ahandle psegsS bmapS gz_defrep gz_infrep gz_rhinv m d LBL p g -> wmono psegsS m m' ->
    (forall a, gzfp (Lof d LBL) p g a -> m' (wa a) = m (wa a)) ->
    gz_ahandle psegsS bmapS gz_defrep gz_infrep gz_rhinv m' d LBL p g.
  Proof using FDH FIH RHI.
    intros m m' d LBL p g ((REP & RD & WR) & IH) WM HA. split; [| exact IH].
    split; [exact (gzrep_agree psegsS gz_defrep gz_infrep m m' _ _ p g FDH FIH REP WM (fun _ _ => eq_refl) HA) |].
    split.
    - intros E. exact (RHI m m' _ _ p g (RD E) WM (fun _ _ => eq_refl) HA).
    - intros E. destruct (WR E) as [H0 Hw]. split; [exact H0 |].
      apply (HTL.tl_whinv_agree m m' _ p g Hw WM). intros a Ha. apply HA. left. exact Ha.
  Qed.

   
  Lemma hd_cpre_ticks : forall D T T' (m : mem) st d LB LBL ra sp tp fc lo B,
    cpre D T m st d LB LBL ra sp tp fc lo B -> T' <= T -> cpre D T' m st d LB LBL ra sp tp fc lo B.
  Proof using.
    intros D T T' m st d LB LBL ra sp tp fc lo B [Hd (HTP & HSP & HRA & HFR & HB & HPR & HLOC & HSCH & HAN & HANT & HCFG
      & HIDS)] HT.
    refine (conj Hd (conj HTP (conj HSP (conj HRA (conj HFR (conj HB (conj HPR (conj HLOC (conj HSCH (conj HAN
             (conj _ (conj HCFG HIDS)))))))))))). lia.
  Qed.

  

  Lemma hd_fp_blk_pre : forall (LB LBL : list block) L p g x,
    gz_in_heap L g LBL -> blk_is L (gz_self g) p 248 -> gzfp L p g x ->
    exists k, In k (LB ++ LBL) /\ blk_addr k <= x < blk_addr k + blk_size k
              /\ (forall z, blk_addr k <= z <= x -> gzfp L p g z).
  Proof using.
    intros LB LBL L p g x (ND & HIN & HID) (ks & Hks & HA & HN) [Ha | (b & k & Hb & Hbs & Hk & Ha)].
    - destruct (HIN (gz_self g) ltac:(change (gz_blks g) with (gz_self g :: gz_owned g); left; reflexivity))
        as (k' & Hk' & Hin).
      rewrite Hks in Hk'. injection Hk' as <-. exists ks.
      split; [apply in_or_app; right; exact Hin |]. split; [lia |].
      intros z Hz. left. lia.
    - destruct (HIN b Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
      exists k. split; [apply in_or_app; right; exact Hin |]. split; [exact Ha |].
      intros z Hz. right. exists b, k. split; [exact Hb |]. split; [exact Hbs |]. split; [exact Hk | lia].
  Qed.

   
  Lemma hd_nodup_id : forall (l : list block) (k k' : block), List.NoDup (map blk_id l) -> In k l -> In k' l ->
    blk_id k = blk_id k' -> k = k'.
  Proof using.
    induction l as [|a l IH]; intros k k' ND Hk Hk' E; [destruct Hk |].
    cbn [map] in ND. apply List.NoDup_cons_iff in ND as [NI ND].
    destruct Hk as [<- | Hk]; destruct Hk' as [<- | Hk'].
    - reflexivity.
    - exfalso. apply NI. rewrite E. apply in_map. exact Hk'.
    - exfalso. apply NI. rewrite <- E. apply in_map. exact Hk.
    - exact (IH k k' ND Hk Hk' E).
  Qed.

   
  Lemma hd_args_ok : forall (m : mem) L p g LBs (sp tp : word) slots args,
    GzVprintfS.args_vp psegsS SYS_B sched_fp rclientS m L p g LBs sp tp slots args -> Forall HPR.pp_argok args.
  Proof using.
    intros m L p g LBs sp tp slots args. revert slots.
    induction args as [|a args IH]; intros slots H; [constructor |].
     
    destruct slots as [|w slots]; [destruct H |]. destruct H as (Ha & Hr). constructor; [| exact (IH slots Hr)].
    unfold GzVprintfS.arg_vp in Ha. destruct a as [s|i|u|dd|i|u]; cbn [HPR.pp_argok]; try exact I.
    destruct Ha as (slack & _ & Hf & _). unfold GzWrite_m.byte_list.
    eapply Forall_impl; [| exact Hf]. intros c Hc. cbv beta in Hc. lia.
  Qed.

   
  Lemma hd_stk48 : forall D T (m : mem) st d LB LBL ra sp tp fc lo B, 48 <= D ->
    cpre D T m st d LB LBL ra sp tp fc lo B ->
    0 <= lo /\ lo + 48 <= bv_unsigned sp /\ ATOP <= lo /\ bv_unsigned sp <= 2^47 /\ bv_unsigned sp mod 16 = 0.
  Proof using.
    intros D T m st d LB LBL ra sp tp fc lo B HD
      ((_ & _ & _ & _ & HSPB & (_ & _ & HLOD & _ & _ & _) & _ & _ & HATOP & _) & (_ & HSP16 & _ & _ & HB47 & _)).
    pose proof (@ATOP_lo rc) as HAL. lia.
  Qed.

  Lemma hd_stk_ge : 48 <= STK /\ 48 + GZERROR_STACK_S <= STK /\ 48 + GZCOMP_STACK_S <= STK
                    /\ 48 + GzWriteDS.GZINIT_DEPTH_P <= STK /\ 48 + GzWriteDS.GZZERO_DEPTH_P <= STK.
  Proof using.
    assert (V : GzVacateS.GZVACATE_STACK_S = 20496 /\ GZCOMP_STACK_S = 20480 /\ GzWriteDS.GZINIT_DEPTH_P = 16400
                /\ GzWriteDS.GZZERO_DEPTH_P = 16640) by (repeat split; vm_compute; reflexivity).
    unfold GzVprintfS.GZVPRINTF_STACK_S. lia.
  Qed.

  

  Definition hd_inv (ra sp tp s0 s1 s2 s3 s4 : word) (m : mem) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
      (lo B T : Z) (mk : mem) (sk : PState) (dk : DS) (LBLk : list block) (gk : gzst) (fck : bv 32) : Prop :=
    rw_cells psegsS mk (bv_unsigned sp - 48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk psegsS mk lo (bv_unsigned sp - 48)
    /\ whandle mk dk LBLk p gk
    /\ cpost sp tp LB LBL (fun a => gzfp (Lof d LBL) p g a \/ gzfp (Lof dk LBLk) p gk a) lo m sk dk mk LBLk fck B
    /\ gz_bkeep d dk LBL (fun a => gzfp (Lof d LBL) p g a \/ gzfp (Lof dk LBLk) p gk a)
    /\ gz_lkeep bmapS d dk LBL LBLk
    /\ (forall a, gzfp (Lof dk LBLk) p gk a -> gzfp (Lof d LBL) p g a \/ ~ rclientS (LB ++ LBL) (bv_unsigned sp) a)
    /\ DState.d_alloc_n d <= DState.d_alloc_n dk
    /\ DState.d_sched32 dk = DState.d_sched32 d /\ DState.d_cfg dk = DState.d_cfg d
    /\ cpre STK T mk sk dk LB LBLk ra sp tp fck lo B.

  

  Lemma hd_step : forall (ra sp tp s0 s1 s2 s3 s4 : word) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (p : Z) (g : gzst) (lo B : Z) (fc : bv 32) (T1 T2 : Z) (m1 : mem) (st1 : PState) (d1 : DS) (LBL1 : list block)
      (g1 : gzst) (fc1 : bv 32) (Wc : Z -> Prop) (m2' m2 : mem) (st2 : PState) (d2 : DS) (LBL2 : list block)
      (g2 : gzst) (fc2 : bv 32),
    cpre STK GzVprintfS.GZVPRINTF_TICKS_S m st d LB LBL ra sp tp fc lo B ->
    hd_inv ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T1 m1 st1 d1 LBL1 g1 fc1 ->
    cpost (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBL1 Wc lo m1 st2 d2 m2' LBL2 fc2 B ->
    gz_bkeep d1 d2 LBL1 Wc -> gz_lkeep bmapS d1 d2 LBL1 LBL2 -> GzKeepSeqP.gz_oldkeep d1 d2 ->
    (forall a, Wc a -> gzfp (Lof d1 LBL1) p g1 a) ->
    (forall x : word, ~ (bv_unsigned sp - 48 <= bv_unsigned x < bv_unsigned sp) ->
       ~ (gzfp (Lof d1 LBL1) p g1 (bv_unsigned x) /\ gz_in_blks (LB ++ LBL2) (bv_unsigned x)) -> m2 x = m2' x) ->
    wmono psegsS m2' m2 -> mem_inv psegsS m2 ->
    rw_cells psegsS m2 (bv_unsigned sp - 48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk psegsS m2 lo (bv_unsigned sp - 48) ->
    whandle m2 d2 LBL2 p g2 ->
    gz_self g2 = gz_self g1 ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b) ->
    DState.d_sched32 d2 = DState.d_sched32 d1 -> DState.d_cfg d2 = DState.d_cfg d1 ->
    DState.d_alloc_n d1 <= DState.d_alloc_n d2 -> DState.d_alloc_n d2 + T2 < 2^31 ->
    hd_inv ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T2 m2 st2 d2 LBL2 g2 fc2.
  Proof using RHB SCF SCB RHH RXH APX RPX RPC TLC RHT RTR RWK RLS RRS RCB BMK RND PRR RCF FPK.
    intros ra sp tp s0 s1 s2 s3 s4 m st d LB LBL p g lo B fc T1 T2 m1 st1 d1 LBL1 g1 fc1 Wc m2' m2 st2 d2 LBL2 g2 fc2
      CPRE0 INV CPc BKc LKc OKc WX MU2 WM2 MI2 FR2 ST2 WH2 SF2 FRESH SCH CFG AL12 TB.
    destruct INV as (FR1 & ST1 & WH1 & CP1 & BK1 & LK1 & ED1 & AL1 & SC1 & CF1 & CPRE1).
    pose proof CPRE0 as ((_ & LR0 & _) & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (IDS0 & _))).
    pose proof CPRE1 as ((HR1 & HL1 & HND1 & _) & (HTPE1 & _ & HRA1 & _ & _ & _ & _ & _ & _ & _ & _ & HIDS1)).
    destruct hd_stk_ge as (D48 & _).
    destruct (hd_stk48 _ _ _ _ _ _ _ _ _ _ _ _ _ D48 CPRE1) as (LO0 & LO48 & LOA & SPB & SP16).
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) = bv_unsigned sp - 48)
      by (rewrite unsigned_lit; [reflexivity | lia]).
    pose proof WH1 as (_ & REP1 & _ & _ & IH1).
    assert (SELF1 : blk_is (Lof d1 LBL1) (gz_self g1) p 248) by (destruct REP1 as (pa & ma & ia & oa & nx & st0 & jk
      & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & HS & _); exact HS).
    pose proof WH2 as (_ & REP2 & _ & _ & IH2).
    assert (SELF2 : blk_is (Lof d2 LBL2) (gz_self g2) p 248) by (destruct REP2 as (pa & ma & ia & oa & nx & st0 & jk
      & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & HS & _); exact HS).
     
    assert (CPs : cpost sp tp LB LBL1 (gzfp (Lof d1 LBL1) p g1) lo m1 st2 d2 m2 LBL2 fc2 B).
    { apply (cpsw STK T1 m1 st1 d1 LB LBL1 ra sp (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc1 fc2 lo B m1 m2' m2 Wc
               (gzfp (Lof d1 LBL1) p g1) st2 d2 LBL2 CPRE1).
      - rewrite USP. lia.
      - intros x _ _. reflexivity.
      - apply wmono_refl.
      - exact CPc.
      - intros x Hx HX. rewrite USP in Hx. exact (MU2 x Hx HX).
      - exact WM2.
      - exact MI2.
      - rewrite USP. pose proof (stk_of_rw_cells psegsS m2 _ _ FR2) as STF. cbn [cells_size csize Nat.add] in STF.
        replace (bv_unsigned sp - 48 + Z.of_nat 48) with (bv_unsigned sp) in STF by lia. exact STF.
      - exact WX. }
    pose proof CPs as ((_ & _ & _ & HRs & LRs & _ & _ & _ & _ & KPs) & _ & NDs & _).
    pose proof CP1 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & KP1) & _).
    assert (BKs : gz_bkeep d1 d2 LBL1 (gzfp (Lof d1 LBL1) p g1)) by exact (hd_bkeep_mono _ _ _ _ _ BKc WX).
    destruct (tcl sp tp LB LBL LBL1 LBL2 lo B p m m1 m2 st1 st2 d d1 d2 fc1 fc2 g g1 g2 (gzfp (Lof d1 LBL1) p g1)
                CP1 BK1 LK1 ED1 AL1 IDS0 LR0 CPs BKs LKc OKc (fun a H => or_introl H)) as (CPf & BKf & LKf).
     
    assert (ED2 : forall a, gzfp (Lof d2 LBL2) p g2 a -> gzfp (Lof d LBL) p g a
                            \/ ~ rclientS (LB ++ LBL) (bv_unsigned sp) a).
    { intros a Ha2.
      destruct (FPK st2 d1 d2 LB LBL1 LBL2 m2 p g1 g2 (gzfp (Lof d1 LBL1) p g1) HRs HL1 HND1 LRs NDs KPs BKs HIDS1 SF2
                  FRESH a Ha2) as [H | [H | H]].
      - exact (ED1 a H).
      - exact (ED1 a H).
      - destruct (HTL.tl_in_blks_dec (LB ++ LBL) a) as [IB | NIB].
        + destruct IB as (k & Hk & Hak). apply in_app_or in Hk. destruct Hk as [HkB | HkL].
          * exfalso. apply H. exists k. split; [apply in_or_app; left; exact HkB | exact Hak].
          * destruct (KP1 k HkL) as [Hk1 | Hall].
            -- exfalso. apply H. exists k. split; [apply in_or_app; right; exact Hk1 | exact Hak].
            -- destruct (Hall a Hak) as [HE | HC]; [left; exact HE | exact (ED1 a HC)].
        + right. intros HCL.
          pose proof (hd_fp_below st2 LB LBL2 m2 _ p g2 a HRs IH2 SELF2 Ha2) as AB.
          apply (RCF st2 (LB ++ LBL) (LB ++ LBL2) m2 (bv_unsigned sp) a HRs); [| exact NIB | lia | exact HCL].
          exact (hd_fp_blks LB LBL2 _ p g2 a IH2 SELF2 Ha2). }
     
    assert (XL : forall a, gzfp (Lof d1 LBL1) p g1 a -> gz_in_blks (LB ++ LBL1) a)
      by (intros a Ha; exact (hd_fp_blks LB LBL1 _ p g1 a IH1 SELF1 Ha)).
    assert (TLX : forall i, 0 <= i < 8 -> ~ gzfp (Lof d1 LBL1) p g1 (bv_unsigned tp - 48 + i)).
    { intros i Hi HX. apply (RHT st1 (LB ++ LBL1) m1 _ HR1 (XL _ HX)). rewrite <- HTPE1. lia. }
    assert (CPRE2 : cpre STK T2 m2 st2 d2 LB LBL2 ra sp tp fc2 lo B).
    { apply (cpn STK T1 STK T2 m1 st1 d1 LB LBL1 ra ra sp tp fc1 lo B (gzfp (Lof d1 LBL1) p g1) st2 d2 m2 LBL2 fc2
               CPRE1 CPs XL TLX); [lia | exact HRA1 | exact SCH | exact CFG | exact AL12 | exact TB]. }
    split; [exact FR2 |]. split; [exact ST2 |]. split; [exact WH2 |]. split; [exact CPf |]. split; [exact BKf |].
    split; [exact LKf |]. split; [exact ED2 |]. split; [lia |]. split; [rewrite SCH; exact SC1 |].
    split; [rewrite CFG; exact CF1 | exact CPRE2].
  Qed.

  #[local] Abbreviation PRE := (@gzv_pre rc SYS_B RHEAP lbl_relS bmapS sched_rep sched_fp rauxv_okS str_out RATPS
                                  prelro0S rclientS gz_defrep gz_infrep gz_rhinv GZERROR_STACK_S).
  #[local] Abbreviation MID := (@gzv_mid rc SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS
                                  prelro0S rclientS gz_defrep gz_infrep GZERROR_STACK_S).
  #[local] Abbreviation POST := (GzVprintfS.gzv_post psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS
                                   gz_defrep gz_infrep gz_rhinv).
  #[local] Abbreviation ZL m := (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m).
  #[local] Abbreviation T1 := (GzVacateS.GZVACATE_TICKS_S + GzOpenS.GZERROR_TICKS).

   
  Lemma hd_mid : forall (ra sp tp s0 s1 s2 s3 s4 a0 a1 a2 : word) (fc : bv 32) (m : mem) (st : PState) (d : DS)
      (LB LBL : list block) (p : Z) (g : gzst) (lo B A VA : Z) (fmt : list Z) (slots : list word)
      (args : list Printf_model.parg) (ps : list (list Z)) (r : Z) (canary : word) (T : Z) (m1 : mem) (st1 : PState)
      (d1 : DS) (LBL1 : list block) (g1 : gzst) (fc1 : bv 32),
    PRE ra sp tp a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps r canary ->
    hd_inv ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T m1 st1 d1 LBL1 g1 fc1 ->
    T1 <= T -> gz_size g1 <> 0 -> gz_pos g1 + gz_skip g1 + gz_have g1 + r <= GZ_OFF_MAX ->
    MID ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B A VA fmt slots args r canary T1 m1 st1 d1 LBL1 g1 fc1.
  Proof using RHB SCB RPC RCA RND GZ_RHEAP_SSP0 RWD SWD TSB.
    intros ra sp tp s0 s1 s2 s3 s4 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps r canary T m1 st1 d1
      LBL1 g1 fc1 PRE0 INV HT SZ PB.
    destruct PRE0 as (Ha0 & Hp & Ha1 & Ha2 & AH & CPRE0 & FMT & FMTB & PASS & A64 & AST & AROM & AFP & VAA & VSP & VA64
                      & VAX & ARGS & PP & POSB & STAR & NOG & CAN & SOUT).
    destruct INV as (FR & ST & WH & CP & BK & LK & ED & AL & SC & CF & CPk).
    pose proof CP as ((MI1 & _ & _ & HR1 & _ & RP & _ & _ & _ & KP) & _).
    pose proof CPRE0 as ((HR0 & _ & _ & _ & _ & (_ & _ & _ & HMI0 & _ & _) & _) & (HTPE0 & _)).
    destruct hd_stk_ge as (D48 & _).
    destruct (hd_stk48 _ _ _ _ _ _ _ _ _ _ _ _ _ D48 CPRE0) as (LO0 & LO48 & LOA & SPB & SP16).
    pose proof AH as ((REP0 & _ & _) & IH0).
    assert (SELF0 : blk_is (Lof d LBL) (gz_self g) p 248) by (destruct REP0 as (pa & ma & ia & oa & nx & st0 & jk
      & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & HS & _); exact HS).
    pose proof WH as (_ & REP1 & _ & _ & IH1).
    assert (SELF1 : blk_is (Lof d1 LBL1) (gz_self g1) p 248) by (destruct REP1 as (pa & ma & ia & oa & nx & st0 & jk
      & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & HS & _); exact HS).
    assert (FPB : forall a, gzfp (Lof d LBL) p g a \/ gzfp (Lof d1 LBL1) p g1 a -> 0 <= a < ATOP).
    { intros a [H | H]; [exact (hd_fp_below st LB LBL m _ p g a HR0 IH0 SELF0 H)
                        | exact (hd_fp_below st1 LB LBL1 m1 _ p g1 a HR1 IH1 SELF1 H)]. }
    assert (KEEP : forall a, 0 <= a < 2^64 -> rclientS (LB ++ LBL) (bv_unsigned sp) a ->
                     ~ gz_xsys SYS_B sched_fp tp a -> ~ (gzfp (Lof d LBL) p g a \/ gzfp (Lof d1 LBL1) p g1 a) ->
                     m1 (wa a) = m (wa a)).
    { intros a HA HC HX HN. apply (RPC (LB ++ LBL) (bv_unsigned sp) _ m m1 a RP HA HC).
      intros [H | H]; [exact (HN H) | exact (HX H)]. }
    unfold gzv_mid. cbv zeta.
    split; [exact FR |]. split; [exact ST |]. split; [exact WH |]. split; [exact SZ |]. split; [exact CP |].
    split; [exact BK |]. split; [exact LK |]. split; [exact SC |]. split; [exact CF |].
    split; [exact (hd_cpre_ticks _ _ _ _ _ _ _ _ _ _ _ _ _ _ CPk HT) |].
    split.
    { apply (hd_fmt_keep m m1 A _ FMT HMI0 MI1 A64). unfold F_fmt_fp_lib.zb. rewrite length_map.
      unfold F_printf_iface.STATIC_SPLIT, Prelim.zlength in AST. lia. }
    split.
    { unfold F_pop_arg.va_area in *. apply (hd_bytes_agree m m1 VA _ VAA). intros a Ha. rewrite u64s_length in Ha.
      pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
      apply KEEP; [unfold Prelim.zlength in VA64; lia | apply RCA; lia | apply VAX; unfold Prelim.zlength; lia |].
      intros HX. pose proof (FPB a HX). lia. }
    split.
    { apply (@GzVprintfArgsP.gpa_args_step rc SYS_B sched_fp rclientS m m1 (Lof d LBL) (Lof d1 LBL1) p g g1 (LB ++ LBL)
               sp tp slots args); [| | exact ARGS].
      -  
        intros z HZ HC HX HN. split.
        + apply KEEP; [exact HZ | exact HC | exact HX |].
          intros [H | H]; [exact (HN H) |]. destruct (ED z H) as [HE | HN']; [exact (HN HE) | exact (HN' HC)].
        + intros H. destruct (ED z H) as [HE | HN']; [exact (HN HE) | exact (HN' HC)].
      -  
        intros y x Y0 HCy HXy HNy HNx HYR Hyx X47 RDx.
        assert (XW : y - y mod 8 <= x < y - y mod 8 + 8) by (pose proof (Z.mod_pos_bound y 8 ltac:(lia)); lia).
        destruct HYR as [YLT | YGE].
        + destruct (HTL.tl_in_blks_dec (LB ++ LBL) y) as [(k & Hk & Hyk) | NIB].
          *  
            assert (Hk1 : In k (LB ++ LBL1)).
            { apply in_app_or in Hk. destruct Hk as [HkB | HkL]; [apply in_or_app; left; exact HkB |].
              destruct (KP k HkL) as [Hk1 | Hall]; [apply in_or_app; right; exact Hk1 |].
              exfalso. destruct (Hall y Hyk) as [HE | HC'];
                [exact (HNy HE) | destruct (ED y HC') as [HE | HN']; [exact (HNy HE) | exact (HN' HCy)]]. }
            destruct (RWD st1 (LB ++ LBL1) m1 k y x HR1 Hk1 Hyk XW) as (RDX & OTH).
            split; [exact RDX |].
            intros HF1. destruct (hd_fp_blk_pre LB LBL1 _ p g1 x IH1 SELF1 HF1) as (k' & Hk' & Hxk' & WHOLE).
            apply (OTH k' Hk'); [| exact Hxk']. intros EID.
            pose proof (hd_nodup_id _ k' k (RND st1 _ m1 HR1) Hk' Hk1 EID) as EK. subst k'.
            assert (HFy : gzfp (Lof d1 LBL1) p g1 y) by (apply WHOLE; lia).
            destruct (ED y HFy) as [HE | HN']; [exact (HNy HE) | exact (HN' HCy)].
          *  
            destruct (SWD st1 (LB ++ LBL1) (LB ++ LBL) m1 (bv_unsigned sp) y x HR1 ltac:(lia) HCy YLT NIB XW)
              as (RDX & NOB).
            split; [exact RDX |].
            intros HF1. apply NOB. exact (hd_fp_blks LB LBL1 _ p g1 x IH1 SELF1 HF1).
        +  
          assert (XC : rclientS (LB ++ LBL) (bv_unsigned sp) x) by (apply RCA; lia).
          assert (XX : ~ gz_xsys SYS_B sched_fp tp x).
          { rewrite HTPE0. intros [H | [H | H]].
            - pose proof (TSB x (or_introl H)). lia.
            - pose proof (TSB x (or_intror H)). lia.
            - pose proof (SCB x H). lia. }
          assert (XF : ~ (gzfp (Lof d LBL) p g x \/ gzfp (Lof d1 LBL1) p g1 x)) by (intros H; pose proof (FPB x H); lia).
          pose proof (KEEP x ltac:(lia) XC XX XF) as E.
          split.
          * destruct RDx as (b & Hb). exists b. unfold mrd in *. rewrite E. exact Hb.
          * intros H. exact (XF (or_intror H)). }
    split; [exact (GZ_RHEAP_SSP0 _ _ _ HR1) |].
    split; [exact PB |]. split; [exact ED | exact AL].
  Qed.

   
  Lemma hd_pblk : forall st LB LBL (m : mem) d p g, RHEAP st (LB ++ LBL) m -> whandle m d LBL p g ->
    0 <= p /\ p + 248 <= ATOP.
  Proof using RHB.
    intros st LB LBL m d p g HR (_ & REP & _ & _ & IH).
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & (ks & Hks & HA & HN) & _).
    destruct IH as (ND & HIN & HID).
    destruct (HIN (gz_self g) ltac:(change (gz_blks g) with (gz_self g :: gz_owned g); left; reflexivity))
      as (k' & Hk' & Hin).
    rewrite Hks in Hk'. injection Hk' as <-.
    destruct (RHB st (LB ++ LBL) m ks HR ltac:(apply in_or_app; right; exact Hin)) as (A0 & A1 & A2). lia.
  Qed.

  

  Lemma hd_ret_err : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m : mem) (d : DS)
      (LB LBL : list block) (p : Z) (g : gzst) (lo B T : Z) (mk : mem) (sk : PState) (dk : DS) (LBLk : list block)
      (gk : gzst) (fck : bv 32) (rax t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 t3 t4 t5 t6 : word)
      (Fk : bvmap 5 word),
    hd_inv ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T mk sk dk LBLk gk fck -> 0 < p -> bv_unsigned x0 = p ->
    implM psegsS (ZL (fun _ => ZIface.sret (gz_err gk, gk)) dk) sk
      (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
      (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6)
          Fk (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x188)) fck None mk (seg_rom psegsS)).
  Proof using RHB.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d LB LBL p g lo B T mk sk dk LBLk gk fck rax t0 t1 t2
      x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 t3 t4 t5 t6 Fk INV Hp Hx0.
    destruct INV as (FR & ST & WH & CP & BK & LK & ED & AL & SC & CF & CPk).
    apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsS _ ZHooksD.G0 _ dk sk _ _)). apply implM_ret.
    pose proof CP as ((MI & _ & _ & HR & _) & _).
    pose proof WH as WH'. destruct WH' as (_ & REP & _ & _ & _).
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & Hself & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg & _).
    destruct (hd_pblk sk LB LBLk mk dk p gk HR WH) as (P0 & P248).
    destruct hd_stk_ge as (D48 & _).
    destruct (hd_stk48 _ _ _ _ _ _ _ _ _ _ _ _ _ D48 CPk) as (LO0 & LO48 & LOA & SPB & SP16).
    pose proof (@ATOP_hi rc) as HAT. unfold ATOP_MAX in HAT.
    assert (ER : gz_s32 (gz_err gk))
      by (destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HE & _); exact HE).
    apply (GzVprintfWalkP.gzv_ret_err_machine rax sp gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6 ra s0 s1 s2 s3 s4 Fk fck mk p gk pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
             zr1 zr2 lo);
      [exact Hx0 | exact Hp | lia | exact Hc | exact LP1 | exact LP2 | exact LZ1 | exact LZ2 | exact ER | exact FR
      | exact ST | exact LO0 | exact LO48 | exact SPB | left; lia | exact MI |].
    intros STKf. unfold GzVprintfS.gzv_post.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, Fk, fck, mk, LBLk.
    split; [reflexivity |]. split; [exact CP |]. split; [exact BK |]. split; [exact LK |].
    exact (HTL.tl_ahandle bmapS gz_defrep gz_infrep gz_rhinv mk dk LBLk p gk WH).
  Qed.

  Lemma hd_epi : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m : mem) (d : DS)
      (LB LBL : list block) (p : Z) (g : gzst) (lo B T : Z) (mk : mem) (sk : PState) (dk : DS) (LBLk : list block)
      (gk : gzst) (fck : bv 32) (rax t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 t3 t4 t5 t6 : word)
      (Fk : bvmap 5 word),
    hd_inv ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T mk sk dk LBLk gk fck ->
    bv_unsigned a0 = gz_err gk mod 2^64 ->
    implM psegsS (ZL (fun _ => ZIface.sret (gz_err gk, gk)) dk) sk
      (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
      (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6)
          Fk (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x18c)) fck None mk (seg_rom psegsS)).
  Proof using.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d LB LBL p g lo B T mk sk dk LBLk gk fck rax t0 t1 t2
      x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 t3 t4 t5 t6 Fk INV Ha0.
    destruct INV as (FR & ST & WH & CP & BK & LK & ED & AL & SC & CF & CPk).
    apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsS _ ZHooksD.G0 _ dk sk _ _)). apply implM_ret.
    pose proof CP as ((MI & _) & _).
    destruct hd_stk_ge as (D48 & _).
    destruct (hd_stk48 _ _ _ _ _ _ _ _ _ _ _ _ _ D48 CPk) as (LO0 & LO48 & LOA & SPB & SP16).
    assert (E0 : a0 = Z_to_bv 64 (gz_err gk)) by (apply bv_eq; rewrite Ha0, unsigned_lit_wrap; reflexivity).
    subst a0.
    apply (GzVprintfWalkP.gzv_epilogue_machine rax sp gp tp t0 t1 t2 x0 x1 (Z_to_bv 64 (gz_err gk)) a1 a2 a3 a4 a5 a6
             a7 x2 x3 x4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra s0 s1 s2 s3 s4 Fk fck mk lo);
      [exact FR | exact ST | exact LO0 | exact LO48 | exact SPB | exact MI |].
    intros STKf. unfold GzVprintfS.gzv_post.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, Fk, fck, mk, LBLk.
    split; [reflexivity |]. split; [exact CP |]. split; [exact BK |]. split; [exact LK |].
    exact (HTL.tl_ahandle bmapS gz_defrep gz_infrep gz_rhinv mk dk LBLk p gk WH).
  Qed.

   
  Definition hd_cont (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 : word) (m : mem) (d : DS)
      (LB LBL : list block) (p : Z) (g : gzst) (lo B A VA : Z) (fmt : list Z) (slots : list word)
      (args : list Printf_model.parg) (ps : list (list Z)) (r : Z) (canary : word) : Prop :=
    forall (rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 : word) (F1 : bvmap 5 word) (fc1 : bv 32) (m1 : mem)
           (st1 : PState) (d1 : DS) (LBL1 : list block) (g1 : gzst),
      MID ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B A VA fmt slots args r canary T1 m1 st1 d1 LBL1 g1 fc1 ->
      (gz_err g1 = 0 \/ gz_again g1 <> 0) ->
      (forall b s k, gz_in g1 = Some (b, s) -> Lof d1 LBL1 b = Some k -> gz_avail_in g1 <> 0 ->
         bv_unsigned w3 = gz_ptr_val (blk_addr k) (gz_next_in g1)) ->
      implM psegsS (ZL (fun hk => gzv_body hk g1 (concat ps) r) d1) st1
        (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (gzv_ms 0x104 rax sp gp tp u0 u1 u2 a0 a2 c0 c1 c2 c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
                F1 fc1 m1).

   
  Lemma hd_cells : forall (m : mem) d LBL p g, whandle m d LBL p g ->
    exists pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
      rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
      /\ length pad1 = 4%nat /\ length pad2 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat /\ gz_ranges g.
  Proof using.
    intros m d LBL p g (_ & REP & _).
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & _ & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg & _).
    exists pa, ma, ia, oa, nx, st0, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2. tauto.
  Qed.

   
  Lemma hd_at104 : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 : word) (fc : bv 32) (m : mem)
      (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst) (lo B A VA : Z) (fmt : list Z)
      (slots : list word) (args : list Printf_model.parg) (ps : list (list Z)) (r : Z) (canary : word)
      (T : Z) (m4 : mem) (st4 : PState) (d4 : DS) (LBL4 : list block) (g4 : gzst) (fc4 : bv 32)
      (rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 : word) (F4 : bvmap 5 word),
    PRE ra sp tp a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps r canary ->
    hd_cont ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 m d LB LBL p g lo B A VA fmt slots args ps r canary ->
    hd_inv ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T m4 st4 d4 LBL4 g4 fc4 ->
    T1 <= T -> gz_size g4 <> 0 -> gz_pos g4 + gz_skip g4 + gz_have g4 + r <= GZ_OFF_MAX ->
    (gz_err g4 = 0 \/ gz_again g4 <> 0) ->
    (forall b s k, gz_in g4 = Some (b, s) -> Lof d4 LBL4 b = Some k -> gz_avail_in g4 <> 0 ->
       bv_unsigned w3 = gz_ptr_val (blk_addr k) (gz_next_in g4)) ->
    implM psegsS (ZL (hd_k4 (concat ps) r (0, g4)) d4) st4
      (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
      (gzv_ms 0x104 rax sp gp tp u0 u1 u2 a0 a2 c0 c1 c2 c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
              F4 fc4 m4).
  Proof using RHB SCB RPC RCA RND GZ_RHEAP_SSP0 RWD SWD TSB.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps
      r canary T m4 st4 d4 LBL4 g4 fc4 rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 F4 PRE0 HC INV HT SZ PB
      HE W3.
    assert (EB : negb (gz_err g4 =? Z_OK) && (gz_again g4 =? 0) = false).
    { destruct HE as [E | E]; [rewrite E; reflexivity |]. apply andb_false_intro2. apply Z.eqb_neq. exact E. }
    unfold hd_k4. cbv beta iota. rewrite EB. change (0 =? 1) with false. rewrite andb_false_r. cbv iota.
    exact (HC rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 F4 fc4 m4 st4 d4 LBL4 g4
             (hd_mid ra sp tp s0 s1 s2 s3 s4 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps r canary T m4 st4 d4
                LBL4 g4 fc4 PRE0 INV HT SZ PB) HE W3).
  Qed.

  Lemma hd_atf8 : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 : word) (fc : bv 32) (m : mem)
      (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst) (lo B A VA : Z) (fmt : list Z)
      (slots : list word) (args : list Printf_model.parg) (ps : list (list Z)) (r : Z) (canary : word)
      (T : Z) (m4 : mem) (st4 : PState) (d4 : DS) (LBL4 : list block) (g4 : gzst) (fc4 : bv 32)
      (rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 : word) (F4 : bvmap 5 word),
    PRE ra sp tp a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps r canary ->
    hd_cont ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 m d LB LBL p g lo B A VA fmt slots args ps r canary ->
    hd_inv ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T m4 st4 d4 LBL4 g4 fc4 ->
    T1 <= T -> gz_size g4 <> 0 -> gz_pos g4 + gz_skip g4 + gz_have g4 + r <= GZ_OFF_MAX ->
    gz_err g4 <> 0 -> bv_unsigned c0 = gz_err g4 mod 2^64 -> bv_unsigned w4 = 1 ->
    (forall b s k, gz_in g4 = Some (b, s) -> Lof d4 LBL4 b = Some k -> gz_avail_in g4 <> 0 ->
       bv_unsigned w3 = gz_ptr_val (blk_addr k) (gz_next_in g4)) ->
    implM psegsS (ZL (hd_k4 (concat ps) r (0, g4)) d4) st4
      (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
      (gzv_ms 0xf8 rax sp gp tp u0 u1 u2 a0 a2 c0 c1 c2 c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
              F4 fc4 m4).
  Proof using RHB SCB RPC RCA RND GZ_RHEAP_SSP0 RWD SWD TSB.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps
      r canary T m4 st4 d4 LBL4 g4 fc4 rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 F4 PRE0 HC INV HT SZ PB
      HE0 Hc0 Hw4 W3.
    pose proof PRE0 as (Ha0 & Hp & _).
    pose proof INV as (_ & _ & WH & CP & _).
    pose proof CP as ((_ & _ & _ & HR & _) & _).
    destruct (hd_pblk _ _ _ _ _ _ _ HR WH) as (P0 & P248).
    pose proof (@ATOP_hi rc) as HAT. unfold ATOP_MAX in HAT.
    destruct (hd_cells _ _ _ _ _ WH) as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1
                                         & pad2 & zr1 & zr2 & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg).
    assert (AG : gz_s32 (gz_again g4))
      by (destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HA & _); exact HA).
    unfold gzv_ms.
    lazymatch goal with
    | |- implM _ ?c ?s ?Q ?ms =>
        apply (implM_evt psegsS c s Q (fun ms1 => implM psegsS c s Q ms1) ms); [| intros ms1 H1; exact H1]
    end.
    apply (GzVprintfWalkP.gzv_stall_test_machine rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 a0 a2 c0 c1 c2
             c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F4 fc4 m4 p g4 pa ma ia oa nx st0 jk hw ef rs fn
             ni no ao pad1 pad2 zr1 zr2);
      [exact Ha0 | exact Hp | lia | exact Hc | exact LP1 | exact LP2 | exact LZ1 | exact LZ2 | exact AG | right; exact Hw4
      | | |].
    - intros H0. rewrite Hw4 in H0. discriminate H0.
    - intros _ HA0 a1'.
      assert (EB : negb (gz_err g4 =? Z_OK) && (gz_again g4 =? 0) = true).
      { apply andb_true_intro. split; [apply negb_true_iff, Z.eqb_neq; exact HE0 | apply Z.eqb_eq; exact HA0]. }
      unfold hd_k4. cbv beta iota. rewrite EB.
      exact (hd_epi ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d LB LBL p g lo B T m4 st4 d4 LBL4 g4 fc4 rax u0
               u1 u2 a0 a2 c0 a1' c2 c3 c4 c5 c6 c7 a1 w3 w4 u3 u4 u5 u6 F4 INV Hc0).
    - intros _ HA1 a1'.
      exact (hd_at104 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots
               args ps r canary T m4 st4 d4 LBL4 g4 fc4 rax u0 u1 u2 c0 a1' c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 F4 PRE0 HC
               INV HT SZ PB (or_intror HA1) W3).
  Qed.

  Lemma hd_atf0 : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 : word) (fc : bv 32) (m : mem)
      (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst) (lo B A VA : Z) (fmt : list Z)
      (slots : list word) (args : list Printf_model.parg) (ps : list (list Z)) (r : Z) (canary : word)
      (T : Z) (m4 : mem) (st4 : PState) (d4 : DS) (LBL4 : list block) (g4 : gzst) (fc4 : bv 32)
      (rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 : word) (F4 : bvmap 5 word),
    PRE ra sp tp a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps r canary ->
    hd_cont ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 m d LB LBL p g lo B A VA fmt slots args ps r canary ->
    hd_inv ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T m4 st4 d4 LBL4 g4 fc4 ->
    T1 <= T -> gz_size g4 <> 0 -> gz_pos g4 + gz_skip g4 + gz_have g4 + r <= GZ_OFF_MAX -> bv_unsigned w4 = 1 ->
    (forall b s k, gz_in g4 = Some (b, s) -> Lof d4 LBL4 b = Some k -> gz_avail_in g4 <> 0 ->
       bv_unsigned w3 = gz_ptr_val (blk_addr k) (gz_next_in g4)) ->
    implM psegsS (ZL (hd_k4 (concat ps) r (0, g4)) d4) st4
      (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
      (gzv_ms 0xf0 rax sp gp tp u0 u1 u2 a0 a2 c0 c1 c2 c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
              F4 fc4 m4).
  Proof using RHB SCB RPC RCA RND GZ_RHEAP_SSP0 RWD SWD TSB.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps
      r canary T m4 st4 d4 LBL4 g4 fc4 rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 F4 PRE0 HC INV HT SZ PB
      Hw4 W3.
    pose proof PRE0 as (Ha0 & Hp & _).
    pose proof INV as (_ & _ & WH & CP & _).
    pose proof CP as ((_ & _ & _ & HR & _) & _).
    destruct (hd_pblk _ _ _ _ _ _ _ HR WH) as (P0 & P248).
    pose proof (@ATOP_hi rc) as HAT. unfold ATOP_MAX in HAT.
    destruct (hd_cells _ _ _ _ _ WH) as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1
                                         & pad2 & zr1 & zr2 & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg).
    assert (ER : gz_s32 (gz_err g4))
      by (destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HE & _); exact HE).
    unfold gzv_ms.
    lazymatch goal with
    | |- implM _ ?c ?s ?Q ?ms =>
        apply (implM_evt psegsS c s Q (fun ms1 => implM psegsS c s Q ms1) ms); [| intros ms1 H1; exact H1]
    end.
    apply (GzVprintfWalkP.gzv_err_test_machine rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 a0 a2 c0 c1 c2
             c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F4 fc4 m4 p g4 pa ma ia oa nx st0 jk hw ef rs fn
             ni no ao pad1 pad2 zr1 zr2);
      [exact Ha0 | exact Hp | lia | exact Hc | exact LP1 | exact LP2 | exact LZ1 | exact LZ2 | exact ER | |].
    - intros HE0 a0'.
      exact (hd_at104 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots
               args ps r canary T m4 st4 d4 LBL4 g4 fc4 rax u0 u1 u2 a0' c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 F4 PRE0 HC
               INV HT SZ PB (or_introl HE0) W3).
    - intros HE1 a0' Ha0'.
      exact (hd_atf8 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots
               args ps r canary T m4 st4 d4 LBL4 g4 fc4 rax u0 u1 u2 a0' c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 F4 PRE0 HC
               INV HT SZ PB HE1 Ha0' Hw4 W3).
  Qed.

  

  Definition hd_vq (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 : word) (m : mem) (d : DS)
      (LB LBL : list block) (p : Z) (g : gzst) (lo B : Z) (d3 : DS) (g3 : gzst)
      : (Z * gzst) * DS -> PState -> machine_state -> Prop :=
    fun res s' ms' => let '((v, g4), d4) := res in
      v = 0 /\ gz_avail_in g4 = 0 /\
      exists (m5 : mem) (LBL4 : list block) (fc4 : bv 32) (F4 : bvmap 5 word)
             (rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 : word),
        bv_unsigned w4 = 1
        /\ (forall T4, GzKeepSeqP.gz_oldkeep d3 d4 -> DState.d_sched32 d4 = DState.d_sched32 d3 ->
              DState.d_cfg d4 = DState.d_cfg d3 -> DState.d_alloc_n d3 <= DState.d_alloc_n d4 ->
              DState.d_alloc_n d4 + T4 < 2^31 -> gz_self g4 = gz_self g3 ->
              (forall b, In b (gz_blks g4) -> In b (gz_blks g3) \/ DState.d_alloc_n d3 <= Z.of_N b) ->
              hd_inv ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T4 m5 s' d4 LBL4 g4 fc4)
        /\ ((ms' = gzv_ms 0xf8 rax sp gp tp u0 u1 u2 a0 a2 c0 c1 c2 c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3 u4
                       u5 u6 F4 fc4 m5 /\ gz_err g4 <> 0 /\ bv_unsigned c0 = gz_err g4 mod 2^64)
            \/ (ms' = gzv_ms 0x104 rax sp gp tp u0 u1 u2 a0 a2 c0 c1 c2 c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3
                        u4 u5 u6 F4 fc4 m5 /\ gz_err g4 = 0)).

  Lemma hd_comp_call : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 : word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst) (lo B A VA : Z) (fmt : list Z)
      (slots : list word) (args : list Printf_model.parg) (ps : list (list Z)) (r : Z) (canary : word)
      (T : Z) (m3 : mem) (st3 : PState) (d3 : DS) (LBL3 : list block) (g3 : gzst) (fc3 : bv 32)
      (rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 : word) (F3 : bvmap 5 word) (q : Z),
    PRE ra sp tp a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps r canary ->
    hd_inv ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T m3 st3 d3 LBL3 g3 fc3 ->
    GZCOMP_TICKS_S <= T -> gz_size g3 <> 0 -> gz_next_in g3 = GpBuf q -> gz_size g3 < q + gz_avail_in g3 ->
    implM psegsS (ZL (fun hk => vacate_x hk g3) d3) st3
      (hd_vq ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 m d LB LBL p g lo B d3 g3)
      (gzv_ms 0x90 rax sp gp tp u0 u1 u2 a0 a2 c0 c1 c2 c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
              F3 fc3 m3).
  Proof using RHB SCF SCB RHH RXH PRH APX RPX RPC RCA TLC RHT BMI FDH FIH RTR RWK RLS RRS RCB BMK RND PRR RCF FPK RHP
    HCOMP.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps
      r canary T m3 st3 d3 LBL3 g3 fc3 rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 F3 q PRE0 INV HT SZ HNX
      NOROOM.
    pose proof PRE0 as (Ha0 & Hp & _ & _ & _ & CPRE0 & _).
    pose proof INV as (FR3 & ST3 & WH3 & CP3 & BK3 & LK3 & ED3 & AL3 & SC3 & CF3 & CPRE3).
    pose proof WH3 as (MD3 & REP3 & HV3 & (W3 & H136) & IH3).
    destruct REP3 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & Hself & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg & Hrest & Hbf & Hmd & Hap).
    pose proof CPRE3 as ((HR3 & HL3 & HND3 & _ & _ & (_ & _ & _ & HMI3 & _ & _) & _) & (HTPE3 & _ & HRA3 & _)).
    destruct hd_stk_ge as (D48 & _ & DC48 & _).
    destruct (hd_stk48 _ _ _ _ _ _ _ _ _ _ _ _ _ D48 CPRE3) as (LO0 & LO48 & LOA & SPB & SP16).
    destruct (hd_pblk st3 LB LBL3 m3 d3 p g3 HR3 WH3) as (P0 & P248).
    pose proof (@ATOP_hi rc) as HAT. unfold ATOP_MAX in HAT.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) = bv_unsigned sp - 48)
      by (rewrite unsigned_lit; [reflexivity | lia]).
    destruct (HPR.pr_wok_bounds g3 W3 SZ) as (NUL3 & BQ3 & AV3).
    assert (A0 : gz_avail_in g3 = 0).
    { destruct (Z.eq_dec (gz_avail_in g3) 0) as [E | E]; [exact E |].
      pose proof (BQ3 q HNX ltac:(lia)). lia. }
     
    destruct (H136 SZ) as (b & s & k & Hin & Hk & C136).
    pose proof Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hstrm).
    assert (HBU : gz_bufs g3 = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; exact SZ).
    destruct (Hbuf HBU) as [Hbi _]. unfold buf_ok in Hbi. rewrite Hin in Hbi.
    destruct Hbi as ((k' & Hk' & HAi & HNi) & _). rewrite Hk in Hk'. injection Hk' as <-.
    pose proof (BMI _ _ _ _ Hk) as HkL.
    pose proof (RHB st3 (LB ++ LBL3) m3 k HR3 ltac:(apply in_or_app; right; exact HkL)) as (KA0 & KA1 & KA2).
    pose proof (RHP st3 (LB ++ LBL3) m3 k HR3 ltac:(apply in_or_app; right; exact HkL)) as KPOS.
    destruct (HWW.gz_wokw_wokwc g3 W3) as [(HMw & W8 & W2w & _ & _ & _ & _ & _ & _ & S1) _].
    destruct (S1 SZ) as (HSW & (b0 & bs0 & Hin0 & Hlen & _) & HNI & _ & _).
    rewrite Hin in Hin0. injection Hin0 as <- <-. unfold GzWrite_m.zlen in Hlen.
    assert (Q0 : 0 <= q /\ q + gz_avail_in g3 <= 2 * gz_want g3).
    { destruct HNI as [(a' & E) | [(A0' & q' & E & Q1) | (q' & E & Q1 & A1' & A2')]].
      - exfalso. congruence.
      - assert (q' = q) by congruence. subst q'. lia.
      - assert (q' = q) by congruence. subst q'. lia. }
    destruct (HTL.tl_cells_ni m3 _ p g3 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 gz_defrep gz_infrep
                Hc (conj W3 H136) SZ Hrest) as (ni' & Hc' & NI').
    assert (NV : ni' = ia + q) by (rewrite (NI' A0), HNX; reflexivity).
     
    unfold gzv_ms.
    eapply implM_evt; [| intros ms' H'; exact H'].
    apply (GzVprintfWalkP.gzv_vac_to_comp_machine rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 a0 a2 c0 c1 c2
             c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F3 fc3 m3 p g3 pa ma ia oa nx st0 jk hw ef rs fn
             ni' no ao pad1 pad2 zr1 zr2);
      [exact Ha0 | exact Hp | lia | exact Hc' | exact LP1 | exact LP2 | exact LZ1 | exact LZ2 | lia | lia | | ].
    { cbv zeta. rewrite A0. cbn [Z.eqb]. rewrite NV. lia. }
    intros a2' s3' s4' Hs3' Hs4'.
     
    unfold vacate_x. rewrite HNX.
    replace (q + gz_avail_in g3 <=? gz_size g3) with false by (symmetry; apply Z.leb_gt; lia).
    eapply (ZliftSTailP.ztl_zliftS_sbind_k raw_malloc raw_free psegsS _ _ ZHooksD.G0
              (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g3 [] 0) _ hd_vtail).
    { intros [[r0 g1] e] g0. unfold hd_vtail. cbv beta iota zeta. destruct (gz_avail_in g1 =? 0); reflexivity. }
     
    destruct Hself as (ks & Hks & HAs & HNs).
    assert (CPC : cpre GZCOMP_STACK_S GZCOMP_TICKS_S m3 st3 d3 LB LBL3 (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xc0))
                    (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc3 lo B).
    { apply (vcp STK T GZCOMP_STACK_S GZCOMP_TICKS_S m3 m3 st3 d3 LB LBL3 ra (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xc0)) sp
               (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc3 lo B p 0 ks).
      - exact DC48.
      - exact D48.
      - exact HT.
      - exact CPRE3.
      - exact USP.
      - apply Z.eqb_eq. vm_compute. reflexivity.
      - exact (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hks))).
      - lia.
      - lia.
      - intros x _ _. reflexivity.
      - apply wmono_refl.
      - exact HMI3.
      - exact ST3. }
    eapply ZliftSTailP.ztl_implM_post_evt.
    { exact (HCOMP (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xc0)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 a0 a2 a0
               (Z_to_bv 64 0) a2' c3 c4 c5 c6 c7 a1 s3' s4' s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F3 fc3 m3 st3 d3 LB LBL3 p
               g3 0 [] lo B Ha0 ltac:(vm_compute; reflexivity) ltac:(lia)
               (gz_whandle_whandle_c psegsS bmapS gz_defrep gz_infrep m3 d3 LBL3 p g3 WH3)
               ltac:(intros a' E; rewrite HNX in E; discriminate)
               ltac:(intros _ a' E; rewrite HNX in E; discriminate) ltac:(intros _; reflexivity) CPC). }
    intros [[[r0 g1] e] d4] st4 ms2 HP2.
    unfold gz_c_post_c, gz_w_post in HP2. cbv beta iota in HP2.
    destruct HP2 as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m4 & LBL4
                     & -> & HCP & HBK & HLK & HWH & HKP & HST & HAV & HGP & HIBK).
    pose proof (HST WH3) as WH4.
    pose proof WH4 as (MD4 & REP4 & HV4 & (W4 & H1364) & IH4).
    destruct REP4 as (pa1 & ma1 & ia1 & oa1 & nx1 & st1' & jk1 & hw1 & ef1 & rs1 & fn1 & ni1 & no1 & ao1 & p11 & p21
                      & z11 & z21 & Hself1 & Hc1 & LQ1 & LQ2 & LQ3 & LQ4 & Hrg1 & Hrest1 & Hbf1 & Hmd1 & Hap1).
    assert (A1 : gz_avail_in g1 = 0).
    { destruct Hrg1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA1 & _).
      unfold gz_u32 in HA1. lia. }
    destruct HKP as (KIN & KOUT). destruct (KIN b s Hin) as (sib1 & Hin1 & HLb).
    assert (SZ1 : gz_size g1 <> 0).
    { intros E. destruct W4 as ((_ & _ & _ & _ & _ & _ & _ & _ & S0' & _) & _). destruct (S0' E) as (E2 & _).
      rewrite Hin1 in E2. discriminate. }
    destruct Hrest1 as (Hpb1 & Hpc1 & Hmsg1 & Hbuf1 & Hstrm1).
    assert (HBU1 : gz_bufs g1 = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; exact SZ1).
    destruct (Hbuf1 HBU1) as [Hbi1 Hbo1]. pose proof Hbi1 as Hbi10. unfold buf_ok in Hbi1. rewrite Hin1 in Hbi1.
    destruct Hbi1 as ((ki1 & Hki1 & HAi1 & HNi1) & _).
    pose proof HCP as ((MI4 & ST4 & _ & HR4 & _ & _) & _).
    rewrite USP in ST4.
    pose proof (BMI _ _ _ _ Hki1) as Hki1L.
    pose proof (RHB st4 (LB ++ LBL4) m4 ki1 HR4 ltac:(apply in_or_app; right; exact Hki1L)) as (KB0 & KB1 & KB2).
    assert (IA1 : 0 <= ia1 < 2^64) by lia.
    assert (ER1 : gz_s32 (gz_err g1))
      by (destruct Hrg1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HE & _); exact HE).
     
    assert (FR4 : rw_cells psegsS m4 (bv_unsigned sp - 48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (kfr LB LBL3 (Z_to_bv 64 (bv_unsigned sp - 48)) tp _ lo m3 st4 d4 m4 LBL4 fc' B (bv_unsigned sp - 48) _ HCP USP).
      - intros a Ha. cbn [cells_size csize Nat.add] in Ha. split.
        + intros HX. pose proof (hd_fp_below st3 LB LBL3 m3 _ p g3 a HR3 IH3 (ex_intro _ ks (conj Hks (conj HAs HNs)))
                                   HX). lia.
        + exact (fnx STK T 48 m3 st3 d3 LB LBL3 ra sp tp fc3 lo B D48 CPRE3 a ltac:(lia)).
      - exact FR3. }
     
    set (g4 := gz_set_next_in (GpBuf 0) g1).
    assert (AFT : forall m5 : mem, munch [(p + 136, p + 144)] m4 m5 -> wmono psegsS m4 m5 -> mem_inv psegsS m5 ->
                    rw_cells psegsS m5 p (gz_cells g1 pa1 ma1 ia1 oa1 nx1 st1' jk1 hw1 ef1 rs1 fn1 ia1 no1 ao1 p11 p21 z11
                                            z21) ->
                    forall T4, GzKeepSeqP.gz_oldkeep d3 d4 -> DState.d_sched32 d4 = DState.d_sched32 d3 ->
                      DState.d_cfg d4 = DState.d_cfg d3 -> DState.d_alloc_n d3 <= DState.d_alloc_n d4 ->
                      DState.d_alloc_n d4 + T4 < 2^31 -> gz_self g4 = gz_self g3 ->
                      (forall b, In b (gz_blks g4) -> In b (gz_blks g3) \/ DState.d_alloc_n d3 <= Z.of_N b) ->
                      hd_inv ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T4 m5 st4 d4 LBL4 g4 fc').
    { intros m5 MU5 WM5 MI5 Hc5 T4 OK4 SCH4 CFG4 AL4 TB4 SF4 FRESH4.
      assert (OUTP : forall a, ~ (p + 136 <= a < p + 144) -> 0 <= a < 2^64 -> m5 (wa a) = m4 (wa a)).
      { intros a Ha A64. apply MU5. rewrite wa_unsigned by exact A64. cbn [Frame.outside]. split; [exact Ha | exact I]. }
      assert (OWN1 : forall b' k'', In b' (gz_owned g1) -> Lof d4 LBL4 b' = Some k'' ->
                       0 <= blk_addr k'' /\ blk_addr k'' + blk_size k'' <= ATOP).
      { intros b' k'' Hb' Hk''. destruct IH4 as (_ & HIN4 & _).
        destruct (HIN4 b' ltac:(change (gz_blks g1) with (gz_self g1 :: gz_owned g1); right; exact Hb'))
          as (k3 & Hk3 & HinL3).
        rewrite Hk'' in Hk3. injection Hk3 as <-.
        destruct (RHB st4 (LB ++ LBL4) m4 k'' HR4 ltac:(apply in_or_app; right; exact HinL3)) as (X0 & X1 & X2). lia. }
      assert (HR5 : gzrest psegsS gz_defrep gz_infrep m5 (Lof d4 LBL4) p g1 pa1 ma1 ia1 oa1).
      { apply (GzStateRebuildP.gzrest_munch_fp psegsS gz_defrep gz_infrep m4 m5 (Lof d4 LBL4) p g1 pa1 ma1 ia1 oa1
                 FDH FIH (conj Hpb1 (conj Hpc1 (conj Hmsg1 (conj (fun H => conj Hbi10 Hbo1) Hstrm1)))) Hap1 WM5).
        intros a Hr Hn. apply OUTP; [unfold gz_state_w in Hn; lia |].
        destruct Hr as [Hr | (b' & k'' & Hb' & Hk'' & Hr)]; [lia |]. pose proof (OWN1 b' k'' Hb' Hk''). lia. }
      assert (EL1 : gz_in_live g1 = (0, 0)) by (unfold gz_in_live; rewrite A1; destruct (gz_next_in g1); reflexivity).
      assert (C5 := hd_get136 m5 p g1 pa1 ma1 ia1 oa1 nx1 st1' jk1 hw1 ef1 rs1 fn1 ia1 no1 ao1 p11 p21 z11 z21 Hc5).
      rewrite A1 in C5. cbn [Z.eqb] in C5.
      assert (WH5 : whandle m5 d4 LBL4 p g4).
      { split; [exact MD4 |]. split.
        { exists pa1, ma1, ia1, oa1, nx1, st1', jk1, hw1, ef1, rs1, fn1, ia1, no1, ao1, p11, p21, z11, z21.
          split; [exact Hself1 |].
          split.
          { replace (gz_cells g4 pa1 ma1 ia1 oa1 nx1 st1' jk1 hw1 ef1 rs1 fn1 ia1 no1 ao1 p11 p21 z11 z21)
              with (gz_cells g1 pa1 ma1 ia1 oa1 nx1 st1' jk1 hw1 ef1 rs1 fn1 ia1 no1 ao1 p11 p21 z11 z21)
              by (unfold gz_cells, g4; change (gz_avail_in (gz_set_next_in (GpBuf 0) g1)) with (gz_avail_in g1);
                  rewrite A1; reflexivity).
            exact Hc5. }
          split; [exact LQ1 |]. split; [exact LQ2 |]. split; [exact LQ3 |]. split; [exact LQ4 |].
          split; [exact Hrg1 |].
          split.
          { destruct HR5 as (R1 & R2 & R3 & R4 & R5).
            split; [exact R1 |]. split; [exact R2 |]. split; [exact R3 |]. split; [| exact R5].
            intros HB2. destruct (R4 HB2) as [Ri Ro]. split; [| exact Ro].
            change (gz_in_live g4) with (if gz_avail_in g1 =? 0 then (0, 0) else (0, 0 + gz_avail_in g1)).
            rewrite A1. cbn [Z.eqb fst snd]. rewrite EL1 in Ri. cbn [fst snd] in Ri. exact Ri. }
          split; [exact Hbf1 |]. split; [exact Hmd1 | exact Hap1]. }
        split; [exact HV4 |].
        split; [| exact IH4].
        split.
        - apply HVW.vw_wokwc_strict; [exact (HVW.vw_wokwc_avail0 g1 (HWW.gz_wokw_wokwc g1 W4) A1) |].
          intros _. split.
          + intros a' E. change (gz_next_in g4) with (GpBuf 0) in E. discriminate E.
          + intros q' _ Hpq. change (gz_avail_in g4) with (gz_avail_in g1) in Hpq. lia.
        - intros _. exists b, sib1, ki1. split; [exact Hin1 |]. split; [exact Hki1 |].
          change (gz_next_in g4) with (GpBuf 0). cbn [gz_ptr_val]. rewrite Z.add_0_r, HAi1. exact C5. }
      assert (FR5 : rw_cells psegsS m5 (bv_unsigned sp - 48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (rw_cells_agree psegsS m4 m5 _ _ FR4 WM5). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
        apply OUTP; clear - Ha P0 P248 LOA LO48 SPR; lia. }
      assert (ST5 : stk psegsS m5 lo (bv_unsigned sp - 48)).
      { apply (HTL.tl_stk_agree m4 m5 lo _ ST4 WM5). intros a Ha. apply OUTP; clear - Ha P0 P248 LOA LO48 SPR; lia. }
      destruct Hself1 as (ks1 & Hks1 & HAs1 & HNs1).
      apply (hd_step ra sp tp s0 s1 s2 s3 s4 m st d LB LBL p g lo B fc T T4 m3 st3 d3 LBL3 g3 fc3
               (gzfp (Lof d3 LBL3) p g3) m4 m5 st4 d4 LBL4 g4 fc' CPRE0 INV HCP HBK HLK OK4 (fun a H => H)).
      - intros x Hx HX. apply MU5. cbn [Frame.outside]. split; [| exact I]. intros Hw. apply HX. split.
        + left. clear - Hw. lia.
        + exists ks1. split; [apply in_or_app; right; exact (BMI _ _ _ _ Hks1) | clear - Hw HAs1 HNs1; lia].
      - exact WM5.
      - exact MI5.
      - exact FR5.
      - exact ST5.
      - exact WH5.
      - exact SF4.
      - exact FRESH4.
      - exact SCH4.
      - exact CFG4.
      - exact AL4.
      - exact TB4. }
     
    apply (GzVprintfWalkP.gzv_vac_avail0_machine (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xc0)) (Z_to_bv 64 (bv_unsigned sp - 48))
             gp tp t0' t1' t2' a0 a2 (Z_to_bv 64 r0) b1 b2 b3 b4 b5 b6 b7 a1 s3' s4' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
             F' fc' m4 p g1 pa1 ma1 ia1 oa1 nx1 st1' jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1 p11 p21 z11 z21);
      [exact Ha0 | exact Hp | lia | exact Hc1 | exact LQ1 | exact LQ2 | exact LQ3 | exact LQ4 | exact A1 | exact IA1
      | exact ER1 | exact MI4 | |].
    - intros HE a0' a2'' s3'' m5 Hs3'' Ha0' MU5 WM5 MI5 Hc5.
      unfold hd_vtail. cbn [fst snd]. rewrite A1. cbn [Z.eqb]. fold g4. unfold hd_vq.
      split; [reflexivity |]. split; [exact A1 |].
      exists m5, LBL4, fc', F', (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xc0)), t0', t1', t2', a0', b1, a2'', b3, b4, b5, b6,
        b7, s3'', s4', t3', t4', t5', t6'.
      split; [exact Hs4' |]. split; [exact (AFT m5 MU5 WM5 MI5 Hc5) |].
      left. split; [reflexivity |]. split; [exact HE | exact Ha0'].
    - intros HE a0' a2'' s3'' m5 Hs3'' MU5 WM5 MI5 Hc5.
      unfold hd_vtail. cbn [fst snd]. rewrite A1. cbn [Z.eqb]. fold g4. unfold hd_vq.
      split; [reflexivity |]. split; [exact A1 |].
      exists m5, LBL4, fc', F', (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xc0)), t0', t1', t2', a0', b1, a2'', b3, b4, b5, b6,
        b7, s3'', s4', t3', t4', t5', t6'.
      split; [exact Hs4' |]. split; [exact (AFT m5 MU5 WM5 MI5 Hc5) |].
      right. split; [reflexivity | exact HE].
  Qed.

  

  Lemma hd_vac : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 : word) (fc : bv 32) (m : mem)
      (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst) (lo B A VA : Z) (fmt : list Z)
      (slots : list word) (args : list Printf_model.parg) (ps : list (list Z)) (r : Z) (canary : word)
      (T : Z) (m3 : mem) (st3 : PState) (d3 : DS) (LBL3 : list block) (g3 : gzst) (fc3 : bv 32)
      (rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 : word) (F3 : bvmap 5 word),
    PRE ra sp tp a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps r canary ->
    hd_cont ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 m d LB LBL p g lo B A VA fmt slots args ps r canary ->
    hd_inv ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T m3 st3 d3 LBL3 g3 fc3 ->
    T1 + 1 <= T -> gz_size g3 <> 0 -> gz_pos g3 + gz_skip g3 + gz_have g3 + r <= GZ_OFF_MAX ->
    implM psegsS (ZL (fun hk => ZIface.sbind (vacate_x hk g3) (fun pv => hd_k4 (concat ps) r pv hk)) d3) st3
      (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
      (gzv_ms 0x90 rax sp gp tp u0 u1 u2 a0 a2 c0 c1 c2 c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
              F3 fc3 m3).
  Proof using RHB SCF SCB RHH RXH PRH APX RPX RPC RCA TLC RHT BMI LOOKUP FDH FIH RTR RWK RLS RRS RCB BMK RND PRR RCF FPK
    RHP GZ_RHEAP_SSP0 HCOMP RWD SWD TSB.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps
      r canary T m3 st3 d3 LBL3 g3 fc3 rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 F3 PRE0 HC INV HT SZ PB.
    pose proof PRE0 as (Ha0 & Hp & _ & _ & _ & CPRE0 & FMT & FMTB & _ & _ & _ & _ & _ & _ & _ & _ & _ & ARGS & PP & _).
    assert (BO : GzWrite_m.byte_list (concat ps))
      by exact (hd_pieces_bl fmt args ps r FMTB (hd_args_ok _ _ _ _ _ _ _ _ _ ARGS) PP).
    assert (T1v : T1 = 9) by reflexivity.
    assert (TCv : GZCOMP_TICKS_S = 8) by reflexivity.
    pose proof INV as (FR3 & ST3 & WH3 & CP3 & BK3 & LK3 & ED3 & AL3 & SC3 & CF3 & CPRE3).
    pose proof WH3 as (MD3 & REP3 & HV3 & (W3 & H136) & IH3).
    destruct REP3 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & Hself & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg & Hrest & Hbf & Hmd & Hap).
    pose proof CPRE3 as ((HR3 & HL3 & HND3 & _ & _ & (HSYS3 & _ & _ & HMI3 & _ & _) & _)
                         & (_ & _ & _ & _ & _ & _ & _ & _ & HAN3 & HANT3 & _ & (HLT3 & HNDI3))).
    assert (ES3 : gz_s32 (gz_err g3))
      by (destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HE & _); exact HE).
    assert (SW3 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d3))) by exact (SysCellsP.sys_cells_wf psegsS SYS_B m3 _ HSYS3).
    destruct (HPR.pr_wok_bounds g3 W3 SZ) as (NUL3 & BQ3 & AV3).
    destruct (hd_pblk st3 LB LBL3 m3 d3 p g3 HR3 WH3) as (P0 & P248).
    pose proof (@ATOP_hi rc) as HAT. unfold ATOP_MAX in HAT.
     
    destruct (H136 SZ) as (b & s & k & Hin & Hk & C136).
    pose proof Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hstrm).
    assert (HBU : gz_bufs g3 = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; exact SZ).
    destruct (Hbuf HBU) as [Hbi _]. pose proof Hbi as Hbi0. unfold buf_ok in Hbi. rewrite Hin in Hbi.
    destruct Hbi as ((k' & Hk' & HAi & HNi) & _). rewrite Hk in Hk'. injection Hk' as <-.
    pose proof (BMI _ _ _ _ Hk) as HkL.
    pose proof (RHB st3 (LB ++ LBL3) m3 k HR3 ltac:(apply in_or_app; right; exact HkL)) as (KA0 & KA1 & KA2).
    pose proof (RHP st3 (LB ++ LBL3) m3 k HR3 ltac:(apply in_or_app; right; exact HkL)) as KPOS.
    destruct (HWW.gz_wokw_wokwc g3 W3) as [(HMw & W8 & W2w & _ & _ & _ & _ & _ & _ & S1) _].
    destruct (S1 SZ) as (HSW & (b0 & bs0 & Hin0 & Hlen & _) & HNI & _ & _).
    rewrite Hin in Hin0. injection Hin0 as <- <-. unfold GzWrite_m.zlen in Hlen.
    destruct (HTL.tl_cells_ni m3 _ p g3 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 gz_defrep gz_infrep
                Hc (conj W3 H136) SZ Hrest) as (ni' & Hc' & NI').
     
    assert (W3C : forall (w : word), bv_unsigned w = (if gz_avail_in g3 =? 0 then ni' else gz_ptr_val ia (gz_next_in g3)) ->
              forall b1 s1' k1, gz_in g3 = Some (b1, s1') -> Lof d3 LBL3 b1 = Some k1 -> gz_avail_in g3 <> 0 ->
              bv_unsigned w = gz_ptr_val (blk_addr k1) (gz_next_in g3)).
    { intros w Hw b1 s1' k1 Hin1 Hk1 HA. rewrite Hw. destruct (Z.eqb_spec (gz_avail_in g3) 0) as [E | E]; [contradiction |].
      rewrite Hin in Hin1. injection Hin1 as <- <-. rewrite Hk in Hk1. injection Hk1 as <-. rewrite HAi. reflexivity. }
    unfold gzv_ms.
    destruct (gz_next_in g3) as [q | a] eqn:HNX.
    - assert (Q0 : 0 <= q /\ q + gz_avail_in g3 <= 2 * gz_want g3).
      { destruct HNI as [(a' & E) | [(A0' & q' & E & Q1) | (q' & E & Q1 & A1' & A2')]].
        - exfalso. congruence.
        - assert (q' = q) by congruence. subst q'. lia.
        - assert (q' = q) by congruence. subst q'. lia. }
      destruct (Z.leb_spec (q + gz_avail_in g3) (gz_size g3)) as [ROOM | NOROOM].
      +  
        eapply implM_evt; [| intros ms' H'; exact H'].
        apply (GzVprintfWalkP.gzv_vac_skip_machine rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 a0 a2 c0 c1 c2
                 c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F3 fc3 m3 p g3 pa ma ia oa nx st0 jk hw ef rs
                 fn ni' no ao pad1 pad2 zr1 zr2);
          [exact Ha0 | exact Hp | lia | exact Hc' | exact LP1 | exact LP2 | exact LZ1 | exact LZ2 | lia | lia | | ].
        { cbv zeta. right. destruct (Z.eqb_spec (gz_avail_in g3) 0) as [A0 | A0].
          - rewrite (NI' A0); try rewrite HNX. cbn [gz_ptr_val]. lia.
          - try rewrite HNX. cbn [gz_ptr_val]. lia. }
        intros a0' a1' a2' s3' s4' Hs3' Hs4'.
        apply (hd_zl_eqrun _ (hd_k4 (concat ps) r (0, g3))).
        { unfold vacate_x. rewrite HNX. cbv beta iota. rewrite (proj2 (Z.leb_le _ _) ROOM). reflexivity. }
        apply (hd_atf0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots
                 args ps r canary T m3 st3 d3 LBL3 g3 fc3 rax u0 u1 u2 a0' a1' a2' c3 c4 c5 c6 c7 s3' s4' u3 u4 u5 u6 F3
                 PRE0 HC INV ltac:(lia) SZ PB Hs4').
        intros b1 s1' k1 Hin1 Hk1 HA. rewrite HNX. rewrite HNX in Hs3'. exact (W3C s3' Hs3' b1 s1' k1 Hin1 Hk1 HA).
      +  
        apply (hd_seq (fun hk => vacate_x hk g3) (hd_k4 (concat ps) r) d3 st3 1 1 2 2 (gz_blks g3) (HVW.vw_post g3)
                 (fun pv => gz_blks (snd pv)) (fun _ _ _ => True)
                 (hd_vq ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 m d LB LBL p g lo B d3 g3)
                 (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d) _ SW3).
        * apply (HVW.vw_vacate_runL GzCompRunCPf.gz_comp_run_bufs_c g3 (HWW.gz_wokw_wokwc g3 W3) SZ).
          intros a' E. rewrite HNX in E. discriminate E.
        * intros [v g4] kept H4. pose proof H4 as (P4 & _). cbn [snd] in P4 |- *.
          apply (HRF.gz_runL_perm 2 2 ZHooksD.G0 _ kept (gz_blks g4) (fun _ _ => True) (Permutation_sym P4)
                   (fun _ _ _ _ H => H)).
          exact (hd_k4_run g3 v g4 (concat ps) r kept W3 SZ ES3 H4 BO).
        * intros pv. apply hd_k4_lfr.
        * destruct IH3 as (NDg & _). apply NoDup_ListNoDup in NDg. exact NDg.
        * intros b' Hb'. destruct IH3 as (_ & INg & _). destruct (INg b' Hb') as (kb & Lk & _).
          exact (GzKeepSeqP.lookup_some_in_k _ _ _ (LOOKUP _ _ _ _ HL3 Lk)).
        * exact HNDI3.
        * exact HLT3.
        * exact HAN3.
        * lia.
        * apply (hd_comp_call ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA
                   fmt slots args ps r canary T m3 st3 d3 LBL3 g3 fc3 rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5
                   u6 F3 q PRE0 INV ltac:(lia) SZ HNX ltac:(lia)).
        * intros [v g4] d4 st4 ms4 HQ (kept & HR1 & FRK) OK4 SCH4 CFG4 ALC SW4.
          unfold hd_vq in HQ.
          destruct HQ as (Ev & A4 & m5 & LBL4 & fc4 & F4 & rax' & u0' & u1' & u2' & c0' & c1' & c2' & c3' & c4' & c5' & c6'
                          & c7' & w3' & w4' & u3' & u4' & u5' & u6' & Hw4 & HINV & HMS).
          subst v.
          destruct HR1 as (P4 & W4c & SF4 & AV4 & V01 & V0 & V1 & SZ4 & ES4 & (PO4 & SK4 & HV4)). cbn [fst snd] in *.
          assert (FR4 : forall b', In b' (gz_blks g4) -> In b' (gz_blks g3) \/ DState.d_alloc_n d3 <= Z.of_N b')
            by (intros b' Hb'; exact (FRK b' (Permutation_in _ P4 Hb'))).
          pose proof (HINV (T - 1) OK4 SCH4 CFG4 (proj1 ALC) ltac:(lia) SF4 FR4) as INV4.
          assert (SZ4' : gz_size g4 <> 0) by (rewrite SZ4; exact SZ).
          assert (PB4 : gz_pos g4 + gz_skip g4 + gz_have g4 + r <= GZ_OFF_MAX) by (rewrite PO4, SK4, HV4; exact PB).
          assert (W4C : forall b1 s1' k1, gz_in g4 = Some (b1, s1') -> Lof d4 LBL4 b1 = Some k1 -> gz_avail_in g4 <> 0 ->
                          bv_unsigned w3' = gz_ptr_val (blk_addr k1) (gz_next_in g4))
            by (intros b1 s1' k1 _ _ HA; exfalso; exact (HA A4)).
          destruct HMS as [(-> & HE & Hc0) | (-> & HE)].
          -- exact (hd_atf8 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt
                      slots args ps r canary (T - 1) m5 st4 d4 LBL4 g4 fc4 rax' u0' u1' u2' c0' c1' c2' c3' c4' c5' c6'
                      c7' w3' w4' u3' u4' u5' u6' F4 PRE0 HC INV4 ltac:(lia) SZ4' PB4 HE Hc0 Hw4 W4C).
          -- exact (hd_at104 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt
                      slots args ps r canary (T - 1) m5 st4 d4 LBL4 g4 fc4 rax' u0' u1' u2' c0' c1' c2' c3' c4' c5' c6'
                      c7' w3' w4' u3' u4' u5' u6' F4 PRE0 HC INV4 ltac:(lia) SZ4' PB4 (or_introl HE) W4C).
    -  
      destruct (NUL3 a eq_refl) as (Ea & A0). subst a.
      eapply implM_evt; [| intros ms' H'; exact H'].
      apply (GzVprintfWalkP.gzv_vac_skip_machine rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 a0 a2 c0 c1 c2
               c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F3 fc3 m3 p g3 pa ma ia oa nx st0 jk hw ef rs
               fn ni' no ao pad1 pad2 zr1 zr2);
        [exact Ha0 | exact Hp | lia | exact Hc' | exact LP1 | exact LP2 | exact LZ1 | exact LZ2 | lia | lia | | ].
      { cbv zeta. left. rewrite A0. cbn [Z.eqb]. rewrite (NI' A0); try rewrite HNX. reflexivity. }
      intros a0' a1' a2' s3' s4' Hs3' Hs4'.
      apply (hd_zl_eqrun _ (hd_k4 (concat ps) r (0, g3))).
      { unfold vacate_x. rewrite HNX. reflexivity. }
      apply (hd_atf0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots
               args ps r canary T m3 st3 d3 LBL3 g3 fc3 rax u0 u1 u2 a0' a1' a2' c3 c4 c5 c6 c7 s3' s4' u3 u4 u5 u6 F3
               PRE0 HC INV ltac:(lia) SZ PB Hs4').
      intros b1 s1' k1 _ _ HA. exfalso. exact (HA A0).
  Qed.

   
  Lemma hd_callee_pre : forall (ra sp tp s0 s1 s2 s3 s4 : word) (m : mem) (d : DS) (LB LBL : list block) (p : Z)
      (g : gzst) (lo B T : Z) (mk : mem) (sk : PState) (dk : DS) (LBLk : list block) (gk : gzst) (fck : bv 32)
      (D' T' : Z) (ra' : word),
    hd_inv ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T mk sk dk LBLk gk fck ->
    48 + D' <= STK -> T' <= T -> bv_unsigned ra' mod 2 = 0 ->
    cpre D' T' mk sk dk LB LBLk ra' (Z_to_bv 64 (bv_unsigned sp - 48)) tp fck lo B.
  Proof using RHB SCF SCB RHH RXH PRH APX RPX RPC TLC RHT BMI.
    intros ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T mk sk dk LBLk gk fck D' T' ra' INV HD HT HRA.
    pose proof INV as (FR & ST & WH & CP & _ & _ & _ & _ & _ & _ & CPk).
    pose proof CP as ((MI & _) & _).
    destruct hd_stk_ge as (D48 & _).
    destruct (hd_stk48 _ _ _ _ _ _ _ _ _ _ _ _ _ D48 CPk) as (LO0 & LO48 & LOA & SPB & SP16).
    pose proof WH as (_ & REP & _ & _ & _).
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & (ks & Hks & HAs & HNs) & _).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    apply (vcp STK T D' T' mk mk sk dk LB LBLk ra ra' sp (Z_to_bv 64 (bv_unsigned sp - 48)) tp fck lo B p 0 ks).
    - exact HD.
    - exact D48.
    - exact HT.
    - exact CPk.
    - rewrite unsigned_lit; [reflexivity | lia].
    - exact HRA.
    - exact (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hks))).
    - lia.
    - lia.
    - intros x _ _. reflexivity.
    - apply wmono_refl.
    - exact MI.
    - exact ST.
  Qed.

   
  Lemma hd_frame_keep : forall (ra sp tp s0 s1 s2 s3 s4 : word) (m : mem) (d : DS) (LB LBL : list block) (p : Z)
      (g : gzst) (lo B T : Z) (mk : mem) (sk : PState) (dk : DS) (LBLk : list block) (gk : gzst) (fck : bv 32)
      (X : Z -> Prop) (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32),
    hd_inv ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T mk sk dk LBLk gk fck ->
    (forall a, X a -> gzfp (Lof dk LBLk) p gk a) ->
    cpost (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBLk X lo mk st2 d2 m2 LBL2 fc2 B ->
    rw_cells psegsS m2 (bv_unsigned sp - 48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk psegsS m2 lo (bv_unsigned sp - 48) /\ mem_inv psegsS m2.
  Proof using RHB SCB RPC RCA.
    intros ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T mk sk dk LBLk gk fck X st2 d2 m2 LBL2 fc2 INV WX CPc.
    pose proof INV as (FR & ST & WH & CP & _ & _ & _ & _ & _ & _ & CPk).
    pose proof CPk as ((HRk & _) & _).
    pose proof WH as (_ & REP & _ & _ & IH).
    assert (SELF : blk_is (Lof dk LBLk) (gz_self gk) p 248) by (destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw
      & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & HS & _); exact HS).
    destruct hd_stk_ge as (D48 & _).
    destruct (hd_stk48 _ _ _ _ _ _ _ _ _ _ _ _ _ D48 CPk) as (LO0 & LO48 & LOA & SPB & SP16).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) = bv_unsigned sp - 48)
      by (rewrite unsigned_lit; [reflexivity | lia]).
    pose proof CPc as ((MI2 & ST2 & _) & _). rewrite USP in ST2.
    split; [| split; [exact ST2 | exact MI2]].
    apply (kfr LB LBLk (Z_to_bv 64 (bv_unsigned sp - 48)) tp X lo mk st2 d2 m2 LBL2 fc2 B (bv_unsigned sp - 48) _ CPc USP);
      [| exact FR].
    intros a Ha. cbn [cells_size csize Nat.add] in Ha. split.
    - intros HX. pose proof (hd_fp_below sk LB LBLk mk _ p gk a HRk IH SELF (WX a HX)). lia.
    - exact (fnx STK T 48 mk sk dk LB LBLk ra sp tp fck lo B D48 CPk a ltac:(lia)).
  Qed.

   
  Lemma hd_zseg : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 : word) (fc : bv 32) (m : mem)
      (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst) (lo B A VA : Z) (fmt : list Z)
      (slots : list word) (args : list Printf_model.parg) (ps : list (list Z)) (r : Z) (canary : word)
      (T : Z) (m2 : mem) (st2 : PState) (d2 : DS) (LBL2 : list block) (g2 : gzst) (fc2 : bv 32)
      (rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 : word) (F2 : bvmap 5 word),
    PRE ra sp tp a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps r canary ->
    hd_cont ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 m d LB LBL p g lo B A VA fmt slots args ps r canary ->
    hd_inv ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T m2 st2 d2 LBL2 g2 fc2 ->
    16 <= T -> gz_size g2 <> 0 -> gz_pos g2 + gz_skip g2 + gz_have g2 + r <= GZ_OFF_MAX ->
    implM psegsS (ZL (fun hk => ZIface.sbind (hd_z g2 hk) (fun pz => hd_k3 (concat ps) r pz hk)) d2) st2
      (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
      (gzv_ms 0x78 rax sp gp tp u0 u1 u2 a0 a2 c0 c1 c2 c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
              F2 fc2 m2).
  Proof using RHB SCF SCB RHH RXH PRH APX RPX RPC RCA TLC RHT BMI LOOKUP FDH FIH RTR RWK RLS RRS RCB BMK RND PRR RCF FPK
    RHP GZ_RHEAP_SSP0 HZERO HCOMP RWD SWD TSB.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps
      r canary T m2 st2 d2 LBL2 g2 fc2 rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 F2 PRE0 HC INV HT SZ PB.
    pose proof PRE0 as (Ha0 & Hp & _ & _ & _ & CPRE0 & FMT & FMTB & _ & _ & _ & _ & _ & _ & _ & _ & _ & ARGS & PP & _).
    assert (BO : GzWrite_m.byte_list (concat ps))
      by exact (hd_pieces_bl fmt args ps r FMTB (hd_args_ok _ _ _ _ _ _ _ _ _ ARGS) PP).
    assert (T1v : T1 = 9) by reflexivity.
    assert (TZv : GzWriteDS.GZZERO_TICKS_D = 16) by reflexivity.
    pose proof INV as (FR2 & ST2 & WH2 & CP2 & BK2 & LK2 & ED2 & AL2 & SC2 & CF2 & CPRE2).
    pose proof WH2 as (MD2 & REP2 & HV2 & (W2 & H1362) & IH2).
    destruct (hd_cells _ _ _ _ _ WH2) as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1
                                          & pad2 & zr1 & zr2 & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg).
    pose proof CPRE2 as ((HR2 & HL2 & HND2 & _ & _ & (HSYS2 & _ & _ & HMI2 & _ & _) & _)
                         & (_ & _ & _ & _ & _ & _ & _ & _ & HAN2 & HANT2 & _ & (HLT2 & HNDI2))).
    assert (SW2 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d2))) by exact (SysCellsP.sys_cells_wf psegsS SYS_B m2 _ HSYS2).
    destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSK & ES2 & _ & _ & _ & HPBd).
    pose proof HPBd as HPBd'. destruct HPBd' as ((SK0 & _) & _).
    unfold gz_s64 in HSK.
    destruct (hd_pblk st2 LB LBL2 m2 d2 p g2 HR2 WH2) as (P0 & P248).
    pose proof (@ATOP_hi rc) as HAT. unfold ATOP_MAX in HAT.
    unfold gzv_ms.
    eapply implM_evt; [| intros ms' H'; exact H'].
    apply (GzVprintfWalkP.gzv_skip_test_machine rax sp gp tp u0 u1 u2 a0 a2 c0 c1 c2 c3
             c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc2 m2 p g2 pa ma ia oa nx st0 jk hw ef rs fn ni no
             ao pad1 pad2 zr1 zr2);
      [exact Ha0 | exact Hp | lia | exact Hc | exact LP1 | exact LP2 | exact LZ1 | exact LZ2 | lia | |].
    -  
      intros SKNZ.
      apply (hd_seq (hd_z g2) (hd_k3 (concat ps) r) d2 st2 1 1 3 3 (gz_blks g2) (HCR.zrel_pb g2 (gz_blks g2))
               (fun pz => gz_blks (snd pz)) (fun _ _ _ => True)
               (gz_w_post psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS whandle
                  (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x88)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp a0 a2 a1 w3 w4 s5 s6
                  s7 s8 s9 s10 s11 LB LBL2 lo B p m2 g2 d2)
               (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d) _ SW2).
      + exact (hd_z_run g2 (gz_blks g2) W2 SZ (Permutation_refl _)).
      + intros [rz g3] kept H3. pose proof H3 as ((_ & P3 & _) & _). cbn [snd] in P3 |- *.
        apply (HRF.gz_runL_perm 3 3 ZHooksD.G0 _ kept (gz_blks g3) (fun _ _ => True) (Permutation_sym P3)
                 (fun _ _ _ _ H => H)).
        exact (hd_k3_run g2 (gz_blks g2) rz g3 kept (concat ps) r H3 SZ ES2 BO).
      + intros pz. apply hd_k3_lfr.
      + destruct IH2 as (NDg & _). apply NoDup_ListNoDup in NDg. exact NDg.
      + intros b' Hb'. destruct IH2 as (_ & INg & _). destruct (INg b' Hb') as (kb & Lk & _).
        exact (GzKeepSeqP.lookup_some_in_k _ _ _ (LOOKUP _ _ _ _ HL2 Lk)).
      + exact HNDI2.
      + exact HLT2.
      + exact HAN2.
      + lia.
      + unfold hd_z. cbv beta.
        replace (negb (gz_skip g2 =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact SKNZ).
        exact (HZERO (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x88)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 a0 a2 a0
                 c1 c2 c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc2 m2 st2 d2 LB LBL2 p g2 lo B Ha0 WH2
                 ltac:(lia)
                 (hd_callee_pre ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T m2 st2 d2 LBL2 g2 fc2
                    GzWriteDS.GZZERO_DEPTH_P GzWriteDS.GZZERO_TICKS_D (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x88)) INV
                    ltac:(destruct hd_stk_ge as (_ & _ & _ & _ & H); exact H) ltac:(lia)
                    ltac:(apply Z.eqb_eq; vm_compute; reflexivity))).
      + intros [rz g3] d3 st3 ms3 HQ (kept & HR1 & FRK) OK3 SCH3 CFG3 ALC SW3.
        unfold gz_w_post in HQ.
        destruct HQ as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m3 & LBL3
                        & -> & CP3 & BK3 & LK3 & WH3).
        destruct HR1 as ((W3 & P3 & SF3 & SZ3 & ES3 & _ & RZ3) & BP3 & HV3). cbn [fst snd] in *.
        destruct (hd_frame_keep ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T m2 st2 d2 LBL2 g2 fc2 _ st3 d3 m3 LBL3 fc'
                    INV (fun a H => H) CP3) as (FR3 & ST3 & MI3).
        assert (FRESH : forall b', In b' (gz_blks g3) -> In b' (gz_blks g2) \/ DState.d_alloc_n d2 <= Z.of_N b')
          by (intros b' Hb'; exact (FRK b' (Permutation_in _ P3 Hb'))).
        pose proof (hd_step ra sp tp s0 s1 s2 s3 s4 m st d LB LBL p g lo B fc T (T - 1) m2 st2 d2 LBL2 g2 fc2
                      (gzfp (Lof d2 LBL2) p g2) m3 m3 st3 d3 LBL3 g3 fc' CPRE0 INV CP3 BK3 LK3 OK3 (fun a H => H)
                      (fun x _ _ => eq_refl) (wmono_refl psegsS m3) MI3 FR3 ST3 WH3 SF3 FRESH SCH3 CFG3 (proj1 ALC)
                      ltac:(lia)) as INV3.
        assert (SZ3' : gz_size g3 <> 0) by (rewrite SZ3; exact SZ).
        assert (PB3 : gz_pos g3 + gz_skip g3 + gz_have g3 + r <= GZ_OFF_MAX).
        { destruct (BP3 HPBd ltac:(rewrite HV2; unfold gz_u32; lia)) as (_ & _ & E).
          unfold GzBoundS.gz_sum in E. lia. }
        assert (RZR : rz = 0 \/ rz = -1) by (destruct RZ3 as [(E & _) | (E & _)]; [left | right]; exact E).
        eapply implM_evt; [| intros ms' H'; exact H'].
        apply (GzVprintfWalkP.gzv_after_m1_machine 0x88 0x90 sp gp tp t0' t1' t2' a0 a2
                 (Z_to_bv 64 rz) b1 b2 b3 b4 b5 b6 b7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m3 rz);
          [right; split; reflexivity | rewrite unsigned_lit_wrap; reflexivity | lia | |].
        * intros RZ a1'. subst rz.
          unfold hd_k3. cbv beta iota. change (-1 =? -1) with true. cbv iota.
          exact (hd_ret_err ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d LB LBL p g lo B (T - 1) m3 st3 d3 LBL3
                   g3 fc' (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x88)) t0' t1' t2' a0 a2 (Z_to_bv 64 (-1)) a1' b2 b3 b4 b5 b6
                   b7 a1 w3 w4 t3' t4' t5' t6' F' INV3 Hp Ha0).
        * intros RZ a1'.
          unfold hd_k3. cbv beta iota. rewrite (proj2 (Z.eqb_neq _ _) RZ). cbv iota.
          exact (hd_vac ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots
                   args ps r canary (T - 1) m3 st3 d3 LBL3 g3 fc' (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x88)) t0' t1' t2'
                   (Z_to_bv 64 rz) a1' b2 b3 b4 b5 b6 b7 w3 w4 t3' t4' t5' t6' F' PRE0 HC INV3 ltac:(lia) SZ3' PB3).
    -  
      intros a0' SKZ.
      apply (hd_zl_eqrun _ (hd_k3 (concat ps) r (0, g2))).
      { unfold hd_z. rewrite SKZ. reflexivity. }
      unfold hd_k3. cbv beta iota. change (0 =? -1) with false. cbv iota.
      exact (hd_vac ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots
               args ps r canary T m2 st2 d2 LBL2 g2 fc2 rax u0 u1 u2 a0' c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 F2 PRE0 HC
               INV ltac:(lia) SZ PB).
  Qed.

   
  Lemma hd_iseg : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 : word) (fc : bv 32) (m : mem)
      (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst) (lo B A VA : Z) (fmt : list Z)
      (slots : list word) (args : list Printf_model.parg) (ps : list (list Z)) (r : Z) (canary : word)
      (T : Z) (m1 : mem) (st1 : PState) (d1 : DS) (LBL1 : list block) (g1 : gzst) (fc1 : bv 32)
      (u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 : word) (F1 : bvmap 5 word),
    PRE ra sp tp a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps r canary ->
    hd_cont ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 m d LB LBL p g lo B A VA fmt slots args ps r canary ->
    hd_inv ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T m1 st1 d1 LBL1 g1 fc1 ->
    23 <= T -> gz_s32 (gz_err g1) -> gz_pos g1 + gz_skip g1 + gz_have g1 + r <= GZ_OFF_MAX ->
    implM psegsS (ZL (hd_k1 (concat ps) r g1) d1) st1
      (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
      (MS (mkR (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x60)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 a0 a2 c0 c1 c2
               c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
          F1 (ret_pc (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x60))) fc1 None m1 (seg_rom psegsS)).
  Proof using RHB SCF SCB RHH RXH PRH APX RPX RPC RCA TLC RHT BMI LOOKUP FDH FIH RTR RWK RLS RRS RCB BMK RND PRR RCF FPK
    RHP GZ_RHEAP_SSP0 HINIT HZERO HCOMP RWD SWD TSB.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps
      r canary T m1 st1 d1 LBL1 g1 fc1 u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 F1 PRE0 HC INV HT ES1 PB.
    pose proof PRE0 as (Ha0 & Hp & _ & _ & _ & CPRE0 & FMT & FMTB & _ & _ & _ & _ & _ & _ & _ & _ & _ & ARGS & PP & _).
    assert (BO : GzWrite_m.byte_list (concat ps))
      by exact (hd_pieces_bl fmt args ps r FMTB (hd_args_ok _ _ _ _ _ _ _ _ _ ARGS) PP).
    assert (TIv : GzWriteDS.GZINIT_TICKS_D = 8) by reflexivity.
    pose proof INV as (FR1 & ST1 & WH1 & CP1 & BK1 & LK1 & ED1 & AL1 & SC1 & CF1 & CPRE1).
    pose proof WH1 as (MD1 & REP1 & HV1 & (W1 & H1361) & IH1).
    destruct (hd_cells _ _ _ _ _ WH1) as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1
                                          & pad2 & zr1 & zr2 & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg).
    pose proof CPRE1 as ((HR1 & HL1 & HND1 & _ & _ & (HSYS1 & _ & _ & HMI1 & _ & _) & _)
                         & (_ & _ & _ & _ & _ & _ & _ & _ & HAN1 & HANT1 & _ & (HLT1 & HNDI1))).
    assert (SW1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by exact (SysCellsP.sys_cells_wf psegsS SYS_B m1 _ HSYS1).
    assert (SZR : 0 <= gz_size g1 < 2^31).
    { destruct (HWW.gz_wokw_wokwc g1 W1) as [(_ & _ & W2w & _) _].
      destruct Hrg as (_ & _ & _ & _ & HS & _). unfold gz_u32 in HS.
      destruct (Z.eq_dec (gz_size g1) 0) as [E | E]; [lia |].
      pose proof (HVW.vw_wokwc_size g1 (HWW.gz_wokw_wokwc g1 W1) E). lia. }
    destruct (hd_pblk st1 LB LBL1 m1 d1 p g1 HR1 WH1) as (P0 & P248).
    pose proof (@ATOP_hi rc) as HAT. unfold ATOP_MAX in HAT.
    eapply implM_evt; [| intros ms' H'; exact H'].
    apply (GzVprintfWalkP.gzv_after_error_machine sp gp tp u0 u1 u2 a0 a2 c0 c1 c2 c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9
             s10 s11 u3 u4 u5 u6 F1 fc1 m1 p g1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
      [exact Ha0 | exact Hp | lia | exact Hc | exact LP1 | exact LP2 | exact LZ1 | exact LZ2
      | destruct Hrg as (_ & _ & _ & _ & HS & _); exact HS | lia | |].
    -  
      intros SZ0. unfold hd_k1.
      apply (hd_seq (hd_i g1) (hd_k2 (concat ps) r) d1 st1 7 7 4 4 (gz_blks g1) (HCR.irel g1)
               (fun pi => gz_blks (snd pi)) (fun _ _ _ => True)
               (gz_w_post psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS whandle
                  (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x70)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp a0 a2 a1 w3 w4 s5 s6
                  s7 s8 s9 s10 s11 LB LBL1 lo B p m1 g1 d1)
               (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d) _ SW1).
      + exact (hd_i_run g1 (gz_blks g1) W1 (Permutation_refl _)).
      + intros [ri g2] kept H2. pose proof H2 as ((_ & P2 & _) & _). cbn [snd] in P2 |- *.
        apply (HRF.gz_runL_perm 4 4 ZHooksD.G0 _ kept (gz_blks g2) (fun _ _ => True) (Permutation_sym P2)
                 (fun _ _ _ _ H => H)).
        exact (hd_k2_run g1 ri g2 kept (concat ps) r H2 ES1 BO).
      + intros pi. apply hd_k2_lfr.
      + destruct IH1 as (NDg & _). apply NoDup_ListNoDup in NDg. exact NDg.
      + intros b' Hb'. destruct IH1 as (_ & INg & _). destruct (INg b' Hb') as (kb & Lk & _).
        exact (GzKeepSeqP.lookup_some_in_k _ _ _ (LOOKUP _ _ _ _ HL1 Lk)).
      + exact HNDI1.
      + exact HLT1.
      + exact HAN1.
      + lia.
      + unfold hd_i. cbv beta.
        replace (gz_size g1 =? 0) with true by (symmetry; apply Z.eqb_eq; exact SZ0).
        exact (HINIT (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x70)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 a0 a2 a0
                 c1 c2 c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LB LBL1 p g1 lo B Ha0 WH1
                 SZ0
                 (hd_callee_pre ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T m1 st1 d1 LBL1 g1 fc1
                    GzWriteDS.GZINIT_DEPTH_P GzWriteDS.GZINIT_TICKS_D (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x70)) INV
                    ltac:(destruct hd_stk_ge as (_ & _ & _ & H & _); exact H) ltac:(lia)
                    ltac:(apply Z.eqb_eq; vm_compute; reflexivity))).
      + intros [ri g2] d2 st2 ms2 HQ (kept & HR2 & FRK) OK2 SCH2 CFG2 ALC SW2.
        unfold gz_w_post in HQ.
        destruct HQ as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m2 & LBL2
                        & -> & CP2 & BK2 & LK2 & WH2).
        destruct HR2 as ((W2 & P2 & SF2 & ES2) & RS2 & SK2 & PO2 & HV2). cbn [fst snd] in *.
        destruct (hd_frame_keep ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B T m1 st1 d1 LBL1 g1 fc1 _ st2 d2 m2 LBL2 fc'
                    INV (fun a H => H) CP2) as (FR2 & ST2 & MI2).
        assert (FRESH : forall b', In b' (gz_blks g2) -> In b' (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b')
          by (intros b' Hb'; exact (FRK b' (Permutation_in _ P2 Hb'))).
        pose proof (hd_step ra sp tp s0 s1 s2 s3 s4 m st d LB LBL p g lo B fc T (T - 7) m1 st1 d1 LBL1 g1 fc1
                      (gzfp (Lof d1 LBL1) p g1) m2 m2 st2 d2 LBL2 g2 fc' CPRE0 INV CP2 BK2 LK2 OK2 (fun a H => H)
                      (fun x _ _ => eq_refl) (wmono_refl psegsS m2) MI2 FR2 ST2 WH2 SF2 FRESH SCH2 CFG2 (proj1 ALC)
                      ltac:(lia)) as INV2.
        assert (PB2 : gz_pos g2 + gz_skip g2 + gz_have g2 + r <= GZ_OFF_MAX) by (rewrite PO2, SK2, HV2; exact PB).
        assert (RIR : ri = -1 \/ (ri = 0 /\ gz_size g2 <> 0)) by (destruct RS2 as [(E & _) | E]; [left; exact E | right; exact E]).
        eapply implM_evt; [| intros ms' H'; exact H'].
        apply (GzVprintfWalkP.gzv_after_m1_machine 0x70 0x78 sp gp tp t0' t1' t2' a0 a2 (Z_to_bv 64 ri) b1 b2 b3 b4 b5 b6
                 b7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m2 ri);
          [left; split; reflexivity | rewrite unsigned_lit_wrap; reflexivity | lia | |].
        * intros RI a1'. subst ri.
          unfold hd_k2. cbv beta iota. change (-1 =? -1) with true. cbv iota.
          exact (hd_ret_err ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d LB LBL p g lo B (T - 7) m2 st2 d2 LBL2
                   g2 fc' (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x70)) t0' t1' t2' a0 a2 (Z_to_bv 64 (-1)) a1' b2 b3 b4 b5 b6
                   b7 a1 w3 w4 t3' t4' t5' t6' F' INV2 Hp Ha0).
        * intros RI a1'.
          destruct RIR as [E | (E & SZ2)]; [exfalso; exact (RI E) |].
          unfold hd_k2. cbv beta iota. rewrite (proj2 (Z.eqb_neq _ _) RI). cbv iota.
          exact (hd_zseg ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt
                   slots args ps r canary (T - 7) m2 st2 d2 LBL2 g2 fc' (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x70)) t0' t1'
                   t2' (Z_to_bv 64 ri) a1' b2 b3 b4 b5 b6 b7 w3 w4 t3' t4' t5' t6' F' PRE0 HC INV2 ltac:(lia) SZ2 PB2).
    -  
      intros a0' SZNZ.
      apply (hd_zl_eqrun _ (hd_k2 (concat ps) r (0, g1))).
      { unfold hd_k1, hd_i. replace (gz_size g1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact SZNZ).
        reflexivity. }
      unfold hd_k2. cbv beta iota. change (0 =? -1) with false. cbv iota.
      exact (hd_zseg ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots
               args ps r canary T m1 st1 d1 LBL1 g1 fc1 (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x60)) u0 u1 u2 a0' c1 c2 c3 c4
               c5 c6 c7 w3 w4 u3 u4 u5 u6 F1 PRE0 HC INV ltac:(lia) SZNZ PB).
  Qed.

   
  Theorem gzv_head_ok : gzv_head_stmt SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS str_out RATPS
                          prelro0S rclientS gz_defrep gz_infrep gz_rhinv GZERROR_STACK_S.
  Proof using RHB SCF SCB RHH RXH PRH APX RPX RPC RCA TLC RHT BMI LOOKUP FDH FIH RTR RWK RLS RRS RCB BMK RND PRR RPB RCF
    FPK RHF RPS RXF RHP RHI GZ_RHEAP_SSP0 HERR HINIT HZERO HCOMP RWD SWD TSB.
    unfold gzv_head_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB
      LBL p g lo B A VA fmt slots args ps r canary PRE0 HC0.
    assert (HC : hd_cont ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 m d LB LBL p g lo B A VA fmt slots
                   args ps r canary) by exact HC0.
    clear HC0.
    pose proof PRE0 as (Ha0 & Hp & _ & _ & AH & CPRE0 & FMT & FMTB & _ & _ & _ & _ & _ & _ & _ & _ & _ & ARGS & PP & POSB
                        & _).
    assert (BO : GzWrite_m.byte_list (concat ps))
      by exact (hd_pieces_bl fmt args ps r FMTB (hd_args_ok _ _ _ _ _ _ _ _ _ ARGS) PP).
    pose proof AH as ((REP0 & RD0 & WR0) & IH0).
    pose proof REP0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & Hself & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg & Hrest & Hbf & Hmd & Hap).
    pose proof CPRE0 as ((HR0 & HL0 & HND0 & _ & _ & (HSYS0 & HSTK0 & _ & HMI0 & _ & _) & _)
                         & (HTPE0 & _ & HRA0 & _ & _ & _ & _ & _ & _ & HANT0 & _)).
    destruct hd_stk_ge as (D48 & DE48 & _).
    destruct (hd_stk48 _ _ _ _ _ _ _ _ _ _ _ _ _ D48 CPRE0) as (LO0 & LO48 & LOA & SPB & SP16).
    pose proof (@ATOP_hi rc) as HAT. unfold ATOP_MAX in HAT.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    assert (TV : GzVprintfS.GZVPRINTF_TICKS_S = 33) by reflexivity.
    assert (FPB : forall a, gzfp (Lof d LBL) p g a -> 0 <= a < ATOP)
      by (intros a Ha; exact (hd_fp_below st LB LBL m _ p g a HR0 IH0 Hself Ha)).
    assert (P248 : 0 <= p /\ p + 248 <= ATOP).
    { assert (Hp1 : gzfp (Lof d LBL) p g p) by (left; lia).
      assert (Hp2 : gzfp (Lof d LBL) p g (p + 247)) by (left; lia).
      pose proof (FPB p Hp1). pose proof (FPB (p + 247) Hp2). lia. }
    destruct Hrg as (_ & _ & MO & _ & _ & _ & _ & _ & _ & AG & _ & _ & _ & _ & _ & _ & _ & _ & ER & _).
    assert (AGREE : forall m' : mem, munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m' ->
                      forall a, gzfp (Lof d LBL) p g a -> m' (wa a) = m (wa a)).
    { intros m' MU a Ha. pose proof (FPB a Ha). apply MU. rewrite wa_unsigned by lia. cbn [Frame.outside].
      split; [lia | exact I]. }
    destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))) eqn:REF.
    -  
      assert (RP : gz_mode g <> GZ_WRITE \/ (gz_err g <> 0 /\ gz_again g = 0)).
      { apply orb_true_iff in REF. destruct REF as [R | R].
        - left. apply negb_true_iff, Z.eqb_neq in R. exact R.
        - right. apply andb_true_iff in R. destruct R as [R1 R2]. apply negb_true_iff, Z.eqb_neq in R1.
          apply Z.eqb_eq in R2. split; [exact R1 | exact R2]. }
      unfold gzvprintf_x. rewrite REF. cbv beta iota.
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsS _ ZHooksD.G0 _ d st _ _)). apply implM_ret.
      apply (GzVprintfWalkP.gzv_refuse_machine ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 lo);
        [exact Ha0 | exact Hp | lia | exact Hc | exact LP1 | exact LP2 | exact LZ1 | exact LZ2 | exact MO | exact ER
        | exact AG | exact HSTK0 | exact LO0 | exact LO48 | exact SPB | exact SP16 | left; lia | exact HMI0 | exact RP |].
      intros a3' a4' m' MU WM MI' STK'.
      unfold GzVprintfS.gzv_post.
      exists t0, t1, t2, a1, a2, a3', a4', a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
      split; [reflexivity |].
      split.
      { apply (cpf STK GzVprintfS.GZVPRINTF_TICKS_S m st d LB LBL ra sp tp fc lo B (bv_unsigned sp - 48) m' _ CPRE0);
          [lia | exact MU | exact WM | exact MI' | exact STK']. }
      split; [intros x e He; left; exact He |].
      split; [intros x e k _ _ Hk; exact (BMI _ _ _ _ Hk) |].
      exact (hd_ahandle_agree m m' d LBL p g AH WM (AGREE m' MU)).
    -  
      assert (MW : gz_mode g = GZ_WRITE).
      { apply orb_false_iff in REF. destruct REF as [R1 _]. apply negb_false_iff, Z.eqb_eq in R1. exact R1. }
      assert (HE : gz_err g = 0 \/ gz_again g <> 0).
      { apply orb_false_iff in REF. destruct REF as [_ R2]. apply andb_false_iff in R2. destruct R2 as [R | R].
        - left. apply negb_false_iff, Z.eqb_eq in R. exact R.
        - right. apply Z.eqb_neq in R. exact R. }
      destruct (WR0 MW) as (HV0 & WI0).
      assert (WH0 : whandle m d LBL p g) by exact (conj MW (conj REP0 (conj HV0 (conj WI0 IH0)))).
      pose proof WI0 as (W0 & H1360).
      apply (hd_zl_eqrun _ (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g Z_OK None)
                                        (fun g1 => hd_k1 (concat ps) r g1 hk))).
      { cbv beta. rewrite (hd_split (ZHooksS.hooksS ZHooksD.G0) g (concat ps) r REF). reflexivity. }
      eapply implM_evt; [| intros ms' H'; exact H'].
      apply (GzVprintfWalkP.gzv_to_error_machine ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 lo);
        [exact Ha0 | exact Hp | lia | exact Hc | exact LP1 | exact LP2 | exact LZ1 | exact LZ2 | exact MO | exact ER
        | exact AG | exact HSTK0 | exact LO0 | exact LO48 | exact SPB | exact SP16 | left; lia | exact HMI0 | exact MW
        | exact HE |].
      intros a3' a4' m1 MU1 WM1 MI1 ST1 FR1 HC1.
       
      assert (WH1 : whandle m1 d LBL p g) by exact (twa m m1 d LBL p g WH0 WM1 (AGREE m1 MU1)).
      assert (STK1 : stk psegsS m1 lo (bv_unsigned sp)).
      { pose proof (stk_release psegsS m1 lo _ _ ST1 FR1 ltac:(lia)) as H. cbn [cells_size csize Nat.add] in H.
        replace (bv_unsigned sp - 48 + Z.of_nat 48) with (bv_unsigned sp) in H by lia. exact H. }
      assert (CP1 : cpost sp tp LB LBL (fun a => gzfp (Lof d LBL) p g a \/ gzfp (Lof d LBL) p g a) lo m st d m1 LBL fc B).
      { apply (cpf STK GzVprintfS.GZVPRINTF_TICKS_S m st d LB LBL ra sp tp fc lo B (bv_unsigned sp - 48) m1 _ CPRE0);
          [lia | exact MU1 | exact WM1 | exact MI1 | exact STK1]. }
      assert (XL : forall a, gzfp (Lof d LBL) p g a \/ gzfp (Lof d LBL) p g a -> gz_in_blks (LB ++ LBL) a)
        by (intros a [H | H]; exact (hd_fp_blks LB LBL _ p g a IH0 Hself H)).
      assert (TLX : forall i, 0 <= i < 8 ->
                      ~ (gzfp (Lof d LBL) p g (bv_unsigned tp - 48 + i) \/ gzfp (Lof d LBL) p g (bv_unsigned tp - 48 + i))).
      { intros i Hi HX. apply (RHT st (LB ++ LBL) m _ HR0 (XL _ HX)). rewrite <- HTPE0. lia. }
      assert (CPRE1 : cpre STK GzVprintfS.GZVPRINTF_TICKS_S m1 st d LB LBL ra sp tp fc lo B).
      { apply (cpn STK GzVprintfS.GZVPRINTF_TICKS_S STK GzVprintfS.GZVPRINTF_TICKS_S m st d LB LBL ra ra sp tp fc lo B _ st d
                 m1 LBL fc CPRE0 CP1 XL TLX); [lia | exact HRA0 | reflexivity | reflexivity | lia | exact HANT0]. }
      assert (INV0 : hd_inv ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B GzVprintfS.GZVPRINTF_TICKS_S m1 st d LBL g fc).
      { split; [exact FR1 |]. split; [exact ST1 |]. split; [exact WH1 |]. split; [exact CP1 |].
        split; [intros x e He; left; exact He |]. split; [intros x e k _ _ Hk; exact (BMI _ _ _ _ Hk) |].
        split; [intros a H; left; exact H |]. split; [lia |]. split; [reflexivity |]. split; [reflexivity | exact CPRE1]. }
      assert (S0 : gz_s32 Z_OK) by (unfold gz_s32; split; [apply Z.leb_le | apply Z.ltb_lt]; reflexivity).
      assert (SM : gz_s32 Z_MEM_ERROR) by (unfold gz_s32; split; [apply Z.leb_le | apply Z.ltb_lt]; reflexivity).
      pose proof WH1 as (_ & REP1 & _).
      apply (esn (fun g1 hk => hd_k1 (concat ps) r g1 hk) Z_OK None 11 11 (fun g1 => gz_blks g1) (fun _ _ _ => True) 48 m1
               st d LB LBL (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x60)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 a0 a2
               a0 (Z_to_bv 64 0) (Z_to_bv 64 0) a3' a4' a5 a6 a7 a1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B
               (bv_unsigned sp) p g [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] _).
      + exact (hd_callee_pre ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B _ m1 st d LBL g fc GZERROR_STACK_S
                 GzOpenS.GZERROR_TICKS (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x60)) INV0 DE48
                 ltac:(unfold GzOpenS.GZERROR_TICKS; lia)
                 ltac:(apply Z.eqb_eq; vm_compute; reflexivity)).
      + rewrite unsigned_lit; [reflexivity | lia].
      + exact FR1.
      + reflexivity.
      + intros a Ha. split.
        * intros HX. pose proof (FPB a (hd_errx_fp _ p g LBL a IH0 HX)). lia.
        * exact (fnx STK GzVprintfS.GZVPRINTF_TICKS_S 48 m st d LB LBL ra sp tp fc lo B D48 CPRE0 a ltac:(lia)).
      + exact Ha0.
      + vm_compute. reflexivity.
      + exact S0.
      + rewrite unsigned_lit; [reflexivity | lia].
      + destruct W0 as (_ & _ & _ & HPO). exact HPO.
      + exact REP1.
      + destruct IH0 as (ND & IN & ID). split; [exact ND |]. split; [| exact ID].
        intros b Hb. destruct (IN b Hb) as (k & Lk & Ik). exists k. split; [exact Lk | apply in_or_app; right; exact Ik].
      + destruct W0 as (_ & HX & _). exact HX.
      + exact (SysCellsP.sys_cells_wf psegsS SYS_B m _ HSYS0).
      + intros g1 kept (Pk & alloc & E1). subst g1.
        apply (hd_k1_run _ _ _ _ (HVW.vw_error_m_wokw g Z_OK None alloc W0) (Permutation_refl _)); [| exact BO].
        destruct (HVW.vw_error_m_err g Z_OK None alloc) as [-> | ->]; [exact S0 | exact SM].
      + intros g1. exact (hd_k1_lfr (concat ps) r g1).
      + intros g1 d1 st1 m2 LBL1 F1 fc1 t0' t1' t2' a0' a1' a2' a3'' a4'' a5' a6' a7' t3' t4' t5' t6' (alloc & EG1) FRG
          CPe BKe LKe LKE1 REP2 IH2 FR2 Esch1 Ecfg1 ALC1 SYS1 ERR1 OLDK1 FRESH1.
        assert (GM : gz_mode g1 = gz_mode g) by (rewrite EG1; destruct alloc; reflexivity).
        assert (GH : gz_have g1 = gz_have g) by (rewrite EG1; destruct alloc; reflexivity).
        assert (GI : gz_in g1 = gz_in g) by (rewrite EG1; destruct alloc; reflexivity).
        assert (GS : gz_size g1 = gz_size g) by (rewrite EG1; destruct alloc; reflexivity).
        assert (GN : gz_next_in g1 = gz_next_in g) by (rewrite EG1; destruct alloc; reflexivity).
        assert (SF1 : gz_self g1 = gz_self g) by (rewrite EG1; apply HVW.vw_error_m_self).
        assert (W1 : HWW.gz_wokw g1) by (rewrite EG1; exact (HVW.vw_error_m_wokw g _ _ alloc W0)).
        assert (ES1 : gz_s32 (gz_err g1)) by (rewrite EG1; destruct (HVW.vw_error_m_err g Z_OK None alloc) as [-> | ->];
                                              [exact S0 | exact SM]).
        assert (PB1 : gz_pos g1 + gz_skip g1 + gz_have g1 + r <= GZ_OFF_MAX).
        { rewrite EG1. destruct (HVW.vw_error_m_psh g Z_OK None alloc) as (E1 & E2 & E3). rewrite E1, E2, E3. exact POSB. }
        pose proof CPe as ((MI2 & ST2 & _ & HR2 & LR2 & _) & _).
        rewrite unsigned_lit in ST2 by lia.
        pose proof CPRE1 as ((HR1 & _) & _).
        destruct Hself as (ks & Hks & HAs & HNs).
         
        assert (WH2 : whandle m2 d1 LBL1 p g1).
        { split; [rewrite GM; exact MW |]. split; [exact REP2 |]. split; [rewrite GH; exact HV0 |]. split; [| exact IH2].
          split; [exact W1 |]. intros SZ1. rewrite GS in SZ1.
          destruct WH1 as (_ & _ & _ & (_ & H1361) & _).
          destruct (H1361 SZ1) as (b & s & k & Hin & Hk & C1).
          exists b, s, k. split; [rewrite GI; exact Hin |]. split.
          - assert (Lk : ZHooksD.blk_lookup b (DState.d_blocks d) = Some (blk_id k, blk_size k))
              by exact (LOOKUP _ _ _ _ HL0 Hk).
            assert (NF : gz_msg_freed g <> Some b).
            { intros Hf. pose proof IH0 as (ND0 & _). apply NoDup_ListNoDup in ND0.
              unfold gz_msg_freed in Hf. destruct (gz_msg g) as [|b0 sm0] eqn:Em; [discriminate Hf|].
              destruct (gz_err g =? Z_MEM_ERROR); [discriminate Hf|]. injection Hf as Eb. subst b0.
              unfold gz_blks in ND0. rewrite Hin, Em in ND0. cbn [app] in ND0.
              apply NoDup_cons_iff in ND0 as [_ ND0]. apply NoDup_cons_iff in ND0 as [_ ND0].
              apply NoDup_cons_iff in ND0 as [NI _]. apply NI. apply in_or_app. right. left. reflexivity. }
            pose proof (LKE1 b _ Lk NF) as Lk1.
            pose proof (LKe b _ k Lk Lk1 Hk) as Ik1.
            assert (NDI1 : List.NoDup (map blk_id LBL1)).
            { pose proof (RND st1 _ m2 HR2) as NDI. rewrite map_app in NDI. exact (List.NoDup_app_remove_l _ _ NDI). }
            apply (BMK (DState.d_blocks d) LBL (DState.d_blocks d1) LBL1 b k HL0 LR2 NDI1 Hk); [| exact Ik1].
            rewrite Lk1, Lk. reflexivity.
          - rewrite GN.
            apply (kbl st LB LBL (Z_to_bv 64 (bv_unsigned sp - 48)) tp _ lo m1 st1 d1 m2 LBL1 fc1 B (p + 136) _ CPe HR1
                     HTPE0); [| exact C1].
            intros a Ha. cbn [cells_size csize c8] in Ha. split.
            + exists ks. split; [apply in_or_app; right; exact (BMI _ _ _ _ Hks) | clear - Ha HAs HNs; lia].
            + unfold GzOpenS.gz_error_x. intros [H | [H | (b' & Hf & (b'' & k' & Hb'' & Lk' & Hk'))]];
                [clear - H Ha; lia | clear - H Ha; lia |].
              destruct Hb'' as [Eb | []]. subst b''.
              assert (Hown : In b' (gz_owned g)).
              { unfold gz_msg_freed in Hf. destruct (gz_msg g) as [|b0 sm0] eqn:Em; [discriminate Hf|].
                destruct (gz_err g =? Z_MEM_ERROR); [discriminate Hf|]. injection Hf as <-.
                exact (in_owned_msg g b0 sm0 Em). }
              pose proof (Hap b' k' Hown Lk') as APt. clear - APt Hk' Ha. lia. }
        assert (INV1 : hd_inv ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B 32 m2 st1 d1 LBL1 g1 fc1).
        { apply (hd_step ra sp tp s0 s1 s2 s3 s4 m st d LB LBL p g lo B fc GzVprintfS.GZVPRINTF_TICKS_S 32 m1 st d LBL g fc
                   (GzOpenS.gz_error_x (Lof d LBL) p g) m2 m2 st1 d1 LBL1 g1 fc1 CPRE0 INV0 CPe BKe LKe OLDK1
                   (fun a H => hd_errx_fp _ p g LBL a IH0 H) (fun x _ _ => eq_refl) (wmono_refl psegsS m2) MI2 FR2 ST2
                   WH2 SF1 FRESH1 Esch1 Ecfg1 (proj1 ALC1)).
          unfold GzOpenS.GZERROR_TICKS in ALC1. lia. }
        exact (hd_iseg ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots
                 args ps r canary 32 m2 st1 d1 LBL1 g1 fc1 t0' t1' t2' a0' a1' a2' a3'' a4'' a5' a6' a7' s3 s4 t3' t4' t5'
                 t6' F1 PRE0 HC INV1 ltac:(lia) ES1 PB1).
  Qed.
End GzVprintfHead.
