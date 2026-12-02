(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainExport. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Cells Step Frame Arr InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ExitAS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require UnregAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pBase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pStk. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pShd. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pImg2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pKb.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_j2pShz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Lemma ro_rw_cells : forall m A bs, bytes_at asegs m A bs ->
  forallb (fun i => img_wr (A + Z.of_nat i)) (seq 0 (length bs)) = true -> rw_cells asegs m A [CB (length bs) bs].
Proof.
  intros m A bs HB HW. pose proof HB as (B0 & B1 & B2). split; [split|].
  - cbn. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact HB.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|]. intros i Hi.
    rewrite forallb_forall in HW. specialize (HW (Z.to_nat i) ltac:(apply in_seq; lia)).
    replace (A + Z.of_nat (Z.to_nat i)) with (A + i) in HW by lia.
    unfold img_wr in HW. unfold wview in HW |- *.
    destruct (m (wa (A + i))) as [b|]; [discriminate|].
    destruct (find_segment _ _ 1) as [seg|]; [|discriminate].
    match goal with |- ?t <> None => destruct t end; [discriminate | discriminate HW].
Qed.

Definition udesc_cells (G : Z) (g : Z * Z * Z * Z) : list cell :=
  let '(beg, size, szr, odr) := g in
  [C8 (Z_to_bv 64 beg); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 szr); CB 32 (kbytes (G + 24) 32); C8 (Z_to_bv 64 odr)].
Fixpoint udescs_ok (G : Z) (gs : list (Z * Z * Z * Z)) : bool :=
  match gs with
  | [] => true
  | g :: gs' => kbytes_ok G (cells_bytes (udesc_cells G g)) && (0 <=? G) && (G + 64 <=? 2 ^ 64) && udescs_ok (G + 64) gs'
  end.

Section JX.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.

  Ltac jk' := jk en inp w V m mo J.
  Ltac jconj := repeat (match goal with |- _ /\ _ => split end).

  Lemma j_tid : rw_cells psegsAUS m ExitKitSAU.EX_TID [C4 (Z_to_bv 64 (V 44%nat))].
  Proof. exact (j_find en inp w V m mo J (MCell (ZLit ExitKitSAU.EX_TID) 4 (ZV 44)) ltac:(vm_compute; reflexivity)). Qed.

  Lemma j_guard : rw_cells psegsAUS m ssp_guard [C8 (Z_to_bv 64 (V 45%nat))].
  Proof.
    pose proof (j_find en inp w V m mo J (MRo (ZLit ssp_guard) 8 (ZV 45)) ltac:(vm_compute; reflexivity)) as H.
    cbn [mfact_ok zv] in H.
    apply (rw_cells_recast asegs m _ [CB 8 (word_to_le_bytes 8 (Z_to_bv 64 (V 45%nat)))]).
    - change 8%nat with (length (word_to_le_bytes 8 (Z_to_bv 64 (V 45%nat)))) at 1.
      apply ro_rw_cells; [exact H | vm_compute; reflexivity].
    - cbn; repeat split; exact I.
    - reflexivity.
    - reflexivity.
  Qed.

  Local Ltac jx T := lazymatch goal with
         | |- exists t, 0 < t < _ /\ _ => exists (V 44%nat); split; [exact T | exact j_tid]
         | |- stderr_file _ => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StderrW0A.stderr_wfile0A_file _ (j_amp_stderr en inp w V m mo J))
         | |- exists _ : word, rw_cells _ _ ?A _ =>
             first [ exists (Z_to_bv 64 (V 45%nat)); exact j_guard
                   | exists (Z_to_bv 64 (kval A 8)); jk' ]
         | |- _ => unfold ExitKitSAU.stdin_cellsSAU; jk'
         end.

  Lemma j_exit_cells : 0 < V 44%nat < 2 ^ 31 -> ExitKitSAU.exit_cellsSAU m.
  Proof.
    intros T. unfold ExitKitSAU.exit_cellsSAU, ExitKitSAU.atx_cellsSAU. jconj.
    try (only 1-4: jx T).
    try (only 1-4: jx T).
    try (only 1-4: jx T).
    try (only 1-4: jx T).
    try (only 1-4: jx T).
    all: jx T.
  Qed.

  Lemma j_udescs : forall gs G, udescs_ok G gs = true -> UnregAS.udescsSAU m G gs.
  Proof.
    induction gs as [|[[[beg size] szr] odr] gs IH]; intros G H; [exact I|].
    cbn [udescs_ok] in H. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3].
    apply andb_prop in H as [H1 H2]. apply Z.leb_le in H2. apply Z.leb_le in H3.
    split; [|exact (IH _ H4)].
    exists (kbytes (G + 24) 32).
    apply (j_kcells en inp w V m mo J); [ | | exact H1 | exact H2 | ].
    - cbn. repeat split; try exact I; try (rewrite kbytes_length; reflexivity).
    - cbn [cells_bytes cbytes cells_size csize]. rewrite !length_app, !kbytes_length.
      rewrite !length_le8. reflexivity.
    - cbn [cells_bytes cbytes]. rewrite !length_app, !kbytes_length, !length_le8. cbn. lia.
  Qed.

  Lemma ud_step : forall beg size szr odr gs G,
      (exists j, rw_cells psegsAUS m G [C8 (Z_to_bv 64 beg); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 szr);
                                     CB 32 j; C8 (Z_to_bv 64 odr)]) ->
      UnregAS.udescsSAU m (G + 64) gs -> UnregAS.udescsSAU m G ((beg, size, szr, odr) :: gs).
  Proof. intros beg size szr odr gs G H1 H2. split; [exact H1 | exact H2]. Qed.

  Lemma ud_app : forall l1 l2 G, UnregAS.udescsSAU m G l1 ->
      UnregAS.udescsSAU m (G + 64 * Z.of_nat (length l1)) l2 -> UnregAS.udescsSAU m G (l1 ++ l2).
  Proof.
    induction l1 as [|[[[beg size] szr] odr] l1 IH]; intros l2 G H1 H2.
    - cbn [app length] in *. replace (G + 64 * Z.of_nat 0) with G in H2 by lia. exact H2.
    - cbn [app UnregAS.udescsSAU length] in *. destruct H1 as [H0 H1]. split; [exact H0|].
      apply IH; [exact H1|]. replace (G + 64 + 64 * Z.of_nat (length l1)) with (G + 64 * Z.of_nat (S (length l1))) by lia.
      exact H2.
  Qed.

  Lemma ud_skip : forall n l G, (n + 20 <= length l)%nat ->
      UnregAS.udescsSAU m (G + 64 * Z.of_nat n) (firstn 20 (skipn n l)) ->
      UnregAS.udescsSAU m (G + 64 * Z.of_nat (n + 20)) (skipn (n + 20) l) ->
      UnregAS.udescsSAU m (G + 64 * Z.of_nat n) (skipn n l).
  Proof.
    intros n l G Hn H1 H2. rewrite <- (firstn_skipn 20 (skipn n l)). apply ud_app; [exact H1|].
    rewrite firstn_length_le by (rewrite length_skipn; lia). rewrite skipn_skipn.
    replace (20 + n)%nat with (n + 20)%nat by lia.
    replace (G + 64 * Z.of_nat n + 64 * Z.of_nat 20) with (G + 64 * Z.of_nat (n + 20)) by lia. exact H2.
  Qed.

  Local Ltac uchunk :=
    lazymatch goal with |- UnregAS.udescsSAU _ _ ?L => let l := eval vm_compute in L in change L with l end;
    repeat (apply ud_step;
      [ eexists;
        lazymatch goal with
        | |- rw_cells _ _ ?A (_ :: _ :: _ :: CB _ ?j :: _) =>
            let b := eval vm_compute in (img_bytes (A + 24) 32) in unify j b
        end;
        apply (j_img_cells en inp w V m mo J);
        [ vm_compute; reflexivity | vm_compute; reflexivity
        | cbn [cells_wf cell_wf]; repeat (match goal with |- _ /\ _ => split end); first [exact I | reflexivity]
        | vm_compute; reflexivity | vm_compute; intro; discriminate | vm_compute; intro; discriminate ]
      | ]);
    exact I.

  Lemma ud_R0_c0 : UnregAS.udescsSAU m (AddrAUS.sec_asan_globals_lo + 64 * Z.of_nat 0) (firstn 20 (skipn 0 UnregAS.UDESCS_SAU_R0)).
  Proof. uchunk. Qed.
  Lemma ud_R0_c20 : UnregAS.udescsSAU m (AddrAUS.sec_asan_globals_lo + 64 * Z.of_nat 20) (firstn 20 (skipn 20 UnregAS.UDESCS_SAU_R0)).
  Proof. uchunk. Qed.
  Lemma ud_R0_c40 : UnregAS.udescsSAU m (AddrAUS.sec_asan_globals_lo + 64 * Z.of_nat 40) (firstn 20 (skipn 40 UnregAS.UDESCS_SAU_R0)).
  Proof. uchunk. Qed.
  Lemma ud_R0_c60 : UnregAS.udescsSAU m (AddrAUS.sec_asan_globals_lo + 64 * Z.of_nat 60) (firstn 20 (skipn 60 UnregAS.UDESCS_SAU_R0)).
  Proof. uchunk. Qed.
  Lemma ud_R0_c80 : UnregAS.udescsSAU m (AddrAUS.sec_asan_globals_lo + 64 * Z.of_nat 80) (firstn 20 (skipn 80 UnregAS.UDESCS_SAU_R0)).
  Proof. uchunk. Qed.
  Lemma ud_R0_c100 : UnregAS.udescsSAU m (AddrAUS.sec_asan_globals_lo + 64 * Z.of_nat 100) (firstn 20 (skipn 100 UnregAS.UDESCS_SAU_R0)).
  Proof. uchunk. Qed.
  Lemma ud_R0_c120 : UnregAS.udescsSAU m (AddrAUS.sec_asan_globals_lo + 64 * Z.of_nat 120) (firstn 20 (skipn 120 UnregAS.UDESCS_SAU_R0)).
  Proof. uchunk. Qed.
  Lemma ud_R0_c140 : UnregAS.udescsSAU m (AddrAUS.sec_asan_globals_lo + 64 * Z.of_nat 140) (firstn 20 (skipn 140 UnregAS.UDESCS_SAU_R0)).
  Proof. uchunk. Qed.
  Lemma ud_R0_c160 : UnregAS.udescsSAU m (AddrAUS.sec_asan_globals_lo + 64 * Z.of_nat 160) (firstn 20 (skipn 160 UnregAS.UDESCS_SAU_R0)).
  Proof. uchunk. Qed.
  Lemma ud_R0_c180 : UnregAS.udescsSAU m (AddrAUS.sec_asan_globals_lo + 64 * Z.of_nat 180) (firstn 20 (skipn 180 UnregAS.UDESCS_SAU_R0)).
  Proof. uchunk. Qed.
  Lemma ud_R0_c200 : UnregAS.udescsSAU m (AddrAUS.sec_asan_globals_lo + 64 * Z.of_nat 200) (firstn 20 (skipn 200 UnregAS.UDESCS_SAU_R0)).
  Proof. uchunk. Qed.
  Lemma ud_R0_c220 : UnregAS.udescsSAU m (AddrAUS.sec_asan_globals_lo + 64 * Z.of_nat 220) (firstn 20 (skipn 220 UnregAS.UDESCS_SAU_R0)).
  Proof. uchunk. Qed.
  Lemma ud_R0_c240 : UnregAS.udescsSAU m (AddrAUS.sec_asan_globals_lo + 64 * Z.of_nat 240) (skipn 240 UnregAS.UDESCS_SAU_R0).
  Proof. uchunk. Qed.

  Lemma ud_R0 : UnregAS.udescsSAU m AddrAUS.sec_asan_globals_lo UnregAS.UDESCS_SAU_R0.
  Proof.
    change UnregAS.UDESCS_SAU_R0 with (skipn 0 UnregAS.UDESCS_SAU_R0).
    replace AddrAUS.sec_asan_globals_lo with (AddrAUS.sec_asan_globals_lo + 64 * Z.of_nat 0) by lia.
    apply ud_skip; [rewrite UnregAS.UD_R0_len; lia | exact ud_R0_c0 |].
    apply ud_skip; [rewrite UnregAS.UD_R0_len; lia | exact ud_R0_c20 |].
    apply ud_skip; [rewrite UnregAS.UD_R0_len; lia | exact ud_R0_c40 |].
    apply ud_skip; [rewrite UnregAS.UD_R0_len; lia | exact ud_R0_c60 |].
    apply ud_skip; [rewrite UnregAS.UD_R0_len; lia | exact ud_R0_c80 |].
    apply ud_skip; [rewrite UnregAS.UD_R0_len; lia | exact ud_R0_c100 |].
    apply ud_skip; [rewrite UnregAS.UD_R0_len; lia | exact ud_R0_c120 |].
    apply ud_skip; [rewrite UnregAS.UD_R0_len; lia | exact ud_R0_c140 |].
    apply ud_skip; [rewrite UnregAS.UD_R0_len; lia | exact ud_R0_c160 |].
    apply ud_skip; [rewrite UnregAS.UD_R0_len; lia | exact ud_R0_c180 |].
    apply ud_skip; [rewrite UnregAS.UD_R0_len; lia | exact ud_R0_c200 |].
    apply ud_skip; [rewrite UnregAS.UD_R0_len; lia | exact ud_R0_c220 |].
    exact ud_R0_c240.
  Qed.

  Lemma ud_all : UnregAS.udescsSAU m AddrAUS.sec_asan_globals_lo UnregAS.UDESCS_SAU.
  Proof.
    unfold UnregAS.UDESCS_SAU.
    apply ud_app; [exact ud_R0|]. rewrite UnregAS.UD_R0_len.
    apply ud_app; [uchunk|].
    apply ud_app; [uchunk|].
    apply ud_app; [uchunk|].
    apply ud_app; [uchunk|].
    apply ud_app; [uchunk|].
    uchunk.
  Qed.

  Local Ltac ju := lazymatch goal with
         | |- UnregAS.udescsSAU _ _ _ => exact ud_all
         | |- exists _ : byte, rw_cells _ _ ?A _ =>
             let z := eval vm_compute in (kval A 1) in exists (Z_to_bv 8 z); jk'
         | |- wr_at _ _ ?A ?k => apply (A_j2pShz.j_wr en inp w V m mo J); [vm_compute; reflexivity | lia]
         | |- _ => jk'
         end.

  Lemma j_upre : UnregAS.UPRE_SAU m.
  Proof.
    unfold UnregAS.UPRE_SAU. jconj.
    try (only 1-3: ju).
    try (only 1-3: ju).
    try (only 1-3: ju).
    try (only 1-3: ju).
    try (only 1-3: ju).
    all: ju.
  Qed.
  Lemma j_locp_cell : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells DAUSImg.psegsAUS m (RTlsA.RATP_A - 48) [C8 (Z_to_bv 64 AciLocaleSAU.LOCP_SAU)].
  Proof.
    pose proof (j_find en inp w V m mo J (MCell (ZLit (RTlsA.RATP_A - 48)) 8 (ZLit AciLocaleSAU.LOCP_SAU))
                  ltac:(vm_compute; reflexivity)) as H.
    cbn [mfact_ok zv cellw] in H. exact (proj1 H).
  Qed.

  Lemma j_locp_slot0 : forall i, 0 <= i < 8 -> m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (AciLocaleSAU.LOCP_SAU + 40 + i)) = None.
  Proof.
    intros i Hi. pose proof (j_mf en inp w V m mo J) as H. apply Forall_app in H.
    apply (mimg_cover asegs V m _ (AciLocaleSAU.LOCP_SAU + 40) (AciLocaleSAU.LOCP_SAU + 48) (proj1 H));
      [vm_compute; reflexivity | lia].
  Qed.
End JX.
