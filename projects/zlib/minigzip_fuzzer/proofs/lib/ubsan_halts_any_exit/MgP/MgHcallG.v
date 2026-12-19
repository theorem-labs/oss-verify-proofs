(** * MgP.MgHcallG — HCALL and HMODELB for minigzip_fuzzer on lps #2049

    Mg3.MgS3J's [td_fuzz_one_j2_nl] at the TD record [MgP.MgKI.kinst MgP.MgKI.KI MgP.MgTdF.TDOF]: the record over
    lps's forced_only steps ([MgP.MgTdF.TDOF]) with [MgP.MgKI.KI] in every pre and post.  Each callee's fact at the
    instance ([K_gzread] .. [K_unlink_out]) is [MgP.MgKI.kinst_inG] of
    - the callee's fact at MgT.TdInst's [TDOW] (MgT.TdInstC for the four gz calls), lifted to [TDOF]
      ([MgP.MgTdF.TDOF_of_TDOW]); IN_NAME's unlink is [MgP.MgFoUnlink.tdoF_unlink_in];
    - the SALL fact of MgP.MgKI that keeps [KI] for that callee;
    - the open premises read from [KI]: the free lowest fd ([MgP.MgKI.free_of_nolive_but], [free_of_nolive]), the
      read walks ([Mg3.MgWalkT.res_read_in_fopen], [res_read_out0]) and the create walks ([cres_create_in],
      [cres_create_out]; a create that ends in [Fs.RParent] is answered by the hub) of IN_NAME and OUT_NAME, and
      the hub's verdict ([MgP.MgKI.hubb_read], [hubb_create_in], [hubb_create_out]).
    [hcall_mgK]: MgP.MgHrun's HCALL over [nstep_fo] for the file-system invariant [fs_sorted] and [Mg3.MgKpFs.KpFs];
    the call ends with lps's starting fd table ([MgP.MgKI.JF_end]).
    [prog_mg_model_ok_GB] / [prog_mg_s_model_ok_GB]: MgP.MgDriverB's [prog_r_model_okb] at [run_mg], unsealed /
    sealed; the start file system's [KpFs] is [Mg3.MgKpFs.KpFs_valid_image] (Run.valid_image, and the two launch
    clauses [links_off_proc_sysb] / [links_off_devb] as premises), and [prog_r_model_okb] takes [cwd_off_rootb].
    No Axiom, no Admitted. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling RelSpec RelSpecF
  Decode Image WalkSafe WalkDevKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_qz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzLib GzRead GzClose GzWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes GzioNodesFO GzioNodesFOB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg GzOpsMg GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MDriver MSafeFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgS5Sess MgS5Call MgGzLemmas
  MgWSess MgWWrite MgWFirst MgWClose MgWFail MgWFail2 MgWOpen MgWHok MgWFrame MgRFile MgRInv MgStdioF MgStdioR
  MgFsFacts MgS3TD MgS3U MgS3C MgS3T MgS3J MgKpFs MgWalkT.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require Import TdW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require TdInst TdInstC TdOpen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgTG Require TdOutB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg MgHrun MgMain MSafeFOB MgHrunB MgDriverB
  MgTdF MgFoUnlink MgKI.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation pIN := (bytes_of (sealZ IN_NAME)).
Local Notation pOUT := (bytes_of (sealZ OUT_NAME)).
Local Ltac vmr := vm_compute; reflexivity.

(** A SALL fact that keeps [KI], with any post before it. *)
Lemma sall_imp : forall {A} (s0 : GSt) (m : M GSt A) (P : A -> GSt -> Prop),
  SALL (fun s => s = s0) m (fun _ => KI) -> SALL (fun s => s = s0) m (fun a s => P a s -> KI s).
Proof. intros A s0 m P H. eapply SALL_mono; [exact H|]. intros a s Hk _. exact Hk. Qed.

Lemma mg_error_keep : forall msg s0, SALL (fun s => s = s0) (mg_error msg) (fun _ s => s = s0).
Proof. intros msg s0. unfold mg_error. apply stderr_fprintf_keep. Qed.

(** OUT_NAME's walk at a read word, under [KpFs]: modeled (Mg3.MgWalkT's [res_read_out0]). *)
Lemma unmod_rd_out : forall fs fl, open_word fl = 0 -> KpFs fs -> open_unmodeledb fs pOUT fl = false.
Proof. intros fs fl Hw K. apply TdOpen.unmod_of_res. unfold open_res. rewrite Hw. exact (res_read_out0 fs K). Qed.

(** The start file system: sorted (Fs.wf_fs) and [KpFs] (two launch clauses as premises). *)
Lemma fsok_start : forall inp, valid_input_either inp -> links_off_proc_sysb (in_fs inp) = true ->
  links_off_devb (in_fs inp) = true -> fs_sorted (in_fs inp) = true /\ KpFs (in_fs inp).
Proof.
  intros inp (_ & _ & Hvi & _) Hp Hd. split; [| exact (KpFs_valid_image inp Hvi Hp Hd)].
  destruct Hvi as (Hw & _). destruct Hw as (Hs & _). exact Hs.
Qed.

Section HcallG.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable strerror : Z -> list Z.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Local Notation hblk := TdInst.hblkW.
Local Notation ob := (oblk TdInst.hblkW).
Local Notation K := (kinst KI TDOF).
Local Notation TDK := (tdo K).
Local Notation fb f := (fst (mf_ptr f)).

Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Hypothesis SE : forall e, zlen (strerror e) < 2 ^ 62.
Hypothesis FIN1 : FIN1T.
Hypothesis FIN2 : FIN2T.
Hypothesis R2 : R2L.

Lemma F_of_W : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr) (P : A -> GSt -> Prop),
  tdo TdInst.TDOW O Inv m O' P -> tdo TDOF O Inv m O' P.
Proof. intros A O Inv m O' P H. exact (TDOF_of_TDOW O Inv m O' P H). Qed.

(** ** The callees' facts at the instance (Mg3.MgS3J's Section hypotheses at [K]) *)

Lemma K_gzread : forall (F x : list Z) (i : Fs.ino) (g : G) (s0 : GSt) (fd off : Z) (R : list Z),
  zlen F <= 4294967290 -> fmagic F -> (F <> [] -> r2_fit F x) -> (F <> [] -> istep_fit F) -> (F <> [] -> istep_prog F) ->
  rfile s0 fd i F off -> fd_rangeb fd = true -> rph fd F x g off R ->
  TDK (hblk g) (fun s => s = s0) (gzread gops gfuel (Some g) MG_BUFLENW) (fun r => ob (fst (fst r))) (fun _ _ => True).
Proof.
  intros F x i g s0 fd off R H1 H2 H3 H4 H5 H6 H7 H8.
  apply (kinst_inG KI TDOF) with (P := fun _ _ => True).
  - intros _. apply F_of_W. eapply TdInstC.C_gzread; eassumption.
  - intros HK. apply sall_imp. exact (gzread_KI vsnprintf gfuel F x i g s0 fd off R H2 H3 H4 H6 H8 HK).
  - intros a s H _. exact H.
Qed.

Lemma K_fread : forall (f : mfile) (s0 : GSt) (p : Fs.ino) (F : list Z) (pos : Z),
  rfF s0 f p F pos -> fd_rangeb (mf_fd f) = true ->
  TDK [] (fun s => s = s0) (mg_fread f MG_BUFLEN) (fun _ => []) (fun _ _ => True).
Proof.
  intros f s0 p F pos H1 H2. apply (kinst_inG KI TDOF) with (P := fun _ _ => True).
  - intros _. apply F_of_W. eapply TdInst.WTD_fread; eassumption.
  - intros HK. apply sall_imp. exact (fread_KI s0 f p F pos H1 HK).
  - intros a s H _. exact H.
Qed.

Lemma K_fwrite : forall (f : mfile) (s0 : GSt) (i : Fs.ino) (C bs : list Z),
  wfF s0 f i C -> fd_rangeb (mf_fd f) = true -> zlen bs <= 0x7ffff000 - FBUFSIZ ->
  TDK [] (fun s => s = s0) (mg_fwrite f bs) (fun _ => []) (fun _ _ => True).
Proof.
  intros f s0 i C bs H1 H2 H3. apply (kinst_inG KI TDOF) with (P := fun _ _ => True).
  - intros _. apply F_of_W. eapply TdInst.WTD_fwrite; eassumption.
  - intros HK. apply sall_imp. exact (at_KI s0 _ (mg_fwrite_KI f bs) HK).
  - intros a s H _. exact H.
Qed.

Lemma K_gzwrite : forall (g : G) (s0 : GSt) (iW : Fs.ino) (lv st : Z) (fed bs : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> WP iW lv st g s0 fed -> bytes_ok bs -> 0 < zlen bs < 2 ^ 31 ->
  zlen fed + zlen bs <= MG_MAXSIZE ->
  TDK (hblk g) (fun s => s = s0) (gzwrite gops gfuel (Some g) bs (zlen bs)) (fun r => ob (fst r)) (fun _ _ => True).
Proof.
  intros g s0 iW lv st fed bs H1 H2 H3 H4 H5 H6. apply (kinst_inG KI TDOF) with (P := fun _ _ => True).
  - intros _. apply F_of_W. eapply TdInstC.C_gzwrite; eassumption.
  - intros HK. apply sall_imp. exact (at_KI s0 _ (gzwrite_KI vsnprintf gfuel (Some g) bs (zlen bs)) HK).
  - intros a s H _. exact H.
Qed.

Lemma K_error : forall (msg : option (list Z)) (s0 : GSt), (forall l, msg = Some l -> zlen l < 2 ^ 62) ->
  TDK [] (fun s => s = s0) (mg_error msg) (fun _ => []) (fun _ _ => True).
Proof.
  intros msg s0 H1. apply (kinst_inG KI TDOF) with (P := fun _ _ => True).
  - intros _. apply F_of_W. eapply TdInst.WTD_error; eassumption.
  - intros HK. apply sall_imp. exact (keep_KI s0 _ (mg_error_keep msg s0) HK).
  - intros a s H _. exact H.
Qed.

Lemma K_stderr : forall (ps : list (list Z)) (s0 : GSt), Forall (fun p => zlen p < 2 ^ 62) ps ->
  TDK [] (fun s => s = s0) (stderr_fprintf ps) (fun _ => []) (fun _ _ => True).
Proof.
  intros ps s0 H1. apply (kinst_inG KI TDOF) with (P := fun _ _ => True).
  - intros _. apply F_of_W. eapply TdInst.WTD_stderr; eassumption.
  - intros HK. apply sall_imp. exact (keep_KI s0 _ (stderr_fprintf_keep s0 ps) HK).
  - intros a s H _. exact H.
Qed.

Lemma K_perror : forall (msg : list Z) (e : Z) (s0 : GSt), zlen msg < 2 ^ 62 -> zlen (strerror e) < 2 ^ 62 ->
  TDK [] (fun s => s = s0) (mg_perror strerror msg e) (fun _ => []) (fun _ _ => True).
Proof.
  intros msg e s0 H1 H2. apply (kinst_inG KI TDOF) with (P := fun _ _ => True).
  - intros _. apply F_of_W. eapply TdInst.WTD_perror; eassumption.
  - intros HK. apply sall_imp. exact (keep_KI s0 _ (mg_perror_keep s0 strerror msg e) HK).
  - intros a s H _. exact H.
Qed.

Lemma K_fclose_w : forall (f : mfile) (s0 : GSt) (i : Fs.ino) (C : list Z),
  wfF s0 f i C -> fd_rangeb (mf_fd f) = true ->
  TDK [fb f] (fun s => s = s0) (mg_fclose f) (fun _ => []) (fun r _ => r = 0).
Proof.
  intros f s0 i C H1 H2. apply (kinst_inG KI TDOF) with (P := fun r _ => r = 0).
  - intros _. apply F_of_W. eapply TdInst.WTD_fclose_w; eassumption.
  - intros HK. apply sall_imp. exact (at_KI s0 _ (mg_fclose_KI f) HK).
  - intros a s H _. exact H.
Qed.

Lemma K_fclose_r : forall (f : mfile) (s0 : GSt) (p : Fs.ino) (F : list Z) (pos : Z),
  rfF s0 f p F pos -> fd_rangeb (mf_fd f) = true -> mf_buf f = [] ->
  TDK [fb f] (fun s => s = s0) (mg_fclose f) (fun _ => []) (fun r _ => r = 0).
Proof.
  intros f s0 p F pos H1 H2 H3. apply (kinst_inG KI TDOF) with (P := fun r _ => r = 0).
  - intros _. apply F_of_W. eapply TdInst.WTD_fclose_r; eassumption.
  - intros HK. apply sall_imp. exact (at_KI s0 _ (mg_fclose_KI f) HK).
  - intros a s H _. exact H.
Qed.

Lemma K_gzclose_r : forall (g : G) (s0 : GSt),
  g_mode g = GZ_READ -> fd_rangeb (g_fd g) = true -> rzok g ->
  TDK (hblk g) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
      (fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None).
Proof.
  intros g s0 H1 H2 H3.
  apply (kinst_inG KI TDOF) with (P := fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None).
  - intros _. apply F_of_W. eapply TdInstC.C_gzclose_r; eassumption.
  - intros HK. pose proof (TdOpen.fd_rangeb_bounds _ H2) as Hb.
    exact (gzclose_r_KI vsnprintf gfuel g s0 H1 ltac:(lia) HK).
  - intros a s H _. exact H.
Qed.

Lemma K_gzclose_w : forall (g : G) (s0 : GSt) (iW : Fs.ino) (lv st : Z) (fed : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> bytes_ok fed -> WP iW lv st g s0 fed -> zlen fed <= MG_MAXSIZE ->
  TDK (hblk g) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
      (fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None).
Proof.
  intros g s0 iW lv st fed H1 H2 H3 H4 H5.
  assert (Hm : g_mode g <> GZ_READ).
  { pose proof H4 as H4'. apply WP_fd in H4'. destruct H4' as (_ & _ & Hmw). rewrite Hmw.
    intros E. vm_compute in E. discriminate E. }
  apply (kinst_inG KI TDOF) with (P := fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None).
  - intros _. apply F_of_W. eapply TdInstC.C_gzclose_w; eassumption.
  - intros HK. apply sall_imp. exact (at_KI s0 _ (gzclose_w_KI vsnprintf gfuel g Hm) HK).
  - intros a s H _. exact H.
Qed.

Lemma K_gzopen_r : forall (s0 : GSt), nolive s0 pOUT ->
  (forall e fs', open_target (gs_fs s0) pOUT 0 = Some (e, fs') ->
     exists i F, e = FdFile i (Z_to_bv 64 0) /\ fs_ino_data (gs_fs s0) i = gz_bytes F /\ zlen F < 2 ^ 62
                 /\ Forall (fun b => 0 <= b < 256) F) ->
  TDK [] (fun s => s = s0) (gzopen gops OUT_NAME [114; 98]) ob
      (fun r _ => forall g, r = Some g -> fd_rangeb (g_fd g) = true).
Proof.
  intros s0 Hnl HB.
  apply (kinst_inG KI TDOF) with (P := fun r _ => forall g, r = Some g -> fd_rangeb (g_fd g) = true).
  - intros HK. pose proof HK as (HJ & HP & _). apply F_of_W. apply TdInst.WTD_gzopen.
    + intros pm E. replace (parse_mode [114; 98] mode0) with (Some (pm_set_mode GZ_READ mode0)) in E by reflexivity.
      injection E as <-. split.
      * apply unmod_rd_out; [vmr| exact HP].
      * apply hubb_read. vmr.
    + intros pm _ _ e fs' E. destruct (HB e fs' E) as (i & F & -> & _). exists i. reflexivity.
    + exact (free_of_nolive s0 pOUT HJ Hnl).
  - intros HK. apply sall_imp. exact (gzopen_r_KI vsnprintf s0 HB HK).
  - intros a s H _. exact H.
Qed.

Lemma K_gzopen_w : forall (s0 : GSt) (k0 : word) (mode : list Z) (pm : gzmode),
  parse_mode mode mode0 = Some pm -> wmode_ok pm -> nolive_but k0 s0 pOUT ->
  TDK [] (fun s => s = s0) (gzopen gops OUT_NAME mode) ob
      (fun r _ => forall g, r = Some g -> fd_rangeb (g_fd g) = true).
Proof.
  intros s0 k0 mode pm Hpm Hwm Hnl.
  apply (kinst_inG KI TDOF) with (P := fun r _ => forall g, r = Some g -> fd_rangeb (g_fd g) = true).
  - intros HK. pose proof HK as (HJ & HP & _). apply F_of_W. apply TdInst.WTD_gzopen.
    + intros pm' E. rewrite Hpm in E. injection E as <-.
      destruct Hwm as (Hm & _ & Hc & Hx & Hn & _). rewrite Hm, Hc, Hx, Hn.
      replace (gz_oflag GZ_WRITE false false false) with (Z.lor FOPEN_W O_LARGEFILE) by vmr.
      split; [exact (TdOpen.unmod_of_cres _ _ _ (cres_create_out _ HP) ltac:(vmr))| exact (hubb_create_out s0 HP)].
    + intros pm' E Hrd. rewrite Hpm in E. injection E as <-. destruct Hwm as (Hm & _). rewrite Hm in Hrd.
      exfalso. vm_compute in Hrd. discriminate Hrd.
    + exact (free_of_nolive_but s0 k0 pOUT HJ Hnl).
  - intros HK. apply sall_imp. exact (gzopen_w_KI vsnprintf s0 mode pm Hpm Hwm HK).
  - intros a s H _. exact H.
Qed.

Lemma K_fopen_r : forall (s0 : GSt), nolive s0 pIN ->
  (forall e fs', open_target (gs_fs s0) pIN 0 = Some (e, fs') -> exists i, e = FdFile i (Z_to_bv 64 0)) ->
  TDK [] (fun s => s = s0) (mg_fopen (sealZ IN_NAME) false) (fun r => match r with inl f => [fb f] | inr _ => [] end)
      (fun r s => (forall f, r = inl f -> fd_rangeb (mf_fd f) = true)
                  /\ (forall e, r = inr e -> forall k, fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k)).
Proof.
  intros s0 Hnl HB.
  apply (kinst_inG KI TDOF) with
    (P := fun r s => (forall f, r = inl f -> fd_rangeb (mf_fd f) = true)
                     /\ (forall e, r = inr e -> forall k, fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k)).
  - intros HK. pose proof HK as (HJ & HP & _). apply F_of_W. apply TdInst.WTD_fopen.
    + vmr.
    + exact (TdOpen.unmod_of_res _ _ _ (res_read_in_fopen _ HP)).
    + apply hubb_read. vmr.
    + exact (free_of_nolive s0 pIN HJ Hnl).
  - intros HK. apply sall_imp. exact (fopen_r_KI s0 (sealZ IN_NAME) HK HB).
  - intros a s H _. exact H.
Qed.

Lemma K_fopen_w : forall (s0 : GSt) (k0 : word), nolive_but k0 s0 pIN ->
  TDK [] (fun s => s = s0) (mg_fopen (sealZ IN_NAME) true) (fun r => match r with inl f => [fb f] | inr _ => [] end)
      (fun r s => (forall f, r = inl f -> fd_rangeb (mf_fd f) = true)
                  /\ (forall e, r = inr e -> forall k, fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k)).
Proof.
  intros s0 k0 Hnl.
  apply (kinst_inG KI TDOF) with
    (P := fun r s => (forall f, r = inl f -> fd_rangeb (mf_fd f) = true)
                     /\ (forall e, r = inr e -> forall k, fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k)).
  - intros HK. pose proof HK as (HJ & HP & _). apply F_of_W. apply TdInst.WTD_fopen.
    + vmr.
    + exact (TdOpen.unmod_of_cres _ _ _ (cres_create_in _ HP) ltac:(vmr)).
    + exact (hubb_create_in s0 HP).
    + exact (free_of_nolive_but s0 k0 pIN HJ Hnl).
  - intros HK. apply sall_imp. exact (fopen_w_in_KI s0 HK).
  - intros a s H _. exact H.
Qed.

Lemma K_unlink_in : forall (s0 : GSt), nolive s0 pIN -> KpFs (gs_fs s0) ->
  TDK [] (fun s => s = s0) (g_unlinkatW (sealZ IN_NAME) 0) (fun _ => [])
      (fun _ s => (forall q e, fs_lookup (gs_fs s) q = Some e -> fs_lookup (gs_fs s0) q = Some e)
                  /\ (forall q j, fs_lookup (gs_fs s) q = Some (EFile j) -> fs_ino_data (gs_fs s) j = fs_ino_data (gs_fs s0) j)
                  /\ (forall i, open_target (gs_fs s0) pIN 0 = Some (FdFile i (Z_to_bv 64 0), gs_fs s0) ->
                      open_target (gs_fs s) pIN 0 = None)
                  /\ fs_lookup (gs_fs s) root = fs_lookup (gs_fs s0) root
                  /\ fs_lookup (gs_fs s) tmp_dir = fs_lookup (gs_fs s0) tmp_dir).
Proof.
  intros s0 Hnl HP0. pose proof HP0 as (Hr0 & Ht0 & Hd0 & _).
  apply (kinst_inG KI TDOF) with
    (P := fun _ s => ((forall q x, fs_lookup (gs_fs s) q = Some x -> fs_lookup (gs_fs s0) q = Some x)
                      /\ (forall q j, fs_lookup (gs_fs s) q = Some (EFile j) ->
                                      fs_ino_data (gs_fs s) j = fs_ino_data (gs_fs s0) j)
                      /\ gs_fds s = gs_fds s0 /\ gs_p s = gs_p s0)
                     /\ (forall i, open_target (gs_fs s0) pIN 0 = Some (FdFile i (Z_to_bv 64 0), gs_fs s0) ->
                                   open_target (gs_fs s) pIN 0 = None)).
  - intros _. apply (tdoF_unlink_in s0 Hnl Hr0 Ht0).
    intros dk E. pose proof (Hd0 _ _ E) as F. replace (in_dev_subtree kIN) with false in F by vmr. discriminate F.
  - intros HK. apply sall_imp. exact (unlink_in_KI s0 HK).
  - intros a s ((Hsh & Hdk & _ & _) & Hrm) (_ & (Hr & Ht & _) & _).
    split; [exact Hsh|]. split; [exact Hdk|]. split; [exact Hrm|].
    split; [rewrite Hr, Hr0; reflexivity| rewrite Ht, Ht0; reflexivity].
Qed.

Lemma K_unlink_out : forall (s0 : GSt), nolive s0 pOUT ->
  TDK [] (fun s => s = s0) (g_unlinkatW (sealZ OUT_NAME) 0) (fun _ => [])
      (fun _ s => (forall q e, fs_lookup (gs_fs s) q = Some e -> fs_lookup (gs_fs s0) q = Some e)
                  /\ (forall q j, fs_lookup (gs_fs s) q = Some (EFile j) -> fs_ino_data (gs_fs s) j = fs_ino_data (gs_fs s0) j)).
Proof.
  intros s0 Hnl.
  apply (kinst_inG KI TDOF) with
    (P := fun _ s => (forall q x, fs_lookup (gs_fs s) q = Some x -> fs_lookup (gs_fs s0) q = Some x)
                     /\ (forall q j, fs_lookup (gs_fs s) q = Some (EFile j) ->
                                     fs_ino_data (gs_fs s) j = fs_ino_data (gs_fs s0) j)
                     /\ gs_fds s = gs_fds s0 /\ gs_p s = gs_p s0).
  - intros HK. pose proof HK as (_ & (Hr0 & Ht0 & Hd0 & _) & _). apply F_of_W. apply TdInst.WTD_unlink.
    + vmr.
    + exact Hnl.
    + rewrite (gres_parent_tmp_dir (gs_fs s0) pOUT kp_cOUT ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) Hr0 Ht0).
      cbn [fst].
      destruct (fs_lookup (gs_fs s0) (child_key tmp_dir kp_cOUT)) as [[i| |dk|b]|] eqn:E; cbn; try exact I.
      pose proof (Hd0 _ _ E) as F. replace (in_dev_subtree (child_key tmp_dir kp_cOUT)) with false in F by vmr.
      discriminate F.
  - intros HK. apply sall_imp. exact (unlink_out_KI s0 HK).
  - intros a s (H1 & H2 & _) _. exact (conj H1 H2).
Qed.

(** ** One LLVMFuzzerTestOneInput at the instance *)

Theorem td_fuzz_one_K : forall d : list Z, bytes_ok d ->
  TDK [] (fun s => nolive s pIN /\ nolive s pOUT /\ KpFs (gs_fs s)) (mg_fuzz_one gops gfuel strerror d)
      (fun _ => []) (fun r s => r = 0 /\ nolive s pIN).
Proof.
  exact (td_fuzz_one_j2_nl vsnprintf gfuel strerror K SE hblk FIN1 FIN2 TdOutB.outb_ok R2 K_gzread K_fread K_fwrite
           K_gzwrite K_error K_stderr K_perror K_fclose_w K_fclose_r K_gzclose_r K_gzclose_w K_gzopen_r
           K_gzopen_w K_fopen_r K_fopen_w K_unlink_in K_unlink_out).
Qed.

Local Notation fsok := (fun FS : Fs.Fs => fs_sorted FS = true /\ KpFs FS).

(** MgP.MgHrun's HCALL over [nstep_fo]: from lps's starting fd table and a file system with [fsok], back to them. *)
Theorem hcall_mgK : forall Y d, Forall (fun b => 0 <= b < 256) d ->
  mspec_fo (hinvM fsok Y) (mg_fuzz_one gops gfuel strerror d) (fun rc s mo => hinvM fsok Y s mo /\ (rc = 0 \/ rc = -1)).
Proof.
  intros Y d Hd. pose proof (td_fuzz_one_K d Hd Y) as H. cbn [app] in H.
  eapply mspec_fo_conseq; [exact H| |].
  - intros s mo (Ho & Hk & Hnd & Hso & HP). split; [split|].
    + split; [exact (nolive_md0 s _ Hk)| split; [exact (nolive_md0 s _ Hk)| exact HP]].
    + split; [exact (JF_md0 s Hk)| split; [exact HP| exact Hso]].
    + split; [exact Ho|]. split; [exact Hnd| split; [exact Hso| exact (chan_md0 s Hk)]].
  - intros r s mo (((Er & Hni) & (HJ & HP & HS)) & Ho & (Hnd & Hfs & Hc)). split; [| left; exact Er].
    split; [exact Ho|]. split; [exact (JF_end s _ HJ Hni Hc)| split; [exact Hnd| exact (conj HS HP)]].
Qed.

Variable rstage : Z.
Variable out : list Z -> Monad.M GSt unit.
Hypothesis OUT : forall X F FS l, (l = [48; 10] \/ l = [45; 49; 10]) ->
  mspec_fo (own_k X F FS) (out l) (fun _ => own_k X F FS).

(** HMODELB at [nstep_fo_b] (MgP.MgDriverB's [prog_r_model_okb] at [run_mg]). *)
Theorem prog_mg_model_ok_GB : forall segs pc ph lim en inp,
  segs_ok segs ->
  valid_entry (mkImage segs pc ph) en inp ->
  valid_input_either inp ->
  cwd_off_rootb (in_cwd inp) = true -> links_off_proc_sysb (in_fs inp) = true -> links_off_devb (in_fs inp) = true ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en))) (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
  leaves_unreachable_m nstep_fo_b (prog_mg gops gfuel strerror out segs rstage mo (in_argv inp)) mo
  /\ tsafe nstep_fo_b nsafe (prog_mg gops gfuel strerror out segs rstage mo (in_argv inp)) mo.
Proof.
  intros segs pc ph lim en inp Hsegs Hve Hvi Hcwd Hps Hdl Htop.
  apply (prog_r_model_okb rstage (run_mg gops gfuel strerror out) fsok
           (mg_hrunb vsnprintf gfuel strerror out fsok (fun Y d Hd => mspec_fob_of_fo _ _ _ (hcall_mgK Y d Hd))
              (fun X F FS l H => mspec_fob_of_fo _ _ _ (OUT X F FS l H)))
           segs pc ph lim en inp Hsegs Hve Hvi (fsok_start inp Hvi Hps Hdl) Hcwd Hps Htop).
Qed.

Theorem prog_mg_s_model_ok_GB : forall segs pc ph lim en inp,
  segs_ok segs ->
  valid_entry (mkImage segs pc ph) en inp ->
  valid_input_either inp ->
  cwd_off_rootb (in_cwd inp) = true -> links_off_proc_sysb (in_fs inp) = true -> links_off_devb (in_fs inp) = true ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en))) (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
  leaves_unreachable_m nstep_fo_b (prog_mg_s gops gfuel strerror out segs rstage mo (in_argv inp)) mo
  /\ tsafe nstep_fo_b nsafe (prog_mg_s gops gfuel strerror out segs rstage mo (in_argv inp)) mo.
Proof.
  intros segs pc ph lim en inp Hsegs Hve Hvi Hcwd Hps Hdl Htop mo.
  rewrite prog_mg_s_eq by (destruct Hvi as (Ha & _); exact Ha).
  exact (prog_mg_model_ok_GB segs pc ph lim en inp Hsegs Hve Hvi Hcwd Hps Hdl Htop).
Qed.

End HcallG.
