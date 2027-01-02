(** * MgT.TdInst —         (minigzip S3's TD facts, 2026-11-03):        's [TDOI] (Mg3.MgS3TD b51cdc92) at this
    instance, and S3's top at it with        's nine stdio TD facts plugged in.

    - [own_g_app_l]: a part of an owned block list is owned ([KStep.OWN] says "these blocks are live", with no
      duplicates);
    - [tdoW_weak]: forget or reorder the blocks owned after a call, wherever the post holds;
    - [TDOW : TDOI], over MgT.TdW's [tdoW];
    - [WTD_*]: Mg3.MgS3J's nine stdio hypotheses (TD_fread, TD_fwrite, TD_error, TD_stderr, TD_perror,
      TD_fclose_w, TD_fclose_r, TD_fopen, TD_unlink), word for word at [TDOW], proved from MgT's facts;
    - [hblkW]: a gz handle's blocks,        's block function ([GzM.MHandle.hblk gr_dblocks gr_iblocks]);
    - [WTD_gzopen]: Mg3.MgS3J's TD_gzopen at [TDOW] and [hblkW], from MgT.TdGzOpen;
    - [td_fuzz_one_W]: Mg3.MgS3J's [td_fuzz_one_j2] at [TDOW] and [hblkW] with those ten discharged.  The Section
      hypotheses left are: SE (at [gm_strerrorW] it is MgT.TdTop's [strerror_bound]), S5's FIN1 / FIN2, J2's OUTB,
      R2's R2L, and the four gz TD facts         keeps (gzread, gzwrite, gzclose_r, gzclose_w), word for word at
      [TDOW] and [hblkW]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling RelSpec RelSpecF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_qz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzLib GzRead GzClose GzWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg GzOpsMg GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgS5Sess MgS5Call MgGzLemmas
  MgWSess MgWWrite MgWFirst MgWClose MgWFail MgWFail2 MgWOpen MgWHok MgWFrame MgRFile MgRInv MgStdioF MgStdioR
  MgS3TD MgS3U MgS3C MgS3T MgS3J.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require KStep MSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require MOwn MHandle.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require TdW TdNodes TdWrite TdRead TdOpen TdTop TdGzOpen.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section TdInst.
Context {CE__ : Ceiling}.

(** ** The record *)

Lemma own_g_app_l : forall (L Y : list bptr) (s : GSt) mo, MOwn.own_g (L ++ Y) s mo -> MOwn.own_g L s mo.
Proof.
  intros L Y s mo H. unfold MOwn.own_g, KStep.OWN, incl in *. destruct H as [(Lv & Hc & HK & Hi) [Hnd HG]].
  split; [|split; [|exact HG]].
  - exists Lv. split; [exact Hc|]. split; [exact HK|]. intros c Hc'. apply Hi. rewrite map_app. apply in_or_app.
    left. exact Hc'.
  - rewrite map_app in Hnd. exact (List.NoDup_app_remove_r _ _ Hnd).
Qed.

Lemma tdoW_weak : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O1 O2 : A -> list bptr)
    (P : A -> GSt -> Prop),
  (forall a s, P a s -> exists Y, Permutation (O1 a) (O2 a ++ Y)) -> TdW.tdoW O Inv m O1 P -> TdW.tdoW O Inv m O2 P.
Proof.
  intros A O Inv m O1 O2 P HW H X. eapply MSafe.mspec_conseq; [exact (H X)| |].
  - intros s mo HH. exact HH.
  - intros a s mo [HP [Ho Hw]]. split; [exact HP| split; [| exact Hw]].
    destruct (HW a s HP) as [Y HY]. apply (own_g_app_l _ Y). eapply MOwn.own_g_perm; [| exact Ho].
    eapply Permutation_trans; [apply Permutation_app_tail; exact HY|].
    rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_comm.
Qed.

Lemma tdoW_frame' : forall {A} (O X : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  TdW.tdoW O Inv m O' P -> TdW.tdoW (O ++ X) Inv m (fun a => O' a ++ X) P.
Proof. intros A O X Inv m O' P H. exact (TdW.tdoW_frame O Inv m O' P X H). Qed.

Lemma tdoW_permO : forall {A} (O1 O2 : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  Permutation O1 O2 -> TdW.tdoW O1 Inv m O' P -> TdW.tdoW O2 Inv m O' P.
Proof. intros A O1 O2 Inv m O' P HP H. exact (TdW.tdoW_perm O1 O2 Inv m O' O' P HP (fun a => Permutation_refl _) H). Qed.

Definition TDOW : TDOI :=
  mkTDOI (fun A => TdW.tdoW (A:=A)) (fun A => TdW.tdoW_ret (A:=A)) (fun A B => TdW.tdoW_bind (A:=A) (B:=B))
         (fun A => TdW.tdoW_conseq (A:=A)) (fun A X => TdW.tdoW_ex (A:=A) (Y:=X)) (fun A => TdW.tdoW_sall (A:=A))
         (fun A => tdoW_frame' (A:=A)) (fun A => tdoW_permO (A:=A)) (fun A => tdoW_weak (A:=A)).

Local Notation TDO := (tdo TDOW).

Lemma TDOW_tdW : forall {A} (Inv : GSt -> Prop) (m : M GSt A) (P : A -> GSt -> Prop),
  TdW.tdW Inv m P -> TDO [] Inv m (fun _ => []) P.
Proof. intros A Inv m P H. exact (proj2 (TdW.tdoW_td Inv m P) H). Qed.

Lemma TDOW_tdoW : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  TdW.tdoW O Inv m O' P -> TDO O Inv m O' P.
Proof. intros A O Inv m O' P H. exact H. Qed.

(** ** S3's top at [TDOW] *)

Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable strerror : Z -> list Z.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Local Notation pIN := (bytes_of (sealZ IN_NAME)).
Local Notation pOUT := (bytes_of (sealZ OUT_NAME)).
Local Notation fb f := (fst (mf_ptr f)).
Hypothesis SE : forall e, zlen (strerror e) < 2 ^ 62.

(** A gz handle's blocks:        's block function. *)
Definition hblkW (g : G) : list bptr := MHandle.hblk gr_dblocks gr_iblocks (Some g).
Local Notation hblk := hblkW.
Local Notation ob := (oblk hblkW).

(*         (B6, 2026-11-03): S5's Z_FINISH facts in session form (Mg3/MgWClose's FIN1T / FIN2T; Mg3/MgS3Fin
   discharges them); carried onto this file by          *)
Hypothesis FIN1 : FIN1T.
Hypothesis FIN2 : FIN2T.
Hypothesis OB : OUTB.
Hypothesis R2 : R2L.

(** The four gz TD facts         keeps, in Mg3.MgS3T's #2049 forms (by inode) at [TDOW] and [hblkW]. *)
Hypothesis TD_gzread : forall (F x : list Z) (i : Fs.ino) (g : G) (s0 : GSt) (fd off : Z) (R : list Z),
  zlen F <= 4294967290 -> fmagic F -> (F <> [] -> r2_fit F x) -> (F <> [] -> istep_fit F) -> (F <> [] -> istep_prog F) ->
  rfile s0 fd i F off -> fd_rangeb fd = true -> rph fd F x g off R ->
  TDO (hblk g) (fun s => s = s0) (gzread gops gfuel (Some g) MG_BUFLENW) (fun r => ob (fst (fst r)))
      (fun _ _ => True).
Hypothesis TD_gzwrite : forall (g : G) (s0 : GSt) (iW : Fs.ino) (lv st : Z) (fed bs : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> WP iW lv st g s0 fed -> bytes_ok bs -> 0 < zlen bs < 2 ^ 31 ->
  zlen fed + zlen bs <= MG_MAXSIZE ->
  TDO (hblk g) (fun s => s = s0) (gzwrite gops gfuel (Some g) bs (zlen bs)) (fun r => ob (fst r)) (fun _ _ => True).
Hypothesis TD_gzclose_r : forall (g : G) (s0 : GSt),
  g_mode g = GZ_READ -> fd_rangeb (g_fd g) = true -> rzok g ->
  TDO (hblk g) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
      (fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None).
Hypothesis TD_gzclose_w : forall (g : G) (s0 : GSt) (iW : Fs.ino) (lv st : Z) (fed : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> bytes_ok fed -> WP iW lv st g s0 fed -> zlen fed <= MG_MAXSIZE ->
  TDO (hblk g) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
      (fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None).

(** gzopen of OUT_NAME at [TDOW] and [hblkW] (MgT.TdGzOpen's [tdoW_gzopen], with its #2049 premises: OUT_NAME's
    walk at the word of the mode [mode] parses to modeled and hub-answered, OUT_NAME's read open binding nothing or
    a file at a read mode, a free lowest fd). *)
Lemma WTD_gzopen : forall (s0 : GSt) (mode : list Z),
  (forall pm, parse_mode mode mode0 = Some pm ->
     open_unmodeledb (gs_fs s0) pOUT (gz_oflag (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm)) = false
     /\ MFile.open_hubb s0 pOUT (gz_oflag (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm)) = true) ->
  (forall pm, parse_mode mode mode0 = Some pm -> pm_mode pm = GZ_READ ->
     forall e fs', open_target (gs_fs s0) pOUT 0 = Some (e, fs') -> exists i, e = FdFile i (Z_to_bv 64 0)) ->
  fd_lookup (gs_fds s0) (alloc_fd (gs_fds s0)) = None ->
  TDO [] (fun s => s = s0) (gzopen gops OUT_NAME mode) ob
      (fun r _ => forall g, r = Some g -> fd_rangeb (g_fd g) = true).
Proof. intros s0 mode HW HR HF. apply TDOW_tdoW. exact (TdGzOpen.tdoW_gzopen vsnprintf s0 mode HW HR HF). Qed.

(** The stdio TD facts at [TDOW], each FILE by the inode it holds. *)
Lemma WTD_fread : forall (f : mfile) (s0 : GSt) (p : Fs.ino) (F : list Z) (pos : Z),
  rfF s0 f p F pos -> fd_rangeb (mf_fd f) = true ->
  TDO [] (fun s => s = s0) (mg_fread f MG_BUFLEN) (fun _ => []) (fun _ _ => True).
Proof. intros f s0 p F pos H1 H2. apply TDOW_tdW. exact (TdRead.tdW_fread f s0 p F pos H1 H2). Qed.

Lemma WTD_fwrite : forall (f : mfile) (s0 : GSt) (i : Fs.ino) (C bs : list Z),
  wfF s0 f i C -> fd_rangeb (mf_fd f) = true -> zlen bs <= 0x7ffff000 - FBUFSIZ ->
  TDO [] (fun s => s = s0) (mg_fwrite f bs) (fun _ => []) (fun _ _ => True).
Proof. intros f s0 i C bs H1 H2 H3. apply TDOW_tdW. exact (TdWrite.tdW_fwrite f s0 i C bs H1 H2 H3). Qed.

Lemma WTD_error : forall (msg : option (list Z)) (s0 : GSt), (forall l, msg = Some l -> zlen l < 2 ^ 62) ->
  TDO [] (fun s => s = s0) (mg_error msg) (fun _ => []) (fun _ _ => True).
Proof. intros msg s0 H. apply TDOW_tdW. exact (TdW.tdW_error msg _ H). Qed.

Lemma WTD_stderr : forall (ps : list (list Z)) (s0 : GSt), Forall (fun p => zlen p < 2 ^ 62) ps ->
  TDO [] (fun s => s = s0) (stderr_fprintf ps) (fun _ => []) (fun _ _ => True).
Proof. intros ps s0 H. apply TDOW_tdW. exact (TdW.tdW_stderr ps _ H). Qed.

Lemma WTD_perror : forall (msg : list Z) (e : Z) (s0 : GSt), zlen msg < 2 ^ 62 -> zlen (strerror e) < 2 ^ 62 ->
  TDO [] (fun s => s = s0) (mg_perror strerror msg e) (fun _ => []) (fun _ _ => True).
Proof. intros msg e s0 H1 H2. apply TDOW_tdW. exact (TdW.tdW_perror strerror msg e _ H1 H2). Qed.

Lemma WTD_fclose_w : forall (f : mfile) (s0 : GSt) (i : Fs.ino) (C : list Z),
  wfF s0 f i C -> fd_rangeb (mf_fd f) = true ->
  TDO [fb f] (fun s => s = s0) (mg_fclose f) (fun _ => []) (fun r _ => r = 0).
Proof. intros f s0 i C H1 H2. apply TDOW_tdoW. exact (TdOpen.tdoW_fclose_w f s0 i C H1 H2). Qed.

Lemma WTD_fclose_r : forall (f : mfile) (s0 : GSt) (p : Fs.ino) (F : list Z) (pos : Z),
  rfF s0 f p F pos -> fd_rangeb (mf_fd f) = true -> mf_buf f = [] ->
  TDO [fb f] (fun s => s = s0) (mg_fclose f) (fun _ => []) (fun r _ => r = 0).
Proof. intros f s0 p F pos H1 H2 H3. apply TDOW_tdoW. exact (TdOpen.tdoW_fclose_r f s0 p F pos H1 H2 H3). Qed.

(** fopen of a /tmp name at [TDOW] (MgT.TdOpen's [tdoW_fopen], with its #2049 premises). *)
Lemma WTD_fopen : forall (s0 : GSt) (path : list Z) (wr : bool),
  RelSpecT.tmp_okp (bytes_of path) = true ->
  open_unmodeledb (gs_fs s0) (bytes_of path) (Z.lor (if wr then FOPEN_W else FOPEN_R) O_LARGEFILE) = false ->
  MFile.open_hubb s0 (bytes_of path) (Z.lor (if wr then FOPEN_W else FOPEN_R) O_LARGEFILE) = true ->
  fd_lookup (gs_fds s0) (alloc_fd (gs_fds s0)) = None ->
  TDO [] (fun s => s = s0) (mg_fopen path wr) (fun r => match r with inl f => [fb f] | inr _ => [] end)
      (fun r s => (forall f, r = inl f -> fd_rangeb (mf_fd f) = true)
                  /\ (forall e, r = inr e -> forall k, fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k)).
Proof. intros s0 path wr H1 H2 H3 H4. apply TDOW_tdoW. exact (TdOpen.tdoW_fopen s0 path wr H1 H2 H3 H4). Qed.

(** unlink of a /tmp name at [TDOW] (MgT.TdNodes's [tdW_unlink]: names shrink, a file still named keeps its bytes,
    the fd table and the program state kept). *)
Lemma WTD_unlink : forall (s0 : GSt) (path : list Z),
  RelSpecT.tmp_okp (bytes_of path) = true -> nolive s0 (bytes_of path) ->
  ures_modeled (fst (fst (gres_parent (gs_fs s0) (bytes_of path)))) ->
  TDO [] (fun s => s = s0) (g_unlinkatW path 0) (fun _ => [])
      (fun _ s => (forall q x, fs_lookup (gs_fs s) q = Some x -> fs_lookup (gs_fs s0) q = Some x)
                  /\ (forall q j, fs_lookup (gs_fs s) q = Some (EFile j) -> fs_ino_data (gs_fs s) j = fs_ino_data (gs_fs s0) j)
                  /\ gs_fds s = gs_fds s0 /\ gs_p s = gs_p s0).
Proof. intros s0 path H1 H2 H3. apply TDOW_tdW. exact (TdNodes.tdW_unlink s0 path H1 H2 H3). Qed.

End TdInst.
