(** * MgTG.TdGzWriteTop —         (minigzip (b), 2026-11-03, TL 12:07Z item 2): S3's TD_gzwrite at        's
      [MgT.TdW.tdoW], the handle's blocks taken and given ([hblk]-blocks of the handle in, of the result out)

    [tdW_gzwrite]: from a handle at        's [MgS3C.WP lv st g s0 fed], level and strategy in range (fit item
                             ), [bs] bytes, 0 < |bs| < 2^31 and |fed| + |bs| <= MG_MAXSIZE: gzwrite reaches no [unr]
    and the caller then owns the returned handle's blocks.
    - a session handle ([wstate]): [TdGzWrite.td_gz_write] at deflateInit2's state, its output bound
      [TdS5Bud.s5_dout];
    - a fresh handle ([wfresh]): gz_init ([TdGzInit.td_gz_init_m], with        's [MgWFirst.gz_init_ok] for the
      session it starts), then the same;
    - a handle whose gz_init failed: gzwrite returns at once (not writing).
    Section premise: [GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel] (                             item 1). NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Prog KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MHandle.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgGzLemmas MgS5Sess MgWSess
  MgWWrite MgWFirst MgWFail MgS3C.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require Import TdW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgTG Require Import TdS5Bud TdGzWrite TdGzInit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section WTop.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Local Notation gops := (gzopsMg GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
                          gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end).
Local Notation G := (gzst gptr GDS GISR).
Local Notation hb g := (MHandle.hblk gr_dblocks gr_iblocks (Some g)).
(* the inode the handle's write fd holds (State.FdFileW): OUT_NAME's write open binds it (Mg3.MgS3C's [WP]) *)
Variable pOUT : Fs.ino.

(** S3's [oblk] at [hblk] (       's TdInst [oblk hblkW], by unfolding). *)
Definition hbo (o : option G) : list bptr := match o with Some g => hb g | None => [] end.

(** The blocks given are the blocks taken, when the post says the result's are. *)
Lemma tdoW_O_eq : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (F : A -> list bptr)
    (P : A -> GSt -> Prop),
  tdoW O Inv m (fun _ => O) (fun a s => F a = O /\ P a s) -> tdoW O Inv m F P.
Proof.
  intros A O Inv m F P H X. eapply mspec_conseq; [exact (H X)| |].
  - intros s mo HH. exact HH.
  - intros a s mo [[E HP] HG]. split; [exact HP|]. rewrite E. exact HG.
Qed.

Lemma tdoW_ret' : forall {A} (O : list bptr) (Inv : GSt -> Prop) (a : A) (O' : A -> list bptr) (P : A -> GSt -> Prop),
  O' a = O -> (forall s, Inv s -> P a s) -> tdoW O Inv (mret a) O' P.
Proof.
  intros A O Inv a O' P E H X. apply mspec_ret. intros s mo [HI HO]. split; [exact (H s HI)|]. rewrite E. exact HO.
Qed.

Lemma tdoW_bind_ret_l : forall {A B} (O : list bptr) (Inv : GSt -> Prop) (a : A) (k : A -> M GSt B)
    (O' : B -> list bptr) (P : B -> GSt -> Prop),
  tdoW O Inv (mbind (mret a) k) O' P -> tdoW O Inv (k a) O' P.
Proof. intros A B O Inv a k O' P H. exact H. Qed.

Lemma gwf_go : ghost_only_b3 gwf.
Proof. intros s q H. exact H. Qed.

(** gz_init on a handle with no buffers, at [tdoW]: the result's blocks given. *)
Lemma tdoW_gz_init : forall (g : G) (s0 : GSt),
  g_size g = 0 -> g_direct g = 0 -> 8 <= g_want g ->
  tdoW (hb g) (fun s => s = s0) (gz_init gops g) (fun r => hb (fst r)) (fun r _ => g_fd (fst r) = g_fd g).
Proof.
  intros g s0 H1 H2 H4 X. eapply mspec_conseq; [exact (td_gz_init_m vsnprintf X g gwf gwf_go H1 H2 H4)| |].
  - intros s mo [_ [Ho Hw]]. split; [exact Ho| exact Hw].
  - intros a s mo [[Ho Hw] Ef]. split; [exact Ef| split; [exact Ho| exact Hw]].
Qed.

Lemma SALL_bind_ret_l : forall {A B} (Inv : GSt -> Prop) (a : A) (k : A -> M GSt B) (P : B -> GSt -> Prop),
  SALL Inv (mbind (mret a) k) P -> SALL Inv (k a) P.
Proof. intros A B Inv a k P H. exact H. Qed.

(** zlib 1.4 (s2, 2026-11-12): every writing entry first calls gz_error(state, Z_OK, NULL).  With no message to
    allocate it frees the old one, if any, and stores [err] ([TdGzInit.td_gz_error_mem]'s walk at any error). *)
Lemma td_gz_error_none_m : forall (Y : list bptr) (g : G) (err : Z) (R : GSt -> Prop),
  ghost_only_b3 R ->
  mspec (fun s mo => own_g (hb g ++ Y) s mo /\ R s) (gz_error gops g err None)
        (fun g' s mo => own_g (hb g' ++ Y) s mo /\ R s).
Proof.
  intros Y g err R HR. unfold gz_error. cbn [gbind gret gzopsMg gfree gmalloc].
  set (g1 := match g_msg g with Some _ => set_msg None g | None => g end).
  eapply mspec_bind with (Q1 := fun g1' s mo => g1' = g1 /\ own_g (hb g1 ++ Y) s mo /\ R s).
  { unfold g1. destruct (g_msg g) as [[p bs]|] eqn:Em.
    - destruct (negb (g_err g =? GzDefs.Z_MEM_ERROR)); cbv iota.
      + eapply mspec_bind.
        { eapply mspec_pre; [apply (g_free_spec_R_b3 (hb (set_msg None g) ++ Y) p R HR)|].
          intros s mo [Ho Hr]. split; [eapply own_g_perm; [apply (hb_msg_perm g p bs Y Em) | exact Ho] | exact Hr]. }
        intros u. apply mspec_ret. intros s mo [Ho Hr]. split; [reflexivity | split; [exact Ho | exact Hr]].
      + eapply mspec_bind with (Q1 := fun _ s mo => own_g (hb g ++ Y) s mo /\ R s);
          [apply mspec_ret; intros s mo H; exact H|].
        intros u. apply mspec_ret. intros s mo [Ho Hr]. split; [reflexivity|]. split; [| exact Hr].
        apply (own_g_drop_hd_b3 (fst p)). eapply own_g_perm; [apply (hb_msg_perm g p bs Y Em) | exact Ho].
    - apply mspec_ret. intros s mo [Ho Hr]. split; [reflexivity | split; [exact Ho | exact Hr]]. }
  intros g1'. apply mspec_pointwise. intros s1 mo1 [-> [Ho1 Hr1]]. fold g1. cbv zeta iota.
  assert (Hb3 : hb (set_err err g1) = hb g1) by (rewrite !hblk_eq; reflexivity).
  apply mspec_ret. intros s mo [-> ->]. rewrite Hb3. split; [exact Ho1 | exact Hr1].
Qed.

Lemma td_gz_error_none : forall (Inv : GSt -> Prop) (g : G) (err : Z),
  tdoW (hb g) Inv (gz_error gops g err None) (fun g' => hb g') (fun _ _ => True).
Proof.
  intros Inv g err X. eapply mspec_conseq; [exact (td_gz_error_none_m X g err gwf gwf_go)| |].
  - intros s mo [_ [Ho Hw]]. exact (conj Ho Hw).
  - intros a s mo [Ho Hw]. split; [exact I| exact (conj Ho Hw)].
Qed.

(** The handle gz_error(state, Z_OK, NULL) returns ([MgWWrite.gz_error_ok_w]) is at [wstate] where [g] is. *)
Lemma wstate_error_ok_b3 : forall (x0 : deflate_state) (g g1 : G) (s0 s : GSt) (fed : list Z),
  gq s0 s -> (g1 = set_err GzDefs.Z_OK g \/ g1 = set_err GzDefs.Z_OK (set_msg None g)) ->
  wstate pOUT x0 g s0 fed -> wstate pOUT x0 g1 s fed.
Proof.
  intros x0 g g1 s0 s fed HQ Eg1 (Hs & Hm & Hi & Hw).
  pose proof Hm as (Hm1 & Hm2 & Hm3 & Hm4 & Hm5).
  split; [| split; [| split]].
  - eapply wsess_gq; [exact HQ|]. destruct Eg1 as [-> | ->]; exact Hs.
  - destruct Eg1 as [-> | ->];
      (split; [exact Hm1| split; [reflexivity| split; [exact Hm3| split; [exact Hm4| exact Hm5]]]]).
  - destruct Eg1 as [-> | ->]; exact Hi.
  - destruct Eg1 as [-> | ->]; exact Hw.
Qed.

(** gzwrite on a session handle. *)
Lemma td_gzwrite_ws : forall (Gj : N -> Z -> Z) (lv st : Z) (g : G) (s0 : GSt) (fed bs : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED ->
  wstate pOUT (dinitG2_of Gj cs0 lv st) g s0 fed -> bytes_ok bs -> 0 < zlen bs < 2 ^ 31 ->
  zlen fed + zlen bs <= MG_MAXSIZE ->
  tdoW (hb g) (fun s => s = s0) (gzwrite gops gfuel (Some g) bs (zlen bs)) (fun r => hbo (fst r)) (fun _ _ => True).
Proof.
  intros Gj lv st g s0 fed bs Hlv Hst Hws Hb Hl Hf.
  pose proof Hws as (_ & (Hm1 & Hm2 & _) & _ & _).
  unfold gzwrite. replace (not_writing g) with false by (unfold not_writing; rewrite Hm1, Hm2; reflexivity).
  replace (zlen bs >? INT_MAX) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold INT_MAX; lia).
  cbn [gbind gret gzopsMg].
  (* zlib 1.4: gz_error(state, Z_OK, NULL) first *)
  eapply tdoW_bind.
  { exact (tdoW_sall _ _ _ _ _ _ (td_gz_error_none (fun s => s = s0) g GzDefs.Z_OK) (gz_error_ok_w vsnprintf s0 g)). }
  intros g1. apply tdoW_pointwise. intros s1 (_ & HQ & Eg1). cbv beta.
  pose proof (wstate_error_ok_b3 _ g g1 s0 s1 fed HQ Eg1 Hws) as Hws1.
  apply tdoW_O_eq.
  eapply tdoW_bind.
  { exact (td_gz_write vsnprintf pOUT (dinitG2_of Gj cs0 lv st)
             (ex_intro _ Gj (ex_intro _ lv (ex_intro _ st (conj Hlv (conj Hst eq_refl)))))
             S5B S5B_lt (s5_dout Gj cs0 lv st Hlv Hst) gfuel GFUEL
             g1 s1 fed bs (hb g1) Hws1 Hb Hl Hf). }
  intros [g' r]. cbv beta iota. apply tdoW_ret. intros s H. cbn [fst] in H |- *. split; [exact H| exact I].
Qed.

(** gz_write on a fresh handle: gz_init, then gz_write's rest on the session it starts. *)
Lemma td_gz_write_fresh : forall (g : G) (s0 : GSt) (bs : list Z),
  wfresh pOUT g s0 -> bytes_ok bs -> 0 < zlen bs < 2 ^ 31 -> zlen bs <= MG_MAXSIZE ->
  0 <= lv_of (g_level g) <= 9 -> 0 <= g_strategy g <= Z_FIXED ->
  tdoW (hb g) (fun s => s = s0) (gz_write gops gfuel g bs (zlen bs)) (fun r => hb (fst r)) (fun _ _ => True).
Proof.
  intros g s0 bs Hfr Hb Hl Hf Hlv Hst.
  pose proof Hfr as (Hsz & Hwant & (Hm1 & Hm2 & Hm3 & Hm4 & Hm5) & _).
  assert (Hw8 : 8 <= g_want g) by (rewrite Hwant; unfold GZBUFSIZE; lia).
  unfold gz_write. cbn [gbind gret gzopsMg].
  replace (zlen bs =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite Hsz. cbn [Z.eqb]. cbv iota.
  eapply tdoW_bind.
  { exact (tdoW_sall _ _ _ _ _ _ (tdoW_gz_init g s0 Hsz Hm3 Hw8) (gz_init_ok vsnprintf pOUT g s0 Hfr)). }
  intros [g0 r0]. apply tdoW_pointwise. intros s (_ & Hq & [(E0 & Gj & Hw0 & Efd)| (E0 & Hf0)]);
    cbn [fst snd] in *; subst r0; cbv beta iota.
  - (* the session started: gz_write's rest is gz_write on the handle with buffers *)
    pose proof Hw0 as ((d & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ((Hsz0 & _) & _) & _) & _).
    pose proof (td_gz_write vsnprintf pOUT (dinitG2_of Gj cs0 (lv_of (g_level g)) (g_strategy g))
                  (ex_intro _ Gj (ex_intro _ (lv_of (g_level g)) (ex_intro _ (g_strategy g)
                     (conj Hlv (conj Hst eq_refl)))))
                  S5B S5B_lt
                  (s5_dout Gj cs0 _ _ Hlv Hst) gfuel GFUEL g0 s [] bs (hb g0) Hw0 Hb Hl
                  ltac:(change (zlen (@nil Z)) with 0; lia)) as H.
    unfold gz_write in H. cbn [gbind gret gzopsMg] in H.
    replace (zlen bs =? 0) with false in H by (symmetry; apply Z.eqb_neq; lia).
    replace (g_size g0 =? 0) with false in H by (symmetry; apply Z.eqb_neq; lia).
    cbv iota in H. apply tdoW_bind_ret_l in H. cbv beta iota in H.
    replace (0 =? -1) with false in H by reflexivity. cbv iota in H.
    replace (0 =? -1) with false by reflexivity. cbv iota.
    apply tdoW_O_eq. eapply tdoW_conseq; [intros s' Hs'; exact Hs' | exact H | intros a s' Ha; split; [exact Ha| exact I]].
  - (* gz_init failed: 0, the handle as gz_error left it *)
    replace (-1 =? -1) with true by reflexivity. cbv iota.
    apply tdoW_ret'; [reflexivity| intros; exact I].
Qed.

(** gzwrite on a fresh handle. *)
Lemma td_gzwrite_fresh : forall (g : G) (s0 : GSt) (bs : list Z),
  wfresh pOUT g s0 -> bytes_ok bs -> 0 < zlen bs < 2 ^ 31 -> zlen bs <= MG_MAXSIZE ->
  0 <= lv_of (g_level g) <= 9 -> 0 <= g_strategy g <= Z_FIXED ->
  tdoW (hb g) (fun s => s = s0) (gzwrite gops gfuel (Some g) bs (zlen bs)) (fun r => hbo (fst r)) (fun _ _ => True).
Proof.
  intros g s0 bs Hfr Hb Hl Hf Hlv Hst.
  pose proof Hfr as (Hsz & Hwant & Hm & Hain & Hoff & Hio & Hfd & Hwf & Hstg).
  pose proof Hm as (Hm1 & Hm2 & Hm3 & Hm4 & Hm5).
  unfold gzwrite. replace (not_writing g) with false by (unfold not_writing; rewrite Hm1, Hm2; reflexivity).
  replace (zlen bs >? INT_MAX) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold INT_MAX; lia).
  cbn [gbind gret gzopsMg].
  (* zlib 1.4: gz_error(state, Z_OK, NULL) first; the handle is fresh as [g] is (MgWFirst.gzwrite_first_ok's step) *)
  eapply tdoW_bind.
  { exact (tdoW_sall _ _ _ _ _ _ (td_gz_error_none (fun s => s = s0) g GzDefs.Z_OK) (gz_error_ok_w vsnprintf s0 g)). }
  intros g1. apply tdoW_pointwise. intros s1 (_ & HQ & Eg1). cbv beta.
  assert (Hf1 : wfresh pOUT g1 s1).
  { destruct Eg1 as [-> | ->];
      (split; [exact Hsz|]; split; [exact Hwant|];
       split; [split; [exact Hm1| split; [reflexivity| split; [exact Hm3| split; [exact Hm4| exact Hm5]]]]|];
       split; [exact Hain|]; split; [exact Hoff|]; split; [exact Hio|]; split; [exact Hfd|];
       split; [exact (MgWInit.wfile_gq s0 s1 _ _ _ HQ Hwf)| exact Hstg]). }
  destruct Eg1 as [-> | ->];
    (eapply tdoW_bind; [exact (td_gz_write_fresh _ s1 bs Hf1 Hb Hl Hf Hlv Hst)|];
     intros [g' r]; cbv beta iota; apply tdoW_ret'; [reflexivity| intros; exact I]).
Qed.

(** S3's TD_gzwrite (with the level / strategy range), at [tdoW]. *)
Theorem tdW_gzwrite : forall (g : G) (s0 : GSt) (lv st : Z) (fed bs : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED ->
  WP pOUT lv st g s0 fed -> bytes_ok bs -> 0 < zlen bs < 2 ^ 31 -> zlen fed + zlen bs <= MG_MAXSIZE ->
  tdoW (hb g) (fun s => s = s0) (gzwrite gops gfuel (Some g) bs (zlen bs)) (fun r => hbo (fst r)) (fun _ _ => True).
Proof.
  intros g s0 lv st fed bs Hlv Hst [(-> & Hfr & Elv & Est) | [(Gj & Hws) | (Hfa & He & _ & _)]] Hb Hl Hf.
  - subst lv st. change (zlen (@nil Z)) with 0 in Hf.
    exact (td_gzwrite_fresh g s0 bs Hfr Hb Hl ltac:(lia) Hlv Hst).
  - exact (td_gzwrite_ws Gj lv st g s0 fed bs Hlv Hst Hws Hb Hl Hf).
  - pose proof Hfa as (_ & _ & Hm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hag).
    (* zlib 1.4: not writing = wrong mode, or an error with no stall pending ([again] = 0) *)
    unfold gzwrite. replace (not_writing g) with true by (unfold not_writing; rewrite Hm, He, Hag; reflexivity).
    cbn [gret gzopsMg]. apply tdoW_ret'; [reflexivity| intros; exact I].
Qed.

End WTop.
