(*         P2-E13: J6U/InflHd2.v ported to the plain image by renames (                  ), then P patches. *)
(* E13 remainder (          ): an E12 arm's arm_post (on the head-erased state) as harm_post (on the state with its
   head put back): the memory may first change inside the header's footprint (the header stores), then the E12 walk's
   MFRAME run; hrep6 holds after (hrep6_mframe). F3 (          , 10-31): harm_post_of asks NOCLR g g' (the header
   stores clear no buffer), which gives harm_post's CLRS. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import IS6hp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require Import InflInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdHcrcMp.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** an arm result on the head-erased state, with the head H and the header g' put back *)
Definition hres_of (res : ares unit) (H : Z) (g' : gz_header) : hres unit :=
  match res with
  | ARun a w => HRun a (whd w H, g')
  | ALeave w => HLeave (whd w H, g')
  | ARet rc w => HRet rc (whd w H, g')
  end.
Definition ares_w (res : ares unit) : iw := match res with ARun _ w | ALeave w | ARet _ w => w end.

Lemma whd_whd0 : forall w h, is_head (w_s w) = 0 -> whd (whd w h) 0 = w.
Proof. intros [[] c r] h E; cbn in E |- *; subst; reflexivity. Qed.
Lemma same_blocks_head : forall s s' h, same_blocks s s' -> same_blocks s (iset_head s' h).
Proof. intros s [] h E. exact E. Qed.
Lemma is_mode_whd : forall w h, is_mode (w_s (whd w h)) = is_mode (w_s w).
Proof. intros [[] c r] h; reflexivity. Qed.
Lemma ir_put_whd : forall w h, ir_put (w_r (whd w h)) = ir_put (w_r w).
Proof. intros [s c r] h; reflexivity. Qed.

(** the read-only data ends below the image's top *)
Lemma rod6_below_top : ROD6P_HI <= IMG6P_TOP.
Proof. unfold ROD6P_HI, IMG6P_TOP. vm_compute. discriminate. Qed.

(** hctx6 depends on g only through the buffers and their maxes *)
Lemma hctx6_same : forall v hb g g',
  gzh_extra g' = gzh_extra g -> gzh_name g' = gzh_name g -> gzh_comment g' = gzh_comment g ->
  gzh_extra_max g' = gzh_extra_max g -> gzh_name_max g' = gzh_name_max g -> gzh_comm_max g' = gzh_comm_max g ->
  hctx6 v hb g -> hctx6 v hb g'.
Proof.
  intros v hb g g' E1 E2 E3 E4 E5 E6 H. unfold hctx6, hfp6 in *. rewrite E1, E2, E3, E4, E5, E6. exact H.
Qed.

(** the buffers apart from the struct *)
Lemma hctx6_bufsep : forall v hb g, hctx6 v hb g ->
  forall a, obuf_in (hb_x hb) (gzh_extra g) a \/ obuf_in (hb_n hb) (gzh_name g) a \/ obuf_in (hb_c hb) (gzh_comment g) a ->
  ~ (cv_hd v <= a < cv_hd v + 80).
Proof.
  intros v hb g (_ & S1 & S2 & S3 & _) a Ha.
  unfold sep in S1, S2, S3. destruct Ha as [Ha|[Ha|Ha]].
  - destruct (gzh_extra g) as [l|]; cbn in Ha; [| contradiction]. lia.
  - destruct (gzh_name g) as [l|]; cbn in Ha; [| contradiction]. lia.
  - destruct (gzh_comment g) as [l|]; cbn in Ha; [| contradiction]. lia.
Qed.

(** a range inside the header's footprint is far from LMEM's *)
Lemma far6_hfp : forall v hb g M F, hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
  (forall x, in_franges F x -> hfp6 (cv_hd v) hb g x) -> (forall x, in_franges F x -> offimg x 1) -> far6 v F.
Proof.
  intros v hb g M F HC HR HF HO x Hx. destruct HC as (HC & _). destruct (HC x (HF x Hx)) as (N1 & N2 & N3 & N4 & N5 & N6).
  repeat split; try assumption. pose proof (HO x Hx) as Ho. pose proof rod6_below_top as RT.
  unfold offimg, ROD6P_LO in *. unfold IMG6P_TOP in *. intros [L1 L2]. lia.
Qed.

Section Conv.
  Variable v : icv.
  Hypothesis C : ictx v.

  Lemma harm_post_of : forall hb g g' w res M M1 R' M' pc',
    hctx6 v hb g' -> is_head (w_s (ares_w res)) = 0 -> 0 <= ir_put (w_r w) -> ir_put (w_r (ares_w res)) <= cv_NO v ->
    (forall x : word, ~ hfp6 (cv_hd v) hb g (bv_unsigned x) -> M1 x = M x) -> (forall x, M x <> None -> M1 x <> None) ->
    hrep6 M1 (cv_hd v) hb g' ->
    arm_post v w M1 res R' M' pc' ->
    NOCLR g g' ->   (* F3: the header stores clear no buffer *)
    harm_post v w hb g M (hres_of res (cv_hd v) g') R' M' pc'.
  Proof.
    intros hb g g' w res M M1 R' M' pc' HC E0 P0 P1 E1 G1 HR HP NC.
    destruct res as [u w2 | w2 | rc w2]; cbn [ares_w] in E0, P1; cbn [arm_post hres_of harm_post] in HP |- *.
    - destruct HP as (Hpc & HE & HSB & HMF).
      rewrite (whd_whd0 w2 (cv_hd v) E0), is_mode_whd, ir_put_whd.
      split; [exact Hpc|]. split; [exact HE|]. split; [unfold whd; cbn [w_s]; apply same_blocks_head; exact HSB|].
      split; [exact (MFRAMEH_comp v hb g _ _ M M1 M' E1 G1 HMF)|].
      split; [unfold whd; cbn [w_s]; apply ih_head|].
      split; [exact (hrep6_mframe v hb g' _ _ M1 M' HC HR P0 P1 HMF) | exact (CLRS_noclr hb g g' M' NC)].
    - destruct HP as (Hpc & HL & HMF).
      rewrite (whd_whd0 w2 (cv_hd v) E0), ir_put_whd.
      split; [exact Hpc|]. split; [exact HL|].
      split; [exact (MFRAMEH_comp v hb g _ _ M M1 M' E1 G1 HMF)|].
      split; [unfold whd; cbn [w_s]; apply ih_head|].
      split; [exact (hrep6_mframe v hb g' _ _ M1 M' HC HR P0 P1 HMF) | exact (CLRS_noclr hb g g' M' NC)].
    - destruct HP as (Hpc & HL & HMF).
      rewrite (whd_whd0 w2 (cv_hd v) E0), ir_put_whd.
      split; [exact Hpc|]. split; [exact HL|].
      split; [exact (MFRAMEH_comp v hb g _ _ M M1 M' E1 G1 HMF)|].
      split; [unfold whd; cbn [w_s]; apply ih_head|].
      split; [exact (hrep6_mframe v hb g' _ _ M1 M' HC HR P0 P1 HMF) | exact (CLRS_noclr hb g g' M' NC)].
  Qed.

  (** no header store on the way (M1 = M, g' = g) *)
  Lemma harm_post_of0 : forall hb g w res M R' M' pc',
    hctx6 v hb g -> is_head (w_s (ares_w res)) = 0 -> 0 <= ir_put (w_r w) -> ir_put (w_r (ares_w res)) <= cv_NO v ->
    hrep6 M (cv_hd v) hb g -> arm_post v w M res R' M' pc' ->
    harm_post v w hb g M (hres_of res (cv_hd v) g) R' M' pc'.
  Proof.
    intros hb g w res M R' M' pc' HC E0 P0 P1 HR HP.
    exact (harm_post_of hb g g w res M M R' M' pc' HC E0 P0 P1 (fun x _ => eq_refl) (fun x H => H) HR HP (NOCLR_refl g)).
  Qed.
End Conv.
End FXG.
