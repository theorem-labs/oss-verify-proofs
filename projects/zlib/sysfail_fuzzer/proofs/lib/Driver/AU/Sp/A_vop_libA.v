(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS DslZlibDS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32 H_u16.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).

 
Definition u8DSA (d : DS) : Z * DS := if d_fe d <=? d_pc d then (0, d) else (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1)).
Definition u16DSA (d : DS) : Z * DS := let '(a, d1) := u8DSA d in let '(b, d2) := u8DSA d1 in (a + 256 * b, d2).
Definition u32DSA (d : DS) : Z * DS := let '(a, d1) := u16DSA d in let '(b, d2) := u16DSA d1 in (a + 65536 * b, d2).
Definition u64DSA (d : DS) : Z * DS := let '(lo, d1) := u32DSA d in let '(hi, d2) := u32DSA d1 in (lo + 4294967296 * hi, d2).

 
Lemma dsl_u8_evalSA : forall d s, @dsl_u8 PStateA aptrA zt zobj d s = Monad.mret (u8DSA d) s.
Proof. intros d s. reflexivity. Qed.

Lemma dsl_u16_evalSA : forall d s, @dsl_u16 PStateA aptrA zt zobj d s = Monad.mret (u16DSA d) s.
Proof.
  assert (BE : forall (A B : Type) (m0 : MDA A) (f : A -> MDA B) (d0 : DS) s0 (x : A * DS),
      m0 d0 s0 = Monad.mret x s0 -> bindD m0 f d0 s0 = f (fst x) (snd x) s0)
    by (intros A B m0 f d0 s0 x E; unfold bindD, Monad.mbind; cbv beta; rewrite E; reflexivity).
  intros d s. unfold dsl_u16.
  rewrite (BE _ _ _ _ d s (u8DSA d) (dsl_u8_evalSA d s)). cbv beta.
  rewrite (BE _ _ _ _ (snd (u8DSA d)) s (u8DSA (snd (u8DSA d))) (dsl_u8_evalSA _ s)). cbv beta.
  unfold u16DSA. destruct (u8DSA d) as [a d1]. cbn [fst snd]. destruct (u8DSA d1) as [b d2]. reflexivity.
Qed.

Lemma dsl_u32_evalSA : forall d s, @dsl_u32 PStateA aptrA zt zobj d s = Monad.mret (u32DSA d) s.
Proof.
  assert (BE : forall (A B : Type) (m0 : MDA A) (f : A -> MDA B) (d0 : DS) s0 (x : A * DS),
      m0 d0 s0 = Monad.mret x s0 -> bindD m0 f d0 s0 = f (fst x) (snd x) s0)
    by (intros A B m0 f d0 s0 x E; unfold bindD, Monad.mbind; cbv beta; rewrite E; reflexivity).
  intros d s. unfold dsl_u32.
  rewrite (BE _ _ _ _ d s (u16DSA d) (dsl_u16_evalSA d s)). cbv beta.
  rewrite (BE _ _ _ _ (snd (u16DSA d)) s (u16DSA (snd (u16DSA d))) (dsl_u16_evalSA _ s)). cbv beta.
  unfold u32DSA. destruct (u16DSA d) as [a d1]. cbn [fst snd]. destruct (u16DSA d1) as [b d2]. reflexivity.
Qed.

Lemma dsl_u64_evalSA : forall d s, @dsl_u64 PStateA aptrA zt zobj d s = Monad.mret (u64DSA d) s.
Proof.
  assert (BE : forall (A B : Type) (m0 : MDA A) (f : A -> MDA B) (d0 : DS) s0 (x : A * DS),
      m0 d0 s0 = Monad.mret x s0 -> bindD m0 f d0 s0 = f (fst x) (snd x) s0)
    by (intros A B m0 f d0 s0 x E; unfold bindD, Monad.mbind; cbv beta; rewrite E; reflexivity).
  intros d s. unfold dsl_u64.
  rewrite (BE _ _ _ _ d s (u32DSA d) (dsl_u32_evalSA d s)). cbv beta.
  rewrite (BE _ _ _ _ (snd (u32DSA d)) s (u32DSA (snd (u32DSA d))) (dsl_u32_evalSA _ s)). cbv beta.
  unfold u64DSA. destruct (u32DSA d) as [a d1]. cbn [fst snd]. destruct (u32DSA d1) as [b d2]. reflexivity.
Qed.

 
Lemma zbyte_at_to_bytesSA : forall prog i, Forall (fun b => 0 <= b < 256) prog -> 0 <= i -> zbyte_at (to_bytes prog) i = znth prog i.
Proof.
  intros prog i FB Hi. unfold zbyte_at, to_bytes, znth. rewrite nth_error_map.
  destruct (Z.ltb_spec i 0); [lia|].
  destruct (nth_error prog (Z.to_nat i)) as [b|] eqn:E; cbn.
  - rewrite (nth_error_nth _ _ _ E). pose proof (proj1 (Forall_forall _ _) FB _ (nth_error_In _ _ E)) as R. cbn in R.
    apply unsigned_lit8. exact R.
  - apply nth_error_None in E. rewrite nth_overflow by lia. reflexivity.
Qed.

Definition u32_funSA (fe : Z) (payload : list byte) (pc0 : Z) : Z * Z :=
  let '(a, pc1) := u16_fun fe payload pc0 in let '(b, pc2) := u16_fun fe payload pc1 in (a + 65536 * b, pc2).
Definition u64_funSA (fe : Z) (payload : list byte) (pc0 : Z) : Z * Z :=
  let '(lo, pc1) := u32_funSA fe payload pc0 in let '(hi, pc2) := u32_funSA fe payload pc1 in (lo + 4294967296 * hi, pc2).

Lemma sd_pc_sd_pcSA : forall (d : DS) a b, sd_pc (sd_pc d a) b = sd_pc d b.
Proof. intros d a b. destruct d; reflexivity. Qed.
Lemma d_fe_sd_pcSA : forall (d : DS) a, d_fe (sd_pc d a) = d_fe d.  Proof. intros d a; destruct d; reflexivity. Qed.
Lemma d_prog_sd_pcSA : forall (d : DS) a, d_prog (sd_pc d a) = d_prog d.  Proof. intros d a; destruct d; reflexivity. Qed.
Lemma d_pc_sd_pcSA : forall (d : DS) a, d_pc (sd_pc d a) = a.  Proof. intros d a; destruct d; reflexivity. Qed.

Lemma obyte_pcSA : forall fe payload pc, 0 <= pc -> pc <= snd (obyte fe payload pc).
Proof. intros fe payload pc H. unfold obyte. destruct (pc <? fe); cbn; lia. Qed.

Lemma u8DSA_fun : forall d, Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  u8DSA d = (fst (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)), sd_pc d (snd (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
Proof.
  intros d FB PC. unfold u8DSA, obyte.
  destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|GT].
  - replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst snd]. f_equal. destruct d; reflexivity.
  - replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd]. rewrite zbyte_at_to_bytesSA by assumption. reflexivity.
Qed.

Lemma u16DSA_fun : forall d, Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  u16DSA d = (fst (u16_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)), sd_pc d (snd (u16_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
Proof.
  intros d FB PC. unfold u16DSA, u16_fun.
  rewrite (u8DSA_fun d FB PC). pose proof (obyte_pcSA (d_fe d) (to_bytes (d_prog d)) (d_pc d) PC) as P1.
  destruct (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)) as [a pc1] eqn:E1. cbn [fst snd] in *.
  rewrite (u8DSA_fun (sd_pc d pc1)) by (rewrite ?d_prog_sd_pcSA, ?d_pc_sd_pcSA; first [exact FB| lia]).
  rewrite d_fe_sd_pcSA, d_prog_sd_pcSA, d_pc_sd_pcSA, sd_pc_sd_pcSA.
  destruct (obyte (d_fe d) (to_bytes (d_prog d)) pc1) as [b pc2]. reflexivity.
Qed.

Lemma u16_fun_pcSA : forall fe payload pc, 0 <= pc -> pc <= snd (u16_fun fe payload pc).
Proof.
  intros fe payload pc H. unfold u16_fun.
  pose proof (obyte_pcSA fe payload pc H) as P1. destruct (obyte fe payload pc) as [a pc1]. cbn in P1.
  pose proof (obyte_pcSA fe payload pc1 ltac:(lia)) as P2. destruct (obyte fe payload pc1) as [b pc2]. cbn in *. lia.
Qed.

Lemma u32DSA_fun : forall d, Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  u32DSA d = (fst (u32_funSA (d_fe d) (to_bytes (d_prog d)) (d_pc d)), sd_pc d (snd (u32_funSA (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
Proof.
  intros d FB PC. unfold u32DSA, u32_funSA.
  rewrite (u16DSA_fun d FB PC). pose proof (u16_fun_pcSA (d_fe d) (to_bytes (d_prog d)) (d_pc d) PC) as P1.
  destruct (u16_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)) as [a pc1] eqn:E1. cbn [fst snd] in *.
  rewrite (u16DSA_fun (sd_pc d pc1)) by (rewrite ?d_prog_sd_pcSA, ?d_pc_sd_pcSA; first [exact FB| lia]).
  rewrite d_fe_sd_pcSA, d_prog_sd_pcSA, d_pc_sd_pcSA, sd_pc_sd_pcSA.
  destruct (u16_fun (d_fe d) (to_bytes (d_prog d)) pc1) as [b pc2]. reflexivity.
Qed.

Lemma u32_funSA_pc : forall fe payload pc, 0 <= pc -> pc <= snd (u32_funSA fe payload pc).
Proof.
  intros fe payload pc H. unfold u32_funSA.
  pose proof (u16_fun_pcSA fe payload pc H) as P1. destruct (u16_fun fe payload pc) as [a pc1]. cbn in P1.
  pose proof (u16_fun_pcSA fe payload pc1 ltac:(lia)) as P2. destruct (u16_fun fe payload pc1) as [b pc2]. cbn in *. lia.
Qed.

Lemma u64DSA_fun : forall d, Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  u64DSA d = (fst (u64_funSA (d_fe d) (to_bytes (d_prog d)) (d_pc d)), sd_pc d (snd (u64_funSA (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
Proof.
  intros d FB PC. unfold u64DSA, u64_funSA.
  rewrite (u32DSA_fun d FB PC). pose proof (u32_funSA_pc (d_fe d) (to_bytes (d_prog d)) (d_pc d) PC) as P1.
  destruct (u32_funSA (d_fe d) (to_bytes (d_prog d)) (d_pc d)) as [a pc1] eqn:E1. cbn [fst snd] in *.
  rewrite (u32DSA_fun (sd_pc d pc1)) by (rewrite ?d_prog_sd_pcSA, ?d_pc_sd_pcSA; first [exact FB| lia]).
  rewrite d_fe_sd_pcSA, d_prog_sd_pcSA, d_pc_sd_pcSA, sd_pc_sd_pcSA.
  destruct (u32_funSA (d_fe d) (to_bytes (d_prog d)) pc1) as [b pc2]. reflexivity.
Qed.



Lemma u64DSA_u32x2SA : forall (d : DS) (v : vmc) (payload : list byte),
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  payload = to_bytes (d_prog d) -> mv_frame_end v = d_fe d -> mv_pc v = d_pc d ->
  u64DSA d = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val v payload
               + 4294967296 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val
                   (set_pc v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_pc v payload)) payload,
              sd_pc d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_pc
                   (set_pc v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_pc v payload)) payload)).
Proof.
  intros d v payload FB PC -> FE PCV.
  assert (BR : forall fe pl p, u32_funSA fe pl p = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_fun fe pl p).
  { intros fe pl p. unfold u32_funSA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_fun, u16_fun.
    destruct (obyte fe pl p) as [a p1]. cbv beta iota. destruct (obyte fe pl p1) as [b p2]. cbv beta iota.
    destruct (obyte fe pl p2) as [c p3]. cbv beta iota. destruct (obyte fe pl p3) as [e p4]. cbv beta iota.
    f_equal. lia. }
  rewrite (u64DSA_fun d FB PC). unfold u64_funSA.
  rewrite (BR (d_fe d) (to_bytes (d_prog d)) (d_pc d)).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_pc.
  cbn [mv_frame_end mv_pc set_pc]. rewrite FE, PCV.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)) as [lo p1].
  cbn [fst snd]. rewrite (BR (d_fe d) (to_bytes (d_prog d)) p1).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_fun (d_fe d) (to_bytes (d_prog d)) p1) as [hi p2].
  reflexivity.
Qed.

 
Lemma set_pc_set_pcSA : forall (v : vmc) a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros v a b. destruct v; reflexivity. Qed.
Lemma mv_pc_set_pcSA : forall (v : vmc) a, mv_pc (set_pc v a) = a.
Proof. intros v a. destruct v; reflexivity. Qed.



Lemma bindD_pure_evalSA : forall {A B} (h : DS -> A * DS) (f : A -> MDA B) d s,
  bindD (pureD h) f d s = f (fst (h d)) (snd (h d)) s.
Proof. intros A B h f d s. unfold bindD, pureD. rewrite Monad.mbind_mret. destruct (h d); reflexivity. Qed.

Definition ser_valSA (zser_def : zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z)
           (zser_gz : zt -> Z -> GzStateS.gzst -> list Z) (zser_fd : zt -> Z -> list Z)
           (d : DS) (p : option zobj) (n : Z) : option (list Z) :=
  match p with
  | Some (DslZlibS.ZO_raw bs) | Some (DslZlibS.ZO_zbuf bs) => Some bs
  | Some (DslZlibS.ZO_def z ds) => Some (zser_def (d_t d) n z ds)
  | Some (DslZlibS.ZO_inf z st) => Some (zser_inf (d_t d) n z st)
  | Some (DslZlibS.ZO_gz g) => Some (zser_gz (d_t d) n g)
  | Some (DslZlibS.ZO_fd _) => Some (zser_fd (d_t d) n)
  | None => None
  end.
Definition ser_refusesSA (p : option zobj) : bool :=
  match p with Some (DslZlibS.ZO_def _ ds) => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslZlibD.dslp_win13 ds | _ => false end.
Lemma z_serS_evalSA : forall zser_def zser_inf zser_gz zser_fd kind p n (d : DS) s, ser_refusesSA p = false ->
  @DslZlibDS.z_serS PStateA aptrA psa_so set_so_psa zser_def zser_inf zser_gz zser_fd kind p n d s
  = Monad.mret (ser_valSA zser_def zser_inf zser_gz zser_fd d p n, d) s.
Proof.
  intros zser_def zser_inf zser_gz zser_fd kind p n d s NR. unfold DslZlibDS.z_serS, ser_valSA.
  destruct p as [[bs|bs|z ds|z st|g|fd]|]; try reflexivity; cbn [ser_refusesSA] in NR; try (rewrite NR; cbv iota);
    (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget; rewrite bindD_pure_evalSA; reflexivity).
Qed.
