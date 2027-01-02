(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DslRunD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr DslZlibS.zt DslZlibS.zobj).

 
Definition u8D (d : DS) : Z * DS := if d_fe d <=? d_pc d then (0, d) else (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1)).
Definition u16D (d : DS) : Z * DS := let '(a, d1) := u8D d in let '(b, d2) := u8D d1 in (a + 256 * b, d2).
Definition u32D (d : DS) : Z * DS := let '(a, d1) := u16D d in let '(b, d2) := u16D d1 in (a + 65536 * b, d2).
Definition u64D (d : DS) : Z * DS := let '(lo, d1) := u32D d in let '(hi, d2) := u32D d1 in (lo + 4294967296 * hi, d2).

Lemma bindD_pure_eval : forall {A B} (h : DS -> A * DS) (f : A -> MDP B) d s,
  bindD (pureD h) f d s = f (fst (h d)) (snd (h d)) s.
Proof. intros A B h f d s. unfold bindD, pureD. rewrite Monad.mbind_mret. destruct (h d); reflexivity. Qed.

Lemma dsl_u8_pure : @dsl_u8 PState bptr DslZlibS.zt DslZlibS.zobj = pureD u8D.
Proof. reflexivity. Qed.
Lemma dsl_u8_eval : forall d s, @dsl_u8 PState bptr DslZlibS.zt DslZlibS.zobj d s = Monad.mret (u8D d) s.
Proof. intros d s. reflexivity. Qed.



Lemma dsl_u16_pure : @dsl_u16 PState bptr DslZlibS.zt DslZlibS.zobj = pureD u16D.
Proof.
  unfold dsl_u16. rewrite dsl_u8_pure. apply functional_extensionality. intros d. apply functional_extensionality. intros s.
  rewrite bindD_pure_eval. rewrite bindD_pure_eval. unfold pureD, ret, retD, u16D.
  destruct (u8D d) as [a d1]. cbn [fst snd]. destruct (u8D d1) as [b d2]. reflexivity.
Qed.
Lemma dsl_u16_eval : forall d s, @dsl_u16 PState bptr DslZlibS.zt DslZlibS.zobj d s = Monad.mret (u16D d) s.
Proof.
  

  assert (BE : forall (A B : Type) (m0 : MDP A) (f : A -> MDP B) (d0 : DS) s0 (x : A * DS),
      m0 d0 s0 = Monad.mret x s0 -> bindD m0 f d0 s0 = f (fst x) (snd x) s0)
    by (intros A B m0 f d0 s0 x E; unfold bindD, Monad.mbind; cbv beta; rewrite E; reflexivity).
  intros d s. unfold dsl_u16.
  rewrite (BE _ _ _ _ d s (u8D d) (dsl_u8_eval d s)). cbv beta.
  rewrite (BE _ _ _ _ (snd (u8D d)) s (u8D (snd (u8D d))) (dsl_u8_eval _ s)). cbv beta.
  unfold u16D. destruct (u8D d) as [a d1]. cbn [fst snd]. destruct (u8D d1) as [b d2]. reflexivity.
Qed.



Lemma dsl_u32_pure : @dsl_u32 PState bptr DslZlibS.zt DslZlibS.zobj = pureD u32D.
Proof.
  unfold dsl_u32. rewrite dsl_u16_pure. apply functional_extensionality. intros d. apply functional_extensionality. intros s.
  rewrite bindD_pure_eval. rewrite bindD_pure_eval. unfold pureD, ret, retD, u32D.
  destruct (u16D d) as [a d1]. cbn [fst snd]. destruct (u16D d1) as [b d2]. reflexivity.
Qed.
Lemma dsl_u32_eval : forall d s, @dsl_u32 PState bptr DslZlibS.zt DslZlibS.zobj d s = Monad.mret (u32D d) s.
Proof.
  

  assert (BE : forall (A B : Type) (m0 : MDP A) (f : A -> MDP B) (d0 : DS) s0 (x : A * DS),
      m0 d0 s0 = Monad.mret x s0 -> bindD m0 f d0 s0 = f (fst x) (snd x) s0)
    by (intros A B m0 f d0 s0 x E; unfold bindD, Monad.mbind; cbv beta; rewrite E; reflexivity).
  intros d s. unfold dsl_u32.
  rewrite (BE _ _ _ _ d s (u16D d) (dsl_u16_eval d s)). cbv beta.
  rewrite (BE _ _ _ _ (snd (u16D d)) s (u16D (snd (u16D d))) (dsl_u16_eval _ s)). cbv beta.
  unfold u32D. destruct (u16D d) as [a d1]. cbn [fst snd]. destruct (u16D d1) as [b d2]. reflexivity.
Qed.



Lemma dsl_u64_pure : @dsl_u64 PState bptr DslZlibS.zt DslZlibS.zobj = pureD u64D.
Proof.
  unfold dsl_u64. rewrite dsl_u32_pure. apply functional_extensionality. intros d. apply functional_extensionality. intros s.
  rewrite bindD_pure_eval. rewrite bindD_pure_eval. unfold pureD, ret, retD, u64D.
  destruct (u32D d) as [a d1]. cbn [fst snd]. destruct (u32D d1) as [b d2]. reflexivity.
Qed.
Lemma dsl_u64_eval : forall d s, @dsl_u64 PState bptr DslZlibS.zt DslZlibS.zobj d s = Monad.mret (u64D d) s.
Proof.
  

  assert (BE : forall (A B : Type) (m0 : MDP A) (f : A -> MDP B) (d0 : DS) s0 (x : A * DS),
      m0 d0 s0 = Monad.mret x s0 -> bindD m0 f d0 s0 = f (fst x) (snd x) s0)
    by (intros A B m0 f d0 s0 x E; unfold bindD, Monad.mbind; cbv beta; rewrite E; reflexivity).
  intros d s. unfold dsl_u64.
  rewrite (BE _ _ _ _ d s (u32D d) (dsl_u32_eval d s)). cbv beta.
  rewrite (BE _ _ _ _ (snd (u32D d)) s (u32D (snd (u32D d))) (dsl_u32_eval _ s)). cbv beta.
  unfold u64D. destruct (u32D d) as [a d1]. cbn [fst snd]. destruct (u32D d1) as [b d2]. reflexivity.
Qed.

 
Definition u32_funP (fe : Z) (payload : list byte) (pc0 : Z) : Z * Z :=
  let '(a, pc1) := u16_fun fe payload pc0 in let '(b, pc2) := u16_fun fe payload pc1 in (a + 65536 * b, pc2).

Lemma u8D_fun : forall d, Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  u8D d = (fst (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)), sd_pc d (snd (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
Proof.
  intros d FB PC. unfold u8D, obyte.
  destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|GT].
  - replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst snd]. f_equal. destruct d; reflexivity.
  - replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd]. rewrite zbyte_at_to_bytes by assumption. reflexivity.
Qed.

Lemma sd_pc_sd_pc : forall (d : DS) a b, sd_pc (sd_pc d a) b = sd_pc d b.
Proof. intros d a b. destruct d; reflexivity. Qed.
Lemma d_fe_sd_pc : forall (d : DS) a, d_fe (sd_pc d a) = d_fe d.  Proof. intros d a; destruct d; reflexivity. Qed.
Lemma d_prog_sd_pc : forall (d : DS) a, d_prog (sd_pc d a) = d_prog d.  Proof. intros d a; destruct d; reflexivity. Qed.
Lemma d_pc_sd_pc : forall (d : DS) a, d_pc (sd_pc d a) = a.  Proof. intros d a; destruct d; reflexivity. Qed.

Lemma obyte_pc : forall fe payload pc, 0 <= pc -> pc <= snd (obyte fe payload pc).
Proof. intros fe payload pc H. unfold obyte. destruct (pc <? fe); cbn; lia. Qed.

Lemma u16D_fun : forall d, Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  u16D d = (fst (u16_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)), sd_pc d (snd (u16_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
Proof.
  intros d FB PC. unfold u16D, u16_fun.
  rewrite (u8D_fun d FB PC). pose proof (obyte_pc (d_fe d) (to_bytes (d_prog d)) (d_pc d) PC) as P1.
  destruct (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)) as [a pc1] eqn:E1. cbn [fst snd] in *.
  rewrite (u8D_fun (sd_pc d pc1)) by (rewrite ?d_prog_sd_pc, ?d_pc_sd_pc; first [exact FB| lia]).
  rewrite d_fe_sd_pc, d_prog_sd_pc, d_pc_sd_pc, sd_pc_sd_pc.
  destruct (obyte (d_fe d) (to_bytes (d_prog d)) pc1) as [b pc2]. reflexivity.
Qed.

Lemma u16_fun_pc : forall fe payload pc, 0 <= pc -> pc <= snd (u16_fun fe payload pc).
Proof.
  intros fe payload pc H. unfold u16_fun.
  pose proof (obyte_pc fe payload pc H) as P1. destruct (obyte fe payload pc) as [a pc1]. cbn in P1.
  pose proof (obyte_pc fe payload pc1 ltac:(lia)) as P2. destruct (obyte fe payload pc1) as [b pc2]. cbn in *. lia.
Qed.

Lemma u32D_fun : forall d, Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  u32D d = (fst (u32_funP (d_fe d) (to_bytes (d_prog d)) (d_pc d)), sd_pc d (snd (u32_funP (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
Proof.
  intros d FB PC. unfold u32D, u32_funP.
  rewrite (u16D_fun d FB PC). pose proof (u16_fun_pc (d_fe d) (to_bytes (d_prog d)) (d_pc d) PC) as P1.
  destruct (u16_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)) as [a pc1] eqn:E1. cbn [fst snd] in *.
  rewrite (u16D_fun (sd_pc d pc1)) by (rewrite ?d_prog_sd_pc, ?d_pc_sd_pc; first [exact FB| lia]).
  rewrite d_fe_sd_pc, d_prog_sd_pc, d_pc_sd_pc, sd_pc_sd_pc.
  destruct (u16_fun (d_fe d) (to_bytes (d_prog d)) pc1) as [b pc2]. reflexivity.
Qed.

Lemma u32_funP_pc : forall fe payload pc, 0 <= pc -> pc <= snd (u32_funP fe payload pc).
Proof.
  intros fe payload pc H. unfold u32_funP.
  pose proof (u16_fun_pc fe payload pc H) as P1. destruct (u16_fun fe payload pc) as [a pc1]. cbn in P1.
  pose proof (u16_fun_pc fe payload pc1 ltac:(lia)) as P2. destruct (u16_fun fe payload pc1) as [b pc2]. cbn in *. lia.
Qed.

Lemma u64_fun_u32 : forall fe payload pc,
  u64_fun fe payload pc = (let '(lo, pc1) := u32_funP fe payload pc in let '(hi, pc2) := u32_funP fe payload pc1 in (lo + 4294967296 * hi, pc2)).
Proof.
  intros fe payload pc. unfold u64_fun, u32_funP.
  destruct (u16_fun fe payload pc) as [a pc1]. destruct (u16_fun fe payload pc1) as [b pc2].
  destruct (u16_fun fe payload pc2) as [c pc3]. destruct (u16_fun fe payload pc3) as [e pc4]. f_equal. lia.
Qed.

Lemma u64D_fun : forall d, Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  u64D d = (fst (u64_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)), sd_pc d (snd (u64_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
Proof.
  intros d FB PC. unfold u64D. rewrite u64_fun_u32.
  rewrite (u32D_fun d FB PC). pose proof (u32_funP_pc (d_fe d) (to_bytes (d_prog d)) (d_pc d) PC) as P1.
  destruct (u32_funP (d_fe d) (to_bytes (d_prog d)) (d_pc d)) as [a pc1] eqn:E1. cbn [fst snd] in *.
  rewrite (u32D_fun (sd_pc d pc1)) by (rewrite ?d_prog_sd_pc, ?d_pc_sd_pc; first [exact FB| lia]).
  rewrite d_fe_sd_pc, d_prog_sd_pc, d_pc_sd_pc, sd_pc_sd_pc.
  destruct (u32_funP (d_fe d) (to_bytes (d_prog d)) pc1) as [b pc2]. reflexivity.
Qed.

Lemma lengthN_length : forall {A} (l : list A), DslBytes.lengthN l = N.of_nat (length l).
Proof. intros A l. induction l as [|x l IH]; cbn [DslBytes.lengthN length]; [reflexivity|]. rewrite IH. lia. Qed.

 


Definition ser_val (zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z)
           (zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z) (zser_fd : DslZlibS.zt -> Z -> list Z)
           (d : DS) (p : option DslZlibS.zobj) (n : Z) : option (list Z) :=
  match p with
  | Some (DslZlibS.ZO_raw bs) | Some (DslZlibS.ZO_zbuf bs) => Some bs
  | Some (DslZlibS.ZO_def z ds) => Some (zser_def (d_t d) n z ds)
  | Some (DslZlibS.ZO_inf z st) => Some (zser_inf (d_t d) n z st)
  | Some (DslZlibS.ZO_gz g) => Some (zser_gz (d_t d) n g)
  | Some (DslZlibS.ZO_fd _) => Some (zser_fd (d_t d) n)
  | None => None
  end.
Definition ser_refuses (p : option DslZlibS.zobj) : bool :=
  match p with Some (DslZlibS.ZO_def _ ds) => dslp_win13 ds | _ => false end.
Lemma z_serS_eval : forall zser_def zser_inf zser_gz zser_fd kind p n (d : DS) s, ser_refuses p = false ->
  @DslZlibDS.z_serS PState bptr ps_so set_so_ps zser_def zser_inf zser_gz zser_fd kind p n d s
  = Monad.mret (ser_val zser_def zser_inf zser_gz zser_fd d p n, d) s.
Proof.
  intros zser_def zser_inf zser_gz zser_fd kind p n d s NR. unfold DslZlibDS.z_serS, ser_val.
  destruct p as [[bs|bs|z ds|z st|g|fd]|]; try reflexivity; cbn [ser_refuses] in NR; try (rewrite NR; cbv iota);
    (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget; rewrite bindD_pure_eval; reflexivity).
Qed.
