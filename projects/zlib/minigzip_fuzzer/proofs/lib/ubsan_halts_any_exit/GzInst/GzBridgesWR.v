(** * GzInst.GzBridgesWR — the keep variants of the error tail's three callees at GzEnvW (       , 2026-11-03; TL
      15:03Z item 2, g-residue 15:30Z item 2:      road (B); gzio row 1 at alloc_forced_cfg, plain)

    g-residue's GzR/GzWriteApiE [errno_spec_r] / [strerror_spec_r] / [gz_error_stmt_r] are the base contracts with
    [wr_all wr_refused s L] added to the pre and [wr_all wr_refused s' L] to the post.  At W, [wr_refused] is
    GzBridgesWE's [wr_refusedW], which reads only the ghost's fd table and file system; and none of the three
    callees' models moves either (errno and strerror return at once, gz_error frees and mallocs, which change only
    the program part).  So each keep variant is its base contract with a model-only fact added:
    - [tleaves]: a property of every leaf of a model tree; [implM_keepL]: it joins any [implM] post;
    - [fdfs_keep act]: every [Ok] leaf of [act] from [s] has [s]'s fd table and file system; [fdfs_keep_ret] /
      [_bind] / [_lift] / [_mpick], and W's [g_malloc] / [g_free];
    - [cc_keepW]: a call contract at GzEnvW over such an act keeps any [W] that reads only those two fields;
    - [errno_r_of_baseW], [strerror_r_of_baseW], [gz_error_r_of_baseW]: the three keep variants from the base
      contracts, for every gz ops record at W whose [gret] / [gbind] are [mret] / [mbind] and whose
      [gmalloc] / [gfree] are W's (GzStW's [gzopsW] is one: [gzopsW_bind] / [gzopsW_ret], by [reflexivity]).
    No frame law is used. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  SysStep Nodes ITree Exec Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require GzReadCallsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzWriteApiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require MPres.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzEnv GzEnvW GzBridgesRW GzBridgesWE.
Import ListNotations.
Import OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** A property of every leaf of a tree. *)
Fixpoint tleaves {N R} (P : R -> Prop) (t : itree N R) : Prop :=
  match t with
  | Ret r => P r
  | Vis _ k => forall rsp, tleaves P (k rsp)
  | Pick k => forall bs, tleaves P (k bs)
  end.

Lemma tleaves_mono : forall {N R} (P P' : R -> Prop) (t : itree N R), tleaves P t -> (forall r, P r -> P' r) ->
  tleaves P' t.
Proof.
  intros N R P P' t. induction t as [r|n k IH|k IH]; intros H HP; cbn [tleaves] in *.
  - exact (HP r H).
  - intros rsp. exact (IH rsp (H rsp) HP).
  - intros bs. exact (IH bs (H bs) HP).
Qed.

(** Every [Ok] leaf of [act] from [s] keeps [s]'s fd table and file system. *)
Definition fdfs_keep {A} (act : M GSt A) : Prop :=
  forall s, tleaves (fun r => match r with
                              | Ok p => gs_fds (snd p) = gs_fds s /\ gs_fs (snd p) = gs_fs s
                              | Unr => True
                              end) (act s).

Lemma fdfs_keep_ret : forall {A} (a : A), fdfs_keep (mret a).
Proof. intros A a s. cbn. split; reflexivity. Qed.

Lemma fdfs_keep_unr : forall {A}, fdfs_keep (munr (A := A)).
Proof. intros A s. exact I. Qed.

Lemma fdfs_keep_bind : forall {A B} (m : M GSt A) (f : A -> M GSt B),
  fdfs_keep m -> (forall a, fdfs_keep (f a)) -> fdfs_keep (mbind m f).
Proof.
  intros A B m f Hm Hf s. unfold mbind, ebind. specialize (Hm s). revert Hm. generalize (m s) as t.
  induction t as [r|n k IH|k IH]; intros Hm; cbn [bind tleaves] in *.
  - destruct r as [|[a s1]]; cbn in *; [exact I|]. destruct Hm as [E1 E2].
    eapply tleaves_mono; [exact (Hf a s1)|]. intros [|[b s2]]; [tauto|]. cbn. intros [F1 F2].
    split; [rewrite F1; exact E1| rewrite F2; exact E2].
  - intros rsp. exact (IH rsp (Hm rsp)).
  - intros bs. exact (IH bs (Hm bs)).
Qed.

Lemma fdfs_keep_lift : forall {A} (c : M PState A), fdfs_keep (lift c).
Proof.
  intros A c s. unfold lift, ebind. generalize (c (gs_p s)) as t.
  induction t as [r|n k IH|k IH]; cbn [bind tleaves].
  - destruct r as [|[a p]]; cbn; [exact I| split; reflexivity].
  - intros rsp. exact (IH rsp).
  - intros bs. exact (IH bs).
Qed.

Lemma fdfs_keep_mpick : forall n, fdfs_keep (@mpick GSt n).
Proof. intros n s. cbn. intros bs. split; reflexivity. Qed.

(** A leaf property joins any [implM] post. *)
Lemma implM_keepL : forall {A} (m : M GSt A) s (Q : A -> GSt -> machine_state -> Prop) (W : GSt -> Prop) ms,
  implM psegs m s Q ms -> tleaves (fun r => match r with Ok p => W (snd p) | Unr => True end) (m s) ->
  implM psegs m s (fun a s' ms' => Q a s' ms' /\ W s') ms.
Proof.
  intros A m s Q W ms H L. unfold implM in *. revert ms H L. generalize (m s) as t.
  induction t as [r|n k IH|k IH]; intros ms H L; cbn [impl tleaves] in *.
  - eapply evt_mono; [exact H|]. intros ms' HQ. destruct r as [|[a s']]; cbn in *; [exact I| split; assumption].
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. exact (IH rsp _ (Hk rsp) (L rsp)).
  - destruct H as [bs H]. exists bs. exact (IH bs _ H (L bs)).
Qed.

(** [wr_all wr_refusedW] reads only the fd table and the file system. *)
Lemma wr_all_keepW : forall (L : list (Z * Z)) s s', gs_fds s' = gs_fds s -> gs_fs s' = gs_fs s ->
  wr_all wr_refusedW s L -> wr_all wr_refusedW s' L.
Proof.
  intros L s s' E1 E2 H. unfold wr_all in *. eapply Forall_impl; [| exact H].
  intros [fd n] (p & off & data & G & Fp & R). exists p, off, data. unfold gfd in *. rewrite E1, E2. cbn [fst snd].
  split; [exact G|]. split; [exact Fp| exact R].
Qed.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** W's malloc and free change only the program part. *)
Lemma fdfs_keep_g_malloc : forall n, fdfs_keep (g_malloc n).
Proof.
  intros n. unfold g_malloc. apply fdfs_keep_bind; [apply fdfs_keep_lift|]. intros [b|]; cbv beta iota;
    [|apply fdfs_keep_ret].
  unfold pick_z. apply fdfs_keep_bind; [apply fdfs_keep_bind; [apply fdfs_keep_mpick| intros; apply fdfs_keep_ret]|].
  intros; apply fdfs_keep_ret.
Qed.

Lemma fdfs_keep_g_free : forall o, fdfs_keep (g_free o).
Proof. intros [p|]; unfold g_free; [apply fdfs_keep_lift| apply fdfs_keep_ret]. Qed.

(** A call contract at GzEnvW over an act that keeps the fd table and the file system keeps any [W] of those. *)
Lemma cc_keepW : forall {A} pc stk O (act : M GSt A) X K O'
    (pre : gcl -> GSt -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (R : A -> GSt -> mem -> word -> Prop) (W : GSt -> Prop),
  fdfs_keep act -> (forall s s', gs_fds s' = gs_fds s -> gs_fs s' = gs_fs s -> W s -> W s') ->
  call_contract psegs genvW gframeW pc stk O act X K O' pre R ->
  call_contract psegs genvW gframeW pc stk O act X K O'
    (fun c s m sp a0 a1 a2 a3 a4 a5 a6 a7 => pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 /\ W s)
    (fun r s' m' a0' => R r s' m' a0' /\ W s').
Proof.
  intros A pc stk O act X K O' pre R W HK HW H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
    s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Henv [Hpre Ws] Hlo Hsp Hfc.
  pose proof (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c
                s lo Henv Hpre Hlo Hsp Hfc) as Hi.
  pose proof (implM_keepL act s _ (fun s' => gs_fds s' = gs_fds s /\ gs_fs s' = gs_fs s) _ Hi (HK s)) as Hj.
  eapply implM_mono; [exact Hj|]. intros r s' ms' [HQ [E1 E2]].
  unfold gz_post in *.
  destruct HQ as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17
                  & E & H1 & H2 & H3 & H4 & H5).
  exists x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17. cbv beta.
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  split; [exact H5| exact (HW s s' E1 E2 Ws)].
Qed.

Context {DS IS : Type}.
Variable gops : gz_ops (M GSt) gptr DS IS.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis GBIND : forall A B (x : M GSt A) (f : A -> M GSt B), gbind gops x f = mbind x f.
Hypothesis GMALLOC : forall n, fdfs_keep (gmalloc gops n).
Hypothesis GFREE : forall o, fdfs_keep (gfree gops o).

(** __errno_location, the refusals kept. *)
Lemma errno_r_of_baseW : forall es,
  GzReadCallsG.errno_spec psegs gops es genvW gframeW errno_atW ->
  errno_spec_r psegs gops es genvW gframeW errno_atW wr_refusedW.
Proof using GRET.
  intros es H L O Kx e.
  apply (cc_keepW _ _ O (gret gops tt) [] Kx (fun _ => O) _ _ (fun s => wr_all wr_refusedW s L));
    [rewrite GRET; apply fdfs_keep_ret| exact (wr_all_keepW L)| exact (H O Kx e)].
Qed.

(** strerror, the refusals kept. *)
Lemma strerror_r_of_baseW : forall ss,
  GzReadCallsG.strerror_spec psegs gops ss genvW gframeW ->
  strerror_spec_r psegs gops ss genvW gframeW wr_refusedW.
Proof using GRET.
  intros ss H L O Kx e He.
  apply (cc_keepW _ _ O (gret gops tt) [] Kx (fun _ => O) _ _ (fun s => wr_all wr_refusedW s L));
    [rewrite GRET; apply fdfs_keep_ret| exact (wr_all_keepW L)| exact (H O Kx e He)].
Qed.

(** gz_error's model keeps the fd table and the file system (GzM/MPres at [fdfs_keep]). *)
Lemma fdfs_keep_gz_error : forall g err msg, fdfs_keep (gz_error gops g err msg).
Proof using GRET GBIND GMALLOC GFREE.
  intros g err msg.
  apply (MPres.P_gz_error gops (fun A m => @fdfs_keep A m)).
  - intros A a. rewrite GRET. apply fdfs_keep_ret.
  - intros A B m f Hm Hf. rewrite GBIND. exact (fdfs_keep_bind m f Hm Hf).
  - exact GMALLOC.
  - exact GFREE.
Qed.

(** gz_error, the refusals kept. *)
Lemma gz_error_r_of_baseW : forall pc_of stack_of,
  gz_error_stmt psegs gops pc_of stack_of gaddr genvW gframeW ->
  gz_error_stmt_r psegs gops pc_of stack_of gaddr genvW gframeW wr_refusedW.
Proof using GRET GBIND GMALLOC GFREE.
  intros pc_of stack_of H L g err msg M Orest nxt inp outp start skip how eof past rst pad0 pad1
    H1 H2 H3 H4 H5 H6 H7 H8 H9. cbv zeta.
  apply (cc_keepW _ _ _ (gz_error gops g err msg) [] _ _ _ _ (fun s => wr_all wr_refusedW s L));
    [apply fdfs_keep_gz_error| exact (wr_all_keepW L)|].
  exact (H g err msg M Orest nxt inp outp start skip how eof past rst pad0 pad1 H1 H2 H3 H4 H5 H6 H7 H8 H9).
Qed.

End WithCeiling.
