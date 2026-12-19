(** * GzInst.GzEnvWT — GzEnv's heap-only callee bridges carried to GzStW's W env (       ,    's instance layer,
      pilot; gzio row 1 under R1 at alloc_forced_cfg; DRAFT in        's R1 twin)

    A callee whose model action reads and writes only the heap keeps its GzEnv contract in GzEnvW's world.  Run
    from the ghost with no fd ([gclean s]), it is the same heap program, and its final states are [s]'s with the
    heap changed ([gref_clean]).
    - [GRefC]: GzD/GRef's [GRef] the other way round (a GSt refinement of [cg] is a PState one of [cp]); [GRefB]
      both ways; [GRefB_ret] / [_lift] / [_bind] / [_pick];
    - [gref_clean]: a refinement of [cg] from [gclean s] is one from [s];
    - [loc_cell_gframe]: GzEnv's frame keeps the locale cell (a static of the caller's);
    - [genvW_post]: GzEnv's post at [set_p p (gclean s)] is GzEnvW's at [set_p p s];
    - malloc, free, free(NULL) at GzStW ([g_malloc_specW], [g_free_specW], [g_free_null_specW]), from GzMem's. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  ITree Nodes Exec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Z_dview.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzD Require Import GRef.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* GRef both ways                                                            *)
(* ------------------------------------------------------------------------- *)

Section Both.
Context {CE__ : Ceiling}.
Variable segs : list Segment.

Definition GRefC {A} (cg : M GSt A) (cp : M PState A) : Prop :=
  forall s (Q : A -> GSt -> machine_state -> Prop) ms,
    implM segs cg s Q ms -> implM segs cp (gs_p s) (fun a p ms' => Q a (set_p p s) ms') ms.

Definition GRefB {A} (cg : M GSt A) (cp : M PState A) : Prop := GRef segs cg cp /\ GRefC cg cp.

(** A post the machine reaches after more steps is a post. *)
Lemma impl_post_evt : forall {R} (t : itree node R) (Q : R -> machine_state -> Prop) ms,
  impl segs (at_node segs) t (fun r ms' => evt segs (Q r) ms') ms -> impl segs (at_node segs) t Q ms.
Proof.
  induction t as [r|n k IH|k IH]; intros Q ms H; cbn in *.
  - eapply evt_cut; [exact H|]. intros ms' H'. exact H'.
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. apply IH. apply Hk.
  - destruct H as [bs H]. exists bs. apply IH. exact H.
Qed.

Lemma GRefC_ret : forall {A} (a : A), GRefC (mret a) (mret a).
Proof. intros A a [p f fs] Q ms H. exact H. Qed.

Lemma GRefC_pick : forall n, GRefC (mpick n) (mpick n).
Proof. intros n [p f fs] Q ms H. exact H. Qed.

Lemma GRef_pick : forall n, GRef segs (mpick n) (mpick n).
Proof. intros n [p f fs] Q ms H. exact H. Qed.

Lemma GRefC_lift : forall {A} (c : M PState A), GRefC (lift c) c.
Proof.
  intros A c s Q ms H. unfold implM, lift, ebind in *. apply impl_post_evt.
  eapply impl_mono; [exact (impl_bind_inv segs _ _ _ _ H)|]. intros [|[a p]] ms' Hx; cbn in Hx |- *.
  - apply evt_done. exact I.
  - exact Hx.
Qed.

Lemma GRefC_bind : forall {A B} (cg : M GSt A) (cp : M PState A) (kg : A -> M GSt B) (kp : A -> M PState B),
  GRefC cg cp -> (forall a, GRefC (kg a) (kp a)) -> GRefC (mbind cg kg) (mbind cp kp).
Proof.
  intros A B cg cp kg kp Hc Hk s Q ms H.
  assert (H1 : implM segs cg s (fun a s1 ms1 => implM segs (kg a) s1 Q ms1) ms).
  { unfold implM, mbind, ebind in *. eapply impl_mono; [exact (impl_bind_inv segs _ _ _ _ H)|].
    intros [|[a s1]] ms' Hx; cbn in Hx |- *; [exact I| exact Hx]. }
  apply Hc in H1. eapply implM_bind; [exact H1|]. intros a p ms1 H2. apply Hk in H2. exact H2.
Qed.

Lemma GRefB_ret : forall {A} (a : A), GRefB (mret a) (mret a).
Proof. intros A a. split; [apply GRef_ret| apply GRefC_ret]. Qed.

Lemma GRefB_pick : forall n, GRefB (mpick n) (mpick n).
Proof. intros n. split; [apply GRef_pick| apply GRefC_pick]. Qed.

Lemma GRefB_lift : forall {A} (c : M PState A), GRefB (lift c) c.
Proof. intros A c. split; [apply GRef_lift| apply GRefC_lift]. Qed.

Lemma GRefB_bind : forall {A B} (cg : M GSt A) (cp : M PState A) (kg : A -> M GSt B) (kp : A -> M PState B),
  GRefB cg cp -> (forall a, GRefB (kg a) (kp a)) -> GRefB (mbind cg kg) (mbind cp kp).
Proof.
  intros A B cg cp kg kp [G C] Hk. split.
  - apply GRef_bind; [exact G| intros a; exact (proj1 (Hk a))].
  - apply GRefC_bind; [exact C| intros a; exact (proj2 (Hk a))].
Qed.

(** The transfer: a heap-only action's refinement from the ghost with no fd is one from [s]. *)
Lemma gref_clean : forall {A} (cg : M GSt A) (cp : M PState A) s (Qc Q : A -> GSt -> machine_state -> Prop) ms,
  GRefB cg cp -> implM segs cg (gclean s) Qc ms ->
  (forall a p ms', Qc a (set_p p (gclean s)) ms' -> Q a (set_p p s) ms') -> implM segs cg s Q ms.
Proof.
  intros A cg cp s Qc Q ms [G C] H HQ. apply G. apply C in H.
  eapply implM_mono; [exact H|]. intros a p ms' Hq. exact (HQ a p ms' Hq).
Qed.

End Both.

(* ------------------------------------------------------------------------- *)
(* The heap actions                                                          *)
(* ------------------------------------------------------------------------- *)

Section Heap.
Context {CE__ : Ceiling}.
Variable segs : list Segment.

Definition c_malloc (n : Z) : M PState (option gptr) :=
  mbind (raw_malloc n) (fun r =>
    match r with
    | None => mret None
    | Some b => mbind (mbind (mpick 1) (fun bs => mret (hd 0 bs))) (fun a => mret (Some (b, a)))
    end).

Definition c_free (o : option gptr) : M PState unit :=
  match o with None => mret tt | Some p => raw_free (fst p) end.

Lemma g_malloc_grefb : forall n, GRefB segs (g_malloc n) (c_malloc n).
Proof.
  intros n. unfold g_malloc, c_malloc, pick_z. apply GRefB_bind; [apply GRefB_lift|].
  intros [b|]; [| apply GRefB_ret]. apply GRefB_bind; [| intros; apply GRefB_ret].
  apply GRefB_bind; [apply GRefB_pick| intros; apply GRefB_ret].
Qed.

Lemma g_free_grefb : forall o, GRefB segs (g_free o) (c_free o).
Proof. intros [p|]; cbn [g_free c_free]; [apply GRefB_lift| apply GRefB_ret]. Qed.

End Heap.

(* ------------------------------------------------------------------------- *)
(* GzEnv's post read at GzEnvW                                               *)
(* ------------------------------------------------------------------------- *)

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Lemma gclean_set_p : forall p s, gclean (set_p p s) = set_p p (gclean s).
Proof. intros p [p0 f fs]. reflexivity. Qed.

(** The locale cell is a static of the caller's ([gstatic]), so GzEnv's frame keeps it. *)
Lemma loc_cell_gframe : forall c s s' m m' sp, gframe c s s' m m' sp [] -> loc_cell m -> loc_cell m'.
Proof.
  intros c s s' m m' sp [F _] L. unfold loc_cell in *. apply (rw_cells_agree m m' _ _ L).
  intros a Ha. cbn [cells_size csize] in Ha.
  apply (F a); [unfold LOCALE_CELL, RATP in Ha; lia| | exact I].
  right; right. unfold gstatic, LOCALE_CELL, RATP, RELRO_LO, RELRO_HI, MgU.MallocP.RMallocRep.RLIBC, RCTX, RERRNO, RSSP_GUARD,
    MgU.MallocP.RMallocRep.RGOT_SSP in *. lia.
Qed.

(** GzEnv's post for a heap-only callee (no client write), at the ghost [set_p p (gclean s)], is GzEnvW's at
    [set_p p s]. *)
Lemma genvW_post : forall {A} (a : A) p (K : list (Z * Z)) (O' : A -> list (gptr * Z))
    (R : A -> GSt -> mem -> word -> Prop)
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ms',
  loc_cell m -> (forall m' a0, R a (set_p p (gclean s)) m' a0 -> R a (set_p p s) m' a0) ->
  gz_post usegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c (gclean s) m lo [] K O' R a
    (set_p p (gclean s)) ms' ->
  gz_post usegs genvW gframeW ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] K O' R a (set_p p s) ms'.
Proof.
  intros A a p K O' R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ms' L HR
    (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & -> & Hfc & E & Fr & Kp
     & Hr).
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [split; [rewrite gclean_set_p; exact E| exact (loc_cell_gframe _ _ _ _ _ _ Fr L)]|].
  split; [split; [rewrite gclean_set_p; exact Fr| intros fd H; exact H]|].
  split; [exact Kp| exact (HR m' _ Hr)].
Qed.

(* ------------------------------------------------------------------------- *)
(* malloc and free at GzStW                                                  *)
(* ------------------------------------------------------------------------- *)

Context {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Local Notation opsW := (gzopsW strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                                i_end).
Variable cstk : gz_callee -> Z.
Hypothesis CSTK_MALLOC : RMALLOC_STACK <= cstk CMalloc.
Hypothesis CSTK_FREE : RFREE_STACK <= cstk CFree.

Lemma g_malloc_specW : malloc_spec usegs opsW gzio_callee_pc_u cstk gaddr genvW gframeW.
Proof.
  intros O n Hn ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo [E L] Hpre Hlo Hsp Hfc.
  pose proof (@g_malloc_spec _ _ _ _ strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                i_reset i_end cstk CSTK_MALLOC O n Hn ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c (gclean s) lo E Hpre Hlo Hsp Hfc) as B.
  cbn [gmalloc gzops gzopsW] in B |- *.
  apply (gref_clean usegs _ _ s _ _ _ (g_malloc_grefb usegs n) B).
  intros r p ms' Hq. eapply genvW_post; [exact L| intros ? ? H; exact H| exact Hq].
Qed.

Lemma g_free_specW : free_spec usegs opsW gzio_callee_pc_u cstk gaddr genvW gframeW.
Proof.
  intros O1 O2 q n ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo [E L] Hpre Hlo Hsp Hfc.
  pose proof (@g_free_spec _ _ _ _ strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                i_reset i_end cstk CSTK_FREE O1 O2 q n ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c (gclean s) lo E Hpre Hlo Hsp Hfc) as B.
  cbn [gfree gzops gzopsW] in B |- *.
  apply (gref_clean usegs _ _ s _ _ _ (g_free_grefb usegs (Some q)) B).
  intros r p ms' Hq. eapply genvW_post; [exact L| intros ? ? H; exact H| exact Hq].
Qed.

Lemma g_free_null_specW : free_null_spec usegs opsW gzio_callee_pc_u cstk gaddr genvW gframeW.
Proof.
  intros O ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo [E L] Hpre Hlo Hsp Hfc.
  pose proof (@g_free_null_spec _ _ _ _ strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
                i_inflate i_reset i_end cstk O ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                s9 s10 s11 t3 t4 t5 t6 F fc m c (gclean s) lo E Hpre Hlo Hsp Hfc) as B.
  cbn [gfree gzops gzopsW] in B |- *.
  apply (gref_clean usegs _ _ s _ _ _ (g_free_grefb usegs None) B).
  intros r p ms' Hq. eapply genvW_post; [exact L| intros ? ? H; exact H| exact Hq].
Qed.

End WithCeiling.
