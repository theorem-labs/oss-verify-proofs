(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import A.Shadow B.RT_iface B.RT_rep B.RT_artfacts B.RT_iclifts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require B.D_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.GzContractsB GzB.GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzAW.GzCreditA GzBW.GzWriteContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBW.PGzputsB GzBW.PGzfwriteB GzBW.PGzflushB GzBW.PGzputcOkB GzBW.PGzwriteB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzB.PGzgetcOkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.RT_stackmalloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzEnvB GzBInst.GzObsB GzBInst.GzZrdB GzBInst.GzZriBL GzBInst.GzFkA GzBInst.GzStackB GzBInst.GzCCalleesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBH.HarnessB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** errno's cell (4 bytes at TP_A - 164) is a client static: one of CLIENT_STATIC's ranges holds it, clear of
    RT_STATIC and of the lib's cells ([gA_cl_errnoR] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzApiInstR.v, [gA_cl_errno] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsCloseA.v). *)
Local Ltac st_range pick :=
  eexists _, _; split; [unfold CLIENT_STATIC; cbn [In]; pick|];
  unfold D_defs.TP_A; split; [lia|]; split; [lia|];
  let x := fresh "x" in let Hx := fresh "Hx" in let Hin := fresh "Hin" in
  split;
  intros x Hx (? & ? & Hin & ?); cbv [RT_STATIC D_libiface.LIB_FP] in Hin; cbn [In] in Hin;
  repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; lia|]); destruct Hin.

Lemma gA_cl_errnoW : forall c s sp, gclientA c s sp (D_defs.TP_A - 164) 4.
Proof.
  intros c s sp. right; left.
  first [ st_range ltac:(left; reflexivity) | st_range ltac:(right; left; reflexivity)
        | st_range ltac:(do 2 right; left; reflexivity) | st_range ltac:(do 3 right; left; reflexivity)
        | st_range ltac:(do 4 right; left; reflexivity) | st_range ltac:(do 5 right; left; reflexivity) ].
Qed.

Section ApiInstWL.
Context {CE : Ceiling}.
Context {DS : Type}.
(** The variables of the walk-instance section of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsWalkA.v. *)
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Ceiling -> Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : Ceiling -> DS -> M GSt Z.
Variable i_init2 : Ceiling -> M GSt (gptr + Z).
Variable i_inflate : gptr -> list Z -> Z -> M GSt (gptr * Z * list Z * Z * option (list Z)).
Variable i_reset : gptr -> gptr.
Variable i_end : Ceiling -> gptr -> M GSt Z.
Variable gfuel : nat.
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variable dinv : deflate_state -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : gptr -> Z).
Variable cstack_of : gz_callee -> Z.
Variable xs : gz_xcA -> Z.
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 : Z).

Local Notation GOPS := (@gzops CE DS gptr strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
                          (i_init2 CE) i_inflate i_reset (i_end CE)).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstack_of xs).

Lemma gA_dblocks_len6 : forall d, (length (DBL d) <= 6)%nat.
Proof. intros d. unfold dblocksA. cbn [length]. lia. Qed.
Lemma gA_iblocks_len6 : forall i : gptr, (length (IInstance.iblocks i) <= 6)%nat.
Proof. intros i. unfold IInstance.iblocks. cbn [length]. lia. Qed.

Hypothesis CR_C : 0 <= crC.
Hypothesis CR_K : 0 <= crK.
Hypothesis CR_phi : forall d, 0 <= crphi d.
Hypothesis CR_PHI0 : 0 <= crPHI0.
(** The gz-internal callees at the instance (gz_write is gA_gz_write_inst below). *)
Hypothesis HZERO : gz_zero_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Hypothesis HCOMP : gz_comp_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
(** gz_error at the instance (1.4's gzputs / gzfwrite / gzflush / gzputc call it). *)
Hypothesis HERR : gz_error_stmtA GOPS gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.

(** A caller's stack budget covers a callee's: GzStackA's frA over the callee list (frA_le), the leaf budget over
    every callee and RT_STACK (leafA_cs, leafA_rt). *)
Local Ltac stkfill :=
  cbv [gstkA sk_Gzputs sk_Gzfwrite sk_Gzflush sk_Gzputc];
  first [ eapply frA_le; [left; reflexivity | apply leafA_cs | lia]
        | eapply frA_le; [left; reflexivity | apply leafA_rt | lia]
        | eapply frA_le; [left; reflexivity | apply leafA_xs | lia]
        | eapply frA_le; [right; left; reflexivity | lia | lia]
        | eapply frA_le; [right; right; left; reflexivity | lia | lia]
        | eapply frA_le; [right; right; right; left; reflexivity | lia | lia] ].

(** gzputc's kept-frame premise (cl_push law 8; `0 <= f` on the shadow case only, as fix (B)'s PGzputcOkB). *)
Hypothesis HKEPTF : forall c s s' m m' sp X f k (x : word), gframeA c s s' m m' sp X -> In (f, k) (clA_frames c) ->
  (f <= bv_unsigned x < f + fs_size k - 8 \/ 0 <= f /\ shad f <= bv_unsigned x < shad (f + fs_size k)) ->
  outside X (bv_unsigned x) -> m' x = m x.

(** GzEnvB's cl_push facts in gzputc's argument order. *)
Lemma push_env_instW : forall c fk s m O sp tp lo, genvA c s m O sp tp lo -> fst fk + fs_size (snd fk) <= lo ->
  Forall (fun iv => snd iv <= fst fk \/ fst fk + fs_size (snd fk) <= fst iv) (fp_of gaddr O) ->
  SEGTOP_A <= fst fk ->
  genvA (cl_pushA c fk) s m O sp tp lo.
Proof.
  intros c fk s m O sp tp lo E H1 H2 H3. apply (gA_push_env_in c s m O sp tp lo fk E H1).
  - eapply Forall_impl; [| exact H2]. intros iv Hiv. unfold apart. cbn [fst snd].
    destruct Hiv as [Hiv|Hiv]; [right; exact Hiv | left; exact Hiv].
  - unfold img_out. cbn [fst snd]. right. exact H3.
Qed.

Lemma pop_env_instW : forall c fk s m O sp tp lo, genvA (cl_pushA c fk) s m O sp tp lo -> genvA c s m O sp tp lo.
Proof. intros c fk s m O sp tp lo E. exact (gA_push_env_out c s m O sp tp lo fk E). Qed.

Lemma pop_frame_instW : forall c fk s s' m m' sp X, gframeA (cl_pushA c fk) s s' m m' sp X -> gframeA c s s' m m' sp X.
Proof. intros c fk s s' m m' sp X F. exact (gA_push_frame_out c s s' m m' sp X fk F). Qed.

Local Ltac show_rest_w :=
  try first [ exact rta_art_facts | exact gA_nstep_obs | exact (fun _ _ _ _ => eq_refl) | exact (fun _ _ => eq_refl)
            | exact rta_stack_malloc_0 | (eapply gA_law_A_keep; exact rta_art_facts)
            | exact cl_pushA_live | exact cl_pushA_frames | exact push_env_instW | exact pop_env_instW
            | exact pop_frame_instW | exact gA_owned_align | exact gA_owned_align8 | (repeat split; stkfill)
            | exact gA_env_laws | exact gA_wr_frame | exact (gA_zrd_keep gaddr dx ds dw dp dh db dinv) | exact gA_zriL_keep
            | exact (cr_pcr_nonneg FGz_init) | exact (cr_pcr_nonneg FGz_error)
            | exact gA_client_keep | exact gA_cl_errnoW | exact gA_dblocks_len6 | exact gA_iblocks_len6
            (* gzputc's table row: fk_pcr / lv_pd by computation, cr_pcr's sign by cr_pcr_nonneg (cr_pcr no longer
               computes since the harness fixes' mcost rows) *)
            | solve [repeat split; first [ (cbn; lia) | exact (cr_pcr_nonneg _) ]]
            | (eapply gA_strlen_cspecA; [exact rta_art_facts | exact rta_strlen | reflexivity])
            | eassumption | reflexivity | (cbn; lia) | stkfill ];
  match goal with |- ?g => fail 0 "UNFILLED:" g end.

(** gz_write at the instance (GzBW/PGzwriteB.gz_write_okA), from gz_init / gz_zero / gz_comp at the instance and
    memcpy (GzBInst/GzCCalleesB.gA_memcpy_cspecA at cpcA). *)
Hypothesis HINIT : gz_init_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd crphi crPHI0.
Hypothesis HCOMP2 : gz_comp_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Hypothesis HZERO2 : gz_zero_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.

Lemma gA_gz_write_inst : gz_write_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof.
  eapply PGzwriteB.gz_write_okA with (cpc_of := cpcA) (cstack_of := cstack_of) (client := gclientA);
    try (eapply gA_memcpy_cspecA; [exact rta_art_facts | exact rta_asan_memcpy | reflexivity]); show_rest_w.
Qed.

Lemma gA_gzputs_inst : gzputs_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. eapply PGzputsB.gzputs_okA with (cpc_of := cpcA) (cstack_of := cstack_of) (client := gclientA); try exact gA_gz_write_inst; show_rest_w. Qed.

Lemma gA_gzfwrite_inst : gzfwrite_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. eapply PGzfwriteB.gzfwrite_okA with (client := gclientA); try exact gA_gz_write_inst; show_rest_w. Qed.

Lemma gA_gzflush_inst : gzflush_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. eapply PGzflushB.gzflush_okA with (client := gclientA); try exact gA_gz_write_inst; show_rest_w. Qed.

Lemma gA_gzputc_inst : gzputc_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. eapply PGzputcOkB.gzputc_okA with (client := gclientA) (cl_push := cl_pushA); try exact gA_gz_write_inst; show_rest_w. Qed.

End ApiInstWL.
