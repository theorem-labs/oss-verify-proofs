(** * GzR.PAvail — gz_avail's contract on the empty-file paths (step c4)
(* reloc_lits: moved to the unpatched link (             ) *)

    [GzReadContracts.gz_avail_stmt] on gzio's image, from the segments of [GzR.RAvail], the callee
    [GzReadCalls.read_eof_spec] and [GzEnvLaws]' laws.  Beyond [env_laws] it takes, as section
    hypotheses (proposed to pc-deflate for GzEnvLaws / the instance):
    - [law_img]: the free stack lies above the image (0x3f000) and below 2^63;
    - [law_below]: what the gz layer owns lies below the free stack (submission 5's blocks do: [lx_env]);
    - [zrd_keeps] / [zri_keeps]: the stream internals survive a callee that keeps their bytes
      ([zrd_frame] / [zri_frame] for [keeps] instead of [munch]);
    - [gbind_mbind], [gunr_munr] (with [gret_mret]): the instance's monad is [Spec.Monad]'s.
    1.4 (       , 2026-11-07): gz_load clears [again] and errno (the thread's cell at tp - 164) before reading, so two
    more section hypotheses, both from the instance's [genv] (its errno cell; [gstatic] leaves errno out of what a
    caller keeps): [law_errno_cell] (the cell, apart from the stack and from what the gz layer owns) and
    [law_errno] ([law_push] / [law_own_write] with errno's cell in the writes); their statements are GzP/GzErrno14's
    [errno_cell_law] / [errno_write_law], shared by every 1.4 walk that clears errno. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzHead14 GzErrno14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContracts GzReadCalls GzRFrame RAvail.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Lemma pa_gzw_wz : forall v, gzw v = Z_to_bv 64 v.
Proof. intros v. unfold gzw. apply Z_to_bv_mod64. Qed.

Lemma pa_stk_sub : forall segs m lo lo' hi, stk segs m lo hi -> lo <= lo' -> stk segs m lo' hi.
Proof. intros segs m lo lo' hi (H0 & H1 & H) Hl. split; [lia|]. split; [exact H1|]. intros a Ha. apply H. lia. Qed.

(** Cells whose bytes did not change. *)
Lemma pa_rw_cells_eq : forall segs (m m' : mem) A cs, rw_cells segs m A cs ->
  (forall x : word, A <= bv_unsigned x < A + Z.of_nat (cells_size cs) -> m' x = m x) -> rw_cells segs m' A cs.
Proof. intros segs m m' A cs H HE. eapply rw_cells_agree; [exact H| exact HE]. Qed.

(** Cells inside an interval a callee keeps. *)
Lemma pa_keeps_cells : forall segs K (m m' : mem) A cs lo hi, rw_cells segs m A cs -> keeps segs K m m' ->
  In (lo, hi) K -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi -> rw_cells segs m' A cs.
Proof.
  intros segs K m m' A cs lo hi Hc Hk Hin H1 H2. eapply rw_cells_agree; [exact Hc|].
  eapply keeps_agree_iv; [exact Hk| exact Hin| exact H1| exact H2].
Qed.

Lemma pa_nat_cases : forall n : nat, n = O \/ exists k, n = S k.
Proof. intros [|k]; [left| right; exists k]; reflexivity. Qed.

Lemma pa_sp48_mod : forall x, x mod 16 = 0 -> (x - 48) mod 16 = 0.
Proof. intros x H. rewrite <- (Z.mod_add (x - 48) 3 16) by lia. replace (x - 48 + 3 * 16) with x by lia. exact H. Qed.

Section Avail.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variable read_stack : Z.
Hypothesis Hrs : 16 <= read_stack.
Hypothesis Hsa : 48 + read_stack <= stack_of FGz_avail.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x5f000 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.
Hypothesis READ : read_eof_spec psegs gops read_stack addr env frame rd_eof.
(** 1.4: errno's cell (musl: tp - 164), apart from the free stack and from everything the gz layer owns. *)
Hypothesis law_errno_cell : errno_cell_law addr env.
(** 1.4: writes in the free stack, the owned allocations and errno's cell keep [env] (at a pushed stack pointer
    [sp'] too) and frame the client with nothing: [law_push] / [law_own_write] with errno's cell added. *)
Hypothesis law_errno : errno_write_law addr env frame.

Local Notation gzh := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation rres := (rd_res psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

Lemma pa_implM_gbind : forall {A B} (x : @M St A) (f : A -> @M St B) s Q1 Q ms,
  implM psegs x s Q1 ms -> (forall a s' ms', Q1 a s' ms' -> implM psegs (f a) s' Q ms') ->
  implM psegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q1 Q ms H K. rewrite gbind_mbind. eapply implM_bind; eauto. Qed.

Lemma pa_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs x s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. eapply pa_implM_gbind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pa_implM_gret : forall {A} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

(* ------------------------------------------------------------------------- *)
(* The model on the three paths                                              *)
(* ------------------------------------------------------------------------- *)

(** The handle after a read at end of file: eof set, next_in = in, avail_in = 0; 1.4: [again] cleared first. *)
Definition pa_after (g : G) : G := set_src (SrcIn 0) (set_ain 0 (set_eof 1 (set_again 0 g))).

Lemma pa_after_eq : forall g : G,
  set_src (SrcIn 0) (set_ain (0 + zlen (@nil Z))
    (set_inb (lput (b_data (g_in (set_eof 1 (set_again 0 g)))) 0 []) (set_eof 1 (set_again 0 g))))
  = pa_after g.
Proof.
  intros g. destruct g as [self x mode fd path size want [bp bd] out direct junk how again start eof past level strategy
                           reset skip seek err msg strm].
  reflexivity.
Qed.

(** [avail_keepP] on the three exits: the handle as it was (-1, or 0 at eof), or [pa_after g]. *)
Lemma pa_keep_refl : forall (g : G) (rc : Z), (rc = 0 -> g_eof g = 1) -> avail_keepP g (g, rc).
Proof.
  intros g rc H. unfold avail_keepP. cbn [fst snd].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| exact H].
Qed.

Lemma pa_after_keep : forall g : G, avail_keepP g (pa_after g, 0).
Proof.
  intros g. destruct g as [self x mode fd path size want [bp bd] out direct junk how again start eof past level strategy
                           reset skip seek err msg strm].
  unfold avail_keepP. cbn [fst snd].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| intros _; reflexivity].
Qed.

(** The z_stream head's next_out / avail_out words (PAvailG's [pa_zs_out] / [pa_bytes_unique] / [pa_cells_eq], here
    for the plain [gz_avail_stmtD]). *)
Lemma pa_zs_outP : forall (m : mem) Sa ni ai ti no ao to (q1 q2 : list byte),
  rw_cells psegs m Sa (zs_head ni ai ti no ao to q1 q2) -> rw_cells psegs m (Sa + 24) [C8 (wz no); C4 (wz ao)].
Proof.
  intros m Sa ni ai ti no ao to q1 q2 [[Hwf Hb] Hw].
  change (zs_head ni ai ti no ao to q1 q2)
    with ([C8 (wz ni); C4 (wz ai); CB 4 q1; C8 (wz ti)] ++ [C8 (wz no); C4 (wz ao)] ++ [CB 4 q2; C8 (wz to)])
    in Hwf, Hb, Hw.
  assert (E48 : Z.of_nat (cells_size ([C8 (wz ni); C4 (wz ai); CB 4 q1; C8 (wz ti)] ++ [C8 (wz no); C4 (wz ao)]
                                       ++ [CB 4 q2; C8 (wz to)])) = 48) by reflexivity.
  rewrite E48 in Hw.
  apply cells_wf_app in Hwf. destruct Hwf as [Hw1 Hwf]. apply cells_wf_app in Hwf. destruct Hwf as [Hw2 _].
  rewrite !cells_bytes_app in Hb. apply bytes_at_app in Hb. destruct Hb as [_ Hb]. apply bytes_at_app in Hb.
  destruct Hb as [Hb _]. rewrite cells_bytes_length in Hb by exact Hw1.
  change (Z.of_nat (cells_size [C8 (wz ni); C4 (wz ai); CB 4 q1; C8 (wz ti)])) with 24 in Hb.
  split; [split; [exact Hw2| exact Hb]|].
  destruct Hw as (Ha & Hl & Hw3). change (Z.of_nat (cells_size [C8 (wz no); C4 (wz ao)])) with 12.
  split; [lia|]. split; [lia|]. intros i Hi.
  replace (Sa + 24 + i) with (Sa + (24 + i)) by lia. apply Hw3. lia.
Qed.

Lemma pa_bytes_uniqueP : forall (m : mem) a bs bs',
  bytes_at psegs m a bs -> bytes_at psegs m a bs' -> length bs = length bs' -> bs = bs'.
Proof.
  intros m a bs bs' (_ & _ & H) (_ & _ & H') E. apply List.nth_error_ext. intros i.
  destruct (Nat.lt_ge_cases i (length bs)) as [Hi|Hi].
  - rewrite <- (H i Hi), <- (H' i ltac:(lia)). reflexivity.
  - rewrite (proj2 (nth_error_None bs i) Hi), (proj2 (nth_error_None bs' i) ltac:(lia)). reflexivity.
Qed.

(** The two words survive a write confined to gz_avail's frame. *)
Lemma pa_cells_stack : forall (m m' : mem) A lo (sp : word) no ao,
  rw_cells psegs m (A + GZ_OFF_STRM + 24) [C8 (wz no); C4 (wz ao)] -> A + GZ_STATE_SIZE <= lo ->
  lo <= bv_unsigned sp - 48 -> munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m' ->
  rw_cells psegs m' (A + GZ_OFF_STRM + 24) [C8 (wz no); C4 (wz ao)].
Proof.
  intros m m' A lo sp no ao H HA Hl MU. eapply (GzCall.rw_cells_agree psegs m m' _ _ H). intros x Hx. apply MU.
  cbn [outside]. split; [|exact I]. change (Z.of_nat (cells_size [C8 (wz no); C4 (wz ao)])) with 12 in Hx.
  unfold GZ_OFF_STRM, GZ_STATE_SIZE in *. lia.
Qed.

Lemma pa_cells_eqP : forall (m : mem) a cs cs',
  rw_cells psegs m a cs -> cells_wf cs' -> cells_bytes cs = cells_bytes cs' -> cells_size cs = cells_size cs' ->
  rw_cells psegs m a cs'.
Proof.
  intros m a cs cs' [[_ Hb] Hw] Hwf' Eb Es. split; [split; [exact Hwf'| rewrite <- Eb; exact Hb]|].
  rewrite <- Es. exact Hw.
Qed.

Lemma pa_model_fatal : forall (g : G) s Q ms,
  g_err g <> Z_OK -> g_err g <> Z_BUF_ERROR -> evt psegs (Q (g, -1) s) ms ->
  implM psegs (gz_avail gops gfuel g) s Q ms.
Proof.
  intros g s Q ms H1 H2 H. unfold gz_avail.
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:E1.
  - apply pa_implM_gret. exact H.
  - exfalso. apply negb_false_iff in E1. apply orb_true_iff in E1.
    destruct E1 as [E|E]; apply Z.eqb_eq in E; contradiction.
Qed.

Lemma pa_model_eof : forall (g : G) s Q ms,
  (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> g_eof g <> 0 -> evt psegs (Q (g, 0) s) ms ->
  implM psegs (gz_avail gops gfuel g) s Q ms.
Proof.
  intros g s Q ms He H0 H. unfold gz_avail.
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:E1.
  { exfalso. destruct He as [He|He]; rewrite He in E1; cbv in E1; discriminate E1. }
  destruct (negb (g_eof g =? 0)) eqn:E2.
  - apply pa_implM_gret. exact H.
  - exfalso. apply negb_false_iff in E2. apply Z.eqb_eq in E2. contradiction.
Qed.

Lemma pa_model_unr : forall (g : G) s Q ms,
  gfuel = O -> (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> g_eof g = 0 ->
  implM psegs (gz_avail gops gfuel g) s Q ms.
Proof.
  intros g s Q ms Ef He Eeof. unfold gz_avail.
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:E1.
  { exfalso. destruct He as [He|He]; rewrite He in E1; cbv in E1; discriminate E1. }
  destruct (negb (g_eof g =? 0)) eqn:E2.
  { exfalso. rewrite Eeof in E2. cbv in E2. discriminate E2. }
  cbv zeta. unfold gz_load. rewrite Ef. cbn [gz_load_loop].
  apply pa_implM_gbind'. rewrite gunr_munr. apply implM_unr.
Qed.

(** gz_load's handle: [again] cleared, the rest [g]'s. *)
Lemma pa_ag_fd : forall g : G, g_fd (set_again 0 g) = g_fd g.
Proof. reflexivity. Qed.

(** The read path: read(fd, in, size) returns 0; the handle is [pa_after g], the result 0. *)
Lemma pa_model_read : forall (g : G) n s (Q : G * Z -> St -> machine_state -> Prop) ms,
  gfuel = S n -> (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> g_eof g = 0 -> s_ain (g_strm g) = 0 ->
  0 < g_size g < 2 ^ 30 ->
  implM psegs (gsys_read gops (g_fd g) (g_size g)) s
    (fun a s' ms' => a = (0, []) /\ evt psegs (Q (pa_after g, 0) s') ms') ms ->
  implM psegs (gz_avail gops gfuel g) s Q ms.
Proof.
  intros g n s Q ms Ef He Eeof Eain Hsz H. unfold gz_avail.
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:E1.
  { exfalso. destruct He as [He|He]; rewrite He in E1; cbv in E1; discriminate E1. }
  destruct (negb (g_eof g =? 0)) eqn:E2.
  { exfalso. rewrite Eeof in E2. cbv in E2. discriminate E2. }
  cbv zeta. rewrite Eain. replace (negb (0 =? 0)) with false by reflexivity. cbv beta iota.
  unfold gz_load. rewrite Ef. cbn [gz_load_loop].
  match goal with |- context [Z.min ?a ?b] =>
    replace (Z.min a b) with (g_size g) by (unfold GZ_MAXPUT, zlen; cbn [length Z.of_nat]; lia) end.
  unfold c_read.
  apply pa_implM_gbind'. apply pa_implM_gbind'. apply pa_implM_gbind'.
  eapply implM_mono; [exact H|]. intros a s' ms' [-> Hev].
  cbv beta iota. replace (sys_failed 0) with false by reflexivity. cbv beta iota.
  apply pa_implM_gret. apply evt_done. cbv beta iota.
  apply pa_implM_gret. apply evt_done. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv beta iota.
  apply pa_implM_gret. eapply evt_mono; [exact Hev|]. intros ms2 HQ. rewrite <- pa_after_eq in HQ. exact HQ.
Qed.

(* ------------------------------------------------------------------------- *)
(* The handle after the read                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma pa_er_after : forall g : G, gz_er (Some g) -> g_mode g = GZ_READ -> gz_er (Some (pa_after g)).
Proof.
  intros g H Hm g0 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16).
  (* er-15 (TL 06:15Z s2; laid r49): slot 15, a Z_BUF_ERROR is at eof in a gzip member; the read sets eof 1;
     (R) slot 16: gz_load clears again, so the read's handle has again 0 *)
  exact (conj H1 (conj H2 (conj eq_refl (conj (or_intror eq_refl) (conj H5 (conj H6 (conj H7 (conj H8
           (conj H9 (conj H10 (conj H11 (conj H12 (conj H13 (conj H14
           (conj (fun E => conj eq_refl (proj2 (H15 E))) eq_refl))))))))))))))).
Qed.

Lemma pa_ok_after : forall g : G, gz_ok g -> gz_ok (pa_after g).
Proof.
  (* (GzContracts r-next: the tail after the 24th conjunct, with or without [in_int (g_again g)], by lia) *)
  intros g (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 &
            H20 & H21 & H22 & H23 & H24 & Htl).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj _
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj _ (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 _)))))))))))))))))))))))); cbn; try unfold in_int in *; lia.
Qed.

Lemma pa_fields_after : forall (g : G) inp outp nxt start skip ni ni' no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (pa_after g) inp outp nxt start skip ni' no how 1 past rst ao.
Proof.
  intros g inp outp nxt start skip ni ni' no how eof past rst ao (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9) Hm.
  refine (conj H1 (conj H2 (conj H3 (conj _ (conj H5 (conj H6 (conj _ (conj H8 _)))))))).
  - intros _. destruct (H4 Hm) as (E1 & E2 & _ & E4). exact (conj E1 (conj E2 (conj eq_refl E4))).
  - intros Hc. exfalso. apply Hc. reflexivity.
  - (* P1 (gzrel-nx-cand1): a read handle's next_in is not pinned *)
    intros Hw. exfalso. change (g_mode g = GZ_WRITE) in Hw. rewrite Hm in Hw. unfold GZ_WRITE, GZ_READ in Hw.
    discriminate.
Qed.

(** The in buffer's address. *)
Lemma pa_inp : forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_size g <> 0 ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) -> 0 <= inp < 2 ^ 63.
Proof.
  intros g inp outp nxt start skip ni no how eof past rst ao Hf Hs Hr. destruct Hf as (Hfi & _).
  destruct (Hfi Hs) as (p & Ep & ->). rewrite Forall_forall in Hr.
  pose proof (Hr _ (in_gzfp_owned addr dblocks iblocks g _ (in_fp addr _ _ (in_owned_in dblocks iblocks g p Hs Ep))))
    as H.
  cbn [fst snd] in H. unfold zlen in H. lia.
Qed.

(** The handle survives writes that miss what it owns (the stack, here). *)
Lemma pa_gzf_away : forall (s : St) (m m' : mem) file (g : G) W,
  gzh s m file (Some g) ->
  s_ain (g_strm g) = 0 -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (gz_fp addr dblocks iblocks g) ->
  gzh s m' file (Some g).
Proof.
  intros s m m' file g W [[Hfile Hrel] Hok] Ha Hmu Hwm HW. split; [split; [exact Hfile|]| exact Hok].
  eapply (gz_rel_away psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame);
    [exact Hrel| exact Hfile| exact Ha| exact Hmu| exact Hwm| exact HW].
Qed.

(** A return after writes in gz_avail's own frame only: [env], the client framed, the handle the same. *)
Lemma pa_ret_local : forall c s m m' (g : G) file sp tp lo r,
  env c s m (own (Some g)) sp tp lo -> gzh s m file (Some g) -> s_ain (g_strm g) = 0 ->
  gz_er (Some g) -> rd_ok rd_eof (Some g) s -> g_mode g = GZ_READ -> (r = 0 \/ r = -1) ->
  munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  lo <= bv_unsigned sp - 48 ->
  env c s m' (own (Some g)) sp tp lo /\ frame c s s m m' sp [] /\ rres file (g, r) s m' (wz r).
Proof.
  intros c s m m' g file sp tp lo r Henv Hf Ha Her Hrok Hmode Hr MU WM MI Hlo.
  pose proof LAWS as L.
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L.
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [lia| exact I]. }
  destruct (Lown c s m m' _ sp tp lo Henv MU' WM MI) as [Henv' Hfr].
  split; [exact Henv'|]. split; [exact Hfr|].
  unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|].
  split; [exact Hr|]. split; [exact Hmode|].
  split; [|split; assumption].
  eapply pa_gzf_away; [exact Hf| exact Ha| exact MU| exact WM|].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hb.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hb.
  eapply Forall_impl; [|exact Hb]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
  split; [lia| exact I].
Qed.

(** 1.4: [GzRFrame.gzm_away] / [gzz_away] for writes that may touch the state block's head (gz_load's [again]
    store): only what the handle owns past its state block, and the stream's private bytes, must be missed. *)
Lemma pa_gzm_o : forall m m' (g : G) inp outp nxt start skip ni no how eof past rst ao W,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem psegs addr dblocks iblocks m g inp outp ni -> s_ain (g_strm g) = 0 ->
  munch W m m' -> wmono psegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (gz_owned dblocks iblocks g)) ->
  gz_mem psegs addr dblocks iblocks m' g inp outp ni.
Proof.
  intros m m' g inp outp nxt start skip ni no how eof past rst ao W Hf Hmem Ea Hmu Hwm HW.
  rewrite Forall_forall in HW.
  assert (Hown : forall p n bs, In (addr p, addr p + n) (fp_of addr (gz_owned dblocks iblocks g)) ->
            n = Z.of_nat (length bs) ->
            u8arr psegs m (addr p) (gz_bytes bs) -> u8arr psegs m' (addr p) (gz_bytes bs)).
  { intros p n bs Hin En [Hb Hw]. pose proof (HW _ Hin) as D. cbn [fst snd] in D. split.
    - eapply bytes_at_transport; [exact Hb| exact Hmu|]. unfold gz_bytes. rewrite length_map.
      replace (Z.of_nat (length bs)) with (addr p + n - addr p) by lia. exact D.
    - eapply wr_at_transport; [exact Hw| exact Hwm]. }
  destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
  split; [|split; [|split; [|split]]].
  - intros Hs. destruct (Hfi Hs) as (p & Ep & ->).
    apply (Hown p (zlen (b_data (g_in g)))); [| unfold zlen; reflexivity| apply Hin; exact Hs].
    apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_in g)))). apply in_owned_in; [exact Hs| exact Ep].
  - intros Hol. destruct (Hfo Hol) as (p & Ep & ->).
    apply (Hown p (zlen (b_data (g_out g)))); [| unfold zlen; reflexivity| apply Hout; exact Hol].
    apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_out g)))).
    apply in_owned_out; [exact (proj1 Hol)| exact Ep].
  - rewrite Ea. intros Hc. exfalso. apply Hc. reflexivity.
  - apply (Hown (fst (g_path g)) (zlen (snd (g_path g)) + 1)); [| rewrite <- zlen_app1; reflexivity| exact Hpath].
    apply (in_fp addr (gz_owned dblocks iblocks g) (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
  - intros p bs Em. apply (Hown p (zlen bs + 1)); [| rewrite <- zlen_app1; reflexivity| apply (Hmsg p bs Em)].
    apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs Em).
Qed.

Lemma pa_gzz_o : forall m m' (g : G) ti to W,
  gz_zstate psegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  munch W m m' -> wmono psegs m m' ->
  disjoint_from W (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (gz_owned dblocks iblocks g)) ->
  gz_zstate psegs zrd zri d_tin d_tout i_tin i_tout m' (addr (g_self g) + GZ_OFF_STRM) g ti to.
Proof.
  intros m m' g ti to W Hz Hmu Hwm Hpriv HW. rewrite Forall_forall in HW.
  unfold gz_zstate in Hz |- *.
  assert (Hz_sep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
            Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr l)).
  { intros l Hl. apply Forall_forall. intros iv Hiv. apply HW.
    unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
    apply in_fp. apply in_owned_z. apply Hl. exact Hpn. }
  destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
  - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
    cbn [cells_size csize]. unfold ZSTREAM_SIZE, ZSTREAM_PUB in Hpriv. exact Hpriv.
  - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
    eapply zrd_frame; [exact Hd| exact Hmu| exact Hwm| exact Hpriv|].
    apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
  - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
    eapply zri_frame; [exact Hi| exact Hmu| exact Hwm| exact Hpriv|].
    apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_avail                                                                  *)
(* ------------------------------------------------------------------------- *)

(** The d-form (        2026-11-07): next_out / avail_out kept, and [avail_keepP]. *)
Theorem gz_avail_okD :
  gz_avail_stmtD psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Proof.
  unfold gz_avail_stmtD, gz_contract, call_contract. intros g file no0 ao0 Hsz.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (([Hf Ha0] & Hmode & Her & Hrok) & Hcells0).
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  destruct (Her g eq_refl Hmode) as (Ehow & Edir & Eain & Heof & Hhave & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  pose proof LAWS as L.
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L.
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  pose proof Hgok as Hgok0.
  destruct Hgok as (_ & _ & _ & _ & Hfdr & Hszr & Hwr & _ & _ & _ & Heofr & _ & _ & _ & _ & _ & _ & Herrr & _).
  unfold in_int in *.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as Hfields0.
  destruct Hfields as (Hfin & Hfout & Hfnxt & Hfrd & Hfrst & Hfskip & Hfni & Hfcomp).
  destruct (Hfrd Hmode) as (Est & Ehw & Eef & Eps).
  rewrite Eain in Hzs.
  pose proof (pa_inp _ _ _ _ _ _ _ _ _ _ _ _ _ Hfields0 Hsz Hrng) as Hinp.
  assert (Hsp64 : lo <= bv_unsigned sp - 64) by lia.
  change (wz (gzio_pc FGz_avail)) with (wz GZ_AVAIL).
  unfold Z_OK, Z_BUF_ERROR, Z_MEM_ERROR, Z_DATA_ERROR in Herr.
  assert (Hcase : (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) \/ (g_err g <> Z_OK /\ g_err g <> Z_BUF_ERROR))
    by (unfold Z_OK, Z_BUF_ERROR; lia).
  destruct Hcase as [Eob | [N1 N2]].
  2: {
    (* a fatal error: -1 *)
    apply pa_model_fatal; [exact N1| exact N2|]. unfold Z_OK, Z_BUF_ERROR in N1, N2.
    eapply evt_mono.
    { eapply gav_fatal with (A := addr (g_self g)) (lo := lo) (eof := eof) (err := g_err g)
        (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
        (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
        (direct := g_direct g) (how := how) (start := start) (past := past) (level := g_level g)
        (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g) (msg := msg_addr addr g)
        (pad0 := pad0_14 g pad0) (pad1 := pad1);
        first [exact Hhead | exact STK | exact MI | (try unfold Z_OK); (try unfold Z_BUF_ERROR); lia]. }
    intros ms' Hret. unfold gav_ret in Hret.
    destruct Hret as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' &
                      -> & MU & WM & MI' & STK' & GH').
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    destruct (pa_ret_local c s m m' g (addr (g_self g)) sp tp lo (-1) Henv Hf0 Eain Her Hrok Hmode (or_intror eq_refl)
                MU WM MI' ltac:(lia))
      as (He' & Hfr' & Hres').
    split; [exact He'|]. split; [exact Hfr'|]. split; [apply keeps_nil|].
    split; [|split; [apply pa_keep_refl; intros E; discriminate E|]].
    2: { exact (pa_cells_stack m m' (addr (g_self g)) lo sp no0 ao0 Hcells0 HAlo ltac:(lia) MU). }
    unfold rd_pos. split; [exact Hres'|]. split; [exact (same_pos_refl g)|].
    unfold look_res. cbn [fst snd]. split; [intros E; discriminate E| intros _; unfold Z_OK, Z_BUF_ERROR; lia]. }
  destruct Heof as [E0|E1].
  2: {
    (* at end of file already: 0 *)
    apply pa_model_eof; [exact Eob| lia|].
    eapply evt_mono.
    { eapply gav_eof with (A := addr (g_self g)) (lo := lo) (eof := eof) (err := g_err g)
        (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
        (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
        (direct := g_direct g) (how := how) (start := start) (past := past) (level := g_level g)
        (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g) (msg := msg_addr addr g)
        (pad0 := pad0_14 g pad0) (pad1 := pad1);
        first [exact Hhead | exact STK | exact MI | exact Eob | lia]. }
    intros ms' Hret. unfold gav_ret in Hret.
    destruct Hret as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' &
                      -> & MU & WM & MI' & STK' & GH').
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    destruct (pa_ret_local c s m m' g (addr (g_self g)) sp tp lo 0 Henv Hf0 Eain Her Hrok Hmode (or_introl eq_refl)
                MU WM MI' ltac:(lia))
      as (He' & Hfr' & Hres').
    split; [exact He'|]. split; [exact Hfr'|]. split; [apply keeps_nil|].
    split; [|split; [apply pa_keep_refl; intros _; exact E1|]].
    2: { exact (pa_cells_stack m m' (addr (g_self g)) lo sp no0 ao0 Hcells0 HAlo ltac:(lia) MU). }
    unfold rd_pos. split; [exact Hres'|]. split; [exact (same_pos_refl g)|].
    unfold look_res. cbn [fst snd]. split; [intros _; exact Hsz| intros E; discriminate E]. }
  (* the read: read(fd, in, size) returns 0 *)
  assert (Eeof0 : eof = 0) by lia. clear Eef. subst eof.
  destruct (pa_nat_cases gfuel) as [Egf | [n Egf]].
  { apply pa_model_unr; [exact Egf| exact Eob| exact E0]. }
  apply (pa_model_read g n); [exact Egf| exact Eob| exact E0| exact Eain| lia|].
  (* 1.4: errno's cell, apart from the stack and the state block *)
  destruct (law_errno_cell _ _ _ _ _ _ _ Henv) as ([ev ER] & TP1 & TP2 & TPO).
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in TPO.
  pose proof (proj1 (Forall_forall _ _) TPO _ (in_gzfp_self addr dblocks iblocks g)) as TP3. cbn [fst snd] in TP3.
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  eapply implM_evt.
  { eapply gav_to_read with (A := addr (g_self g)) (lo := lo) (err := g_err g) (ev := ev)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
      (direct := g_direct g) (how := how) (start := start) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g) (msg := msg_addr addr g)
      (pad0 := pad0_14 g pad0) (pad1 := pad1) (ni := ni) (ti := ti) (no := no) (ao := ao) (to := to) (zp1 := p1) (zp2 := p2);
      first [exact Hhead | exact Hzs | exact STK | exact MI | exact ER | exact Eob | lia]. }
  intros ms1 Hat. unfold gav_at_read in Hat.
  destruct Hat as (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & FR & STK1 & GH1 & ZP1 & ER1 & MU1 & WM1 & MI1).
  assert (Hsp' : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp - 48) by (rewrite unsigned_lit by lia; lia).
  (* the walk's writes: its frame, the head's [again] cell, errno; none in what the handle owns past its head *)
  assert (HWo : Forall (fun iv => disjoint_from [(bv_unsigned sp - 48, bv_unsigned sp); (addr (g_self g), addr (g_self g) + 136);
                                                (bv_unsigned tp + -164, bv_unsigned tp + -160)] (fst iv) (snd iv - fst iv))
                       (fp_of addr (gz_owned dblocks iblocks g))).
  { apply Forall_forall. intros iv Hiv.
    pose proof (in_gzfp_owned addr dblocks iblocks g _ Hiv) as Hiv'.
    pose proof (proj1 (Forall_forall _ _) Hbelow _ Hiv') as B1.
    pose proof (proj1 (Forall_forall _ _) TPO _ Hiv') as B2.
    cbv beta in B1, B2.
    pose proof (owned_sep_hz addr dblocks iblocks g iv Hdisj Hiv) as B3. unfold hz_iv in B3.
    cbn [disjoint_from] in B3 |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in B3. destruct B3 as [B3 _].
    split; [lia| split; [lia| split; [lia| exact I]]]. }
  destruct (law_errno c s m m1 (own (Some g)) sp (wz (bv_unsigned sp + -48)) tp lo Henv
              ltac:(rewrite Hsp'; lia)) as [Henv1 Fr1].
  { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *.
    destruct Hx as (Hx1 & Hx2 & Hx3).
    change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hx3.
    pose proof (outside_in _ _ _ _ Hx3 (in_gzfp_self addr dblocks iblocks g)) as Hn. unfold GZ_STATE_SIZE in Hn.
    split; [lia| split; [lia| split; [lia| exact I]]]. }
  { exact WM1. }
  { exact MI1. }
  { exists (wz 0). exact ER1. }
  assert (Hmem1 : gz_mem psegs addr dblocks iblocks m1 g inp outp ni).
  { eapply pa_gzm_o; [exact Hfields0| exact Hmem| exact Eain| exact MU1| exact WM1| exact HWo]. }
  assert (Hz1' : gz_zstate psegs zrd zri d_tin d_tout i_tin i_tout m1 (addr (g_self g) + GZ_OFF_STRM) g ti to).
  { eapply pa_gzz_o; [exact Hz| exact MU1| exact WM1| | exact HWo].
    unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. unfold GZ_STATE_SIZE in TP3, HAlo. cbn [disjoint_from].
    split; [lia| split; [lia| split; [lia| exact I]]]. }
  (* the read's buffer, in: writable, size bytes (gz_ok's in length in read mode) *)
  assert (HWin : wr_at psegs m1 inp (g_size g)).
  { destruct Hmem1 as (Hin1 & _). destruct (Hin1 Hsz) as [_ Hw].
    pose proof Hgok0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinlen & _).
    specialize (Hinlen Hsz). rewrite Hmode, Z.eqb_refl in Hinlen.
    unfold gz_bytes in Hw. rewrite length_map in Hw. unfold zlen in Hinlen. rewrite Hinlen in Hw.
    replace (1 * g_size g) with (g_size g) in Hw by lia. exact Hw. }
  pose proof (READ (own (Some g)) (g_fd g) inp (g_size g) ltac:(lia) ltac:(lia)) as RD.
  unfold call_contract in RD.
  eapply implM_mono.
  { change (wz GI_READ) with (wz GZC_READ).
    eapply RD; [exact Henv1| | rewrite Hsp'; lia| rewrite Hsp'; apply pa_sp48_mod; exact Hsp| exact Hfc].
    cbv beta. split; [exact (Hrok g eq_refl Hmode)| split; [exact HWin| split; [reflexivity| split; reflexivity]]]. }
  intros r s' ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Er & Ec0 & Hrd2).
  subst r c0. split; [reflexivity|].
  rewrite ret_pc_even by (unfold PC_GAV_READ_RET; lia).
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hk2.
  (* what the read kept *)
  pose proof (pa_keeps_cells _ _ _ _ _ _ _ _ GH1 Hk2 (in_gzfp_self addr dblocks iblocks g)) as GH2.
  rewrite gz_head_size in GH2. unfold GZ_STATE_SIZE in GH2. specialize (GH2 ltac:(lia) ltac:(lia)).
  pose proof (pa_keeps_cells _ _ _ _ _ _ _ _ ZP1 Hk2 (in_gzfp_self addr dblocks iblocks g)) as ZP2.
  rewrite zs_head_size in ZP2. unfold GZ_STATE_SIZE, ZSTREAM_PUB in ZP2. specialize (ZP2 ltac:(lia) ltac:(lia)).
  assert (FRE : forall x : word, bv_unsigned sp + -48 <= bv_unsigned x <
                  bv_unsigned sp + -48 + Z.of_nat (cells_size [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) ->
                  m2 x = m1 x).
  { intros x Hx. eapply Labove; [exact Hfr2| rewrite Hsp'; lia| exact I]. }
  pose proof (pa_rw_cells_eq psegs m1 m2 _ _ FR FRE) as FR2.
  pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite Hsp' in STK2.
  replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) in STK2 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  assert (Hmem2 : gz_mem psegs addr dblocks iblocks m2 g inp outp ni).
  { eapply gzm_keeps; [exact Hfields0| exact Hmem1| exact Eain| exact Hk2]. }
  assert (Hz2 : gz_zstate psegs zrd zri d_tin d_tout i_tin i_tout m2 (addr (g_self g) + GZ_OFF_STRM) g ti to).
  { eapply gzz_keeps; [exact zrd_keeps| exact zri_keeps| exact Hz1'| exact Hk2]. }
  (* gz_avail after read: eof = 1, next_in = in *)
  eapply evt_mono.
  { eapply gav_after_read0 with (A := addr (g_self g)) (lo := lo) (err := g_err g)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
      (direct := g_direct g) (how := how) (start := start) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g) (msg := msg_addr addr g)
      (pad0 := pad0_14 g pad0) (pad1 := pad1) (ni := ni) (ti := ti) (no := no) (ao := ao) (to := to) (zp1 := p1) (zp2 := p2);
      first [exact FR2 | exact STK2 | exact GH2 | exact ZP2 | exact MI2 | lia]. }
  intros ms3 H3.
  destruct H3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                  -> & MU3 & WM3 & MI3 & STK3 & GH3 & ZP3).
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
  (* env: the head writes are the handle's own, then the frame pops *)
  assert (MU3' : munch ((lo, bv_unsigned (wz (bv_unsigned sp + -48))) :: fp_of addr (own (Some g))) m2 m3).
  { eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    split; [|exact I]. change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g)) as Hn. unfold GZ_STATE_SIZE in Hn. lia. }
  destruct (Lown c s' m2 m3 _ _ tp lo Henv2 MU3' WM3 MI3) as [Henv3 Hfr3].
  assert (STKt : stk psegs m3 (bv_unsigned (wz (bv_unsigned sp + -48))) (bv_unsigned sp)).
  { rewrite Hsp'. eapply pa_stk_sub; [exact STK3| lia]. }
  pose proof (Lpop c s' m3 _ sp (wz (bv_unsigned sp + -48)) tp lo s m _ Henv3 Henv ltac:(rewrite Hsp'; lia) STKt)
    as Henv4.
  split; [exact Henv4|].
  (* frame: the push with [again] and errno (law_errno), the read (below gz_avail's sp but for its frame), the head
     writes *)
  pose proof (Lmono c s s' m1 m2 sp (wz (bv_unsigned sp + -48)) [] [] Hfr2 ltac:(rewrite Hsp'; lia) (fun x H => H))
    as Fr2.
  pose proof (Lmono c s' s' m2 m3 sp (wz (bv_unsigned sp + -48)) [] [] Hfr3 ltac:(rewrite Hsp'; lia) (fun x H => H))
    as Fr3.
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Fr1 Fr2) Fr3)|].
  split; [apply keeps_nil|].
  split; [|split; [exact (pa_after_keep g)|]].
  2: { (* next_out / avail_out: the relation's [no] / [ao] at entry and after, so the pre's two words *)
       pose proof (pa_zs_outP _ _ _ _ _ _ _ _ _ _ ZP3) as Zm'.
       pose proof (pa_zs_outP _ _ _ _ _ _ _ _ _ _ Hzs) as Zm.
       assert (Eb : cells_bytes [C8 (wz no); C4 (wz ao)] = cells_bytes [C8 (wz no0); C4 (wz ao0)]).
       { destruct Zm as [[_ B1] _]. destruct Hcells0 as [[_ B2] _].
         apply (pa_bytes_uniqueP m _ _ _ B1 B2). rewrite !cells_bytes_length by (cbn; repeat split). reflexivity. }
       exact (pa_cells_eqP m3 _ _ [C8 (wz no0); C4 (wz ao0)] Zm' ltac:(cbn; repeat split) Eb eq_refl). }
  (* the result: 0, the handle [pa_after g] *)
  unfold rd_pos. split; [|split; [exact (same_pos_refl g)|]].
  2: { unfold look_res. cbn [fst snd]. split; [intros _; exact Hsz| intros E; discriminate E]. }
  unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|].
  split; [left; reflexivity|]. split; [exact Hmode|].
  split; [|split; [exact (pa_er_after g Her Hmode)| intros g0 E _; injection E as <-; exact Hrd2]].
  split; [split; [reflexivity|]|].
  - (* 1.4: the head's pad0 after gz_load's [again = 0] is the model's for [pa_after g] *)
    rewrite (pad0_ag_14 g pad0 0 L16) in GH3.
    refine (gz_rel_hz psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
              m2 m3 g (pa_after g) nxt inp outp start skip ni inp no ti to how 1 past rst ao pad0 pad1 p1 p2
              nxt start skip no how 0 past rst ao Hfields0 Hmem2 Hz2 Hdisj Hrng _ WM3 GH3 ZP3
              (pa_fields_after g inp outp nxt start skip ni inp no how 0 past rst ao Hfields0 Hmode)
              eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    eapply munch_weaken; [|exact MU3]. intros x Hx. unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB in Hx.
    cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia| exact I].
  - intros g0 E. injection E as <-. split; [exact (pa_ok_after g Hgok0)| split; assumption].
Qed.

(** [gz_avail_stmt] from the d-form: the relation's stream head gives the two words. *)
Theorem gz_avail_ok :
  gz_avail_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Proof.
  unfold gz_avail_stmt, gz_contract, call_contract. intros g file Hsz.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  pose proof Hpre as ([[[Hfile Hrel] _] _] & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & _).
  pose proof (pa_zs_outP _ _ _ _ _ _ _ _ _ _ Hzs) as Hc.
  assert (Hc' : rw_cells psegs m (file + GZ_OFF_STRM + 24) [C8 (wz no); C4 (wz ao)]) by exact Hc.
  eapply implM_mono.
  { exact (gz_avail_okD g file no ao Hsz ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6 F fc m c s lo Henv (conj Hpre Hc') Hlo Hsp Hfc). }
  intros r s' ms' Hp. unfold gz_post in Hp |- *.
  destruct Hp as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & q14 & q15 & q16 & q17 &
                  E1 & E2 & E3 & E4 & E5 & R1 & _).
  exists q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17.
  repeat (split; [eassumption|]). exact R1.
Qed.

End Avail.
