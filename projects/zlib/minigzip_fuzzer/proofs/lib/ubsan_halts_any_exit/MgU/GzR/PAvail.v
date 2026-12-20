(** * GzR.PAvail — gz_avail's contract on the empty-file paths (step c4)
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)

    MgU copy at zlib 1.4 (      , 2026-11-12: made from the plain 1.4 GzR/PAvail as         made the 1.3.1 copy,
    H-ubsan U5 (a)): only the helper lemmas are carried to minigzip's UBSan image MU. The plain [gz_avail_okD] /
    [gz_avail_ok] (the empty-file contract, over the plain [GzR.RAvail]'s empty-file segments) are cut: no MU
    consumer uses them, and MgU.GzR.PAvailG's general walk covers the empty file. [pa_cells_stack] and
    [pa_ret_local] take MU's two frames (96 bytes: gz_avail's 32 and gz_load's 64) for the plain 48; the errno
    laws are GzU.UErrno14's ([usegs]).

    [GzReadContracts.gz_avail_stmt] on gzio's image, from the segments of [GzR.RAvail], the callee
    [GzReadCalls.read_eof_spec] and [GzEnvLaws]' laws.  Beyond [env_laws] it takes, as section
    hypotheses (proposed to pc-deflate for GzEnvLaws / the instance):
    - [law_img]: the free stack lies above the image (0x42000) and below 2^63;
    - [law_below]: what the gz layer owns lies below the free stack (submission 5's blocks do: [lx_env]);
    - [zrd_keeps] / [zri_keeps]: the stream internals survive a callee that keeps their bytes
      ([zrd_frame] / [zri_frame] for [keeps] instead of [munch]);
    - [gbind_mbind], [gunr_munr] (with [gret_mret]): the instance's monad is [Spec.Monad]'s.
    1.4 (       , 2026-11-07): gz_load clears [again] and errno (the thread's cell at tp - 164) before reading, so two
    more section hypotheses, both from the instance's [genv] (its errno cell; [gstatic] leaves errno out of what a
    caller keeps): [law_errno_cell] (the cell, apart from the stack and from what the gz layer owns) and
    [law_errno] ([law_push] / [law_own_write] with errno's cell in the writes); their statements are GzP/GzErrno14's
    [errno_cell_law] / [errno_write_law], shared by every 1.4 walk that clears errno. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UErrno14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzRFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RAvail.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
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
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.
Hypothesis READ : read_eof_spec usegs gops read_stack addr env frame rd_eof.
(** 1.4: errno's cell (musl: tp - 164), apart from the free stack and from everything the gz layer owns. *)
Hypothesis law_errno_cell : errno_cell_lawU addr env.
(** 1.4: writes in the free stack, the owned allocations and errno's cell keep [env] (at a pushed stack pointer
    [sp'] too) and frame the client with nothing: [law_push] / [law_own_write] with errno's cell added. *)
Hypothesis law_errno : errno_write_lawU addr env frame.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation rres := (rd_res usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

Lemma pa_implM_gbind : forall {A B} (x : @M St A) (f : A -> @M St B) s Q1 Q ms,
  implM usegs x s Q1 ms -> (forall a s' ms', Q1 a s' ms' -> implM usegs (f a) s' Q ms') ->
  implM usegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q1 Q ms H K. rewrite gbind_mbind. eapply implM_bind; eauto. Qed.

Lemma pa_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. eapply pa_implM_gbind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pa_implM_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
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
  rw_cells usegs m Sa (zs_head ni ai ti no ao to q1 q2) -> rw_cells usegs m (Sa + 24) [C8 (wz no); C4 (wz ao)].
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
  bytes_at usegs m a bs -> bytes_at usegs m a bs' -> length bs = length bs' -> bs = bs'.
Proof.
  intros m a bs bs' (_ & _ & H) (_ & _ & H') E. apply List.nth_error_ext. intros i.
  destruct (Nat.lt_ge_cases i (length bs)) as [Hi|Hi].
  - rewrite <- (H i Hi), <- (H' i ltac:(lia)). reflexivity.
  - rewrite (proj2 (nth_error_None bs i) Hi), (proj2 (nth_error_None bs' i) ltac:(lia)). reflexivity.
Qed.

(** The two words survive a write confined to gz_avail's frame. *)
Lemma pa_cells_stack : forall (m m' : mem) A lo (sp : word) no ao,
  rw_cells usegs m (A + GZ_OFF_STRM + 24) [C8 (wz no); C4 (wz ao)] -> A + GZ_STATE_SIZE <= lo ->
  lo <= bv_unsigned sp - 96 -> munch [(bv_unsigned sp - 96, bv_unsigned sp)] m m' ->
  rw_cells usegs m' (A + GZ_OFF_STRM + 24) [C8 (wz no); C4 (wz ao)].
Proof.
  intros m m' A lo sp no ao H HA Hl MU. eapply (GzCall.rw_cells_agree usegs m m' _ _ H). intros x Hx. apply MU.
  cbn [outside]. split; [|exact I]. change (Z.of_nat (cells_size [C8 (wz no); C4 (wz ao)])) with 12 in Hx.
  unfold GZ_OFF_STRM, GZ_STATE_SIZE in *. lia.
Qed.

Lemma pa_cells_eqP : forall (m : mem) a cs cs',
  rw_cells usegs m a cs -> cells_wf cs' -> cells_bytes cs = cells_bytes cs' -> cells_size cs = cells_size cs' ->
  rw_cells usegs m a cs'.
Proof.
  intros m a cs cs' [[_ Hb] Hw] Hwf' Eb Es. split; [split; [exact Hwf'| rewrite <- Eb; exact Hb]|].
  rewrite <- Es. exact Hw.
Qed.

Lemma pa_model_fatal : forall (g : G) s Q ms,
  g_err g <> Z_OK -> g_err g <> Z_BUF_ERROR -> evt usegs (Q (g, -1) s) ms ->
  implM usegs (gz_avail gops gfuel g) s Q ms.
Proof.
  intros g s Q ms H1 H2 H. unfold gz_avail.
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:E1.
  - apply pa_implM_gret. exact H.
  - exfalso. apply negb_false_iff in E1. apply orb_true_iff in E1.
    destruct E1 as [E|E]; apply Z.eqb_eq in E; contradiction.
Qed.

Lemma pa_model_eof : forall (g : G) s Q ms,
  (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> g_eof g <> 0 -> evt usegs (Q (g, 0) s) ms ->
  implM usegs (gz_avail gops gfuel g) s Q ms.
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
  implM usegs (gz_avail gops gfuel g) s Q ms.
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
  implM usegs (gsys_read gops (g_fd g) (g_size g)) s
    (fun a s' ms' => a = (0, []) /\ evt usegs (Q (pa_after g, 0) s') ms') ms ->
  implM usegs (gz_avail gops gfuel g) s Q ms.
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
  s_ain (g_strm g) = 0 -> munch W m m' -> wmono usegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (gz_fp addr dblocks iblocks g) ->
  gzh s m' file (Some g).
Proof.
  intros s m m' file g W [[Hfile Hrel] Hok] Ha Hmu Hwm HW. split; [split; [exact Hfile|]| exact Hok].
  eapply (gz_rel_away usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame);
    [exact Hrel| exact Hfile| exact Ha| exact Hmu| exact Hwm| exact HW].
Qed.

(** A return after writes in gz_avail's own frame only: [env], the client framed, the handle the same. *)
Lemma pa_ret_local : forall c s m m' (g : G) file sp tp lo r,
  env c s m (own (Some g)) sp tp lo -> gzh s m file (Some g) -> s_ain (g_strm g) = 0 ->
  gz_er (Some g) -> rd_ok rd_eof (Some g) s -> g_mode g = GZ_READ -> (r = 0 \/ r = -1) ->
  munch [(bv_unsigned sp - 96, bv_unsigned sp)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  lo <= bv_unsigned sp - 96 ->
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
  gz_mem usegs addr dblocks iblocks m g inp outp ni -> s_ain (g_strm g) = 0 ->
  munch W m m' -> wmono usegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (gz_owned dblocks iblocks g)) ->
  gz_mem usegs addr dblocks iblocks m' g inp outp ni.
Proof.
  intros m m' g inp outp nxt start skip ni no how eof past rst ao W Hf Hmem Ea Hmu Hwm HW.
  rewrite Forall_forall in HW.
  assert (Hown : forall p n bs, In (addr p, addr p + n) (fp_of addr (gz_owned dblocks iblocks g)) ->
            n = Z.of_nat (length bs) ->
            u8arr usegs m (addr p) (gz_bytes bs) -> u8arr usegs m' (addr p) (gz_bytes bs)).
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
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  munch W m m' -> wmono usegs m m' ->
  disjoint_from W (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (gz_owned dblocks iblocks g)) ->
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m' (addr (g_self g) + GZ_OFF_STRM) g ti to.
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

End Avail.
