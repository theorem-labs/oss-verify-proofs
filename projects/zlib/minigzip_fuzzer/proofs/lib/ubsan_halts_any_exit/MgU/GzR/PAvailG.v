(** * GzR.PAvailG — gz_avail's contract on a GZP of any content, plain image (HNE-3 R1;               ,
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
    2026-11-02; gzio row 1 at alloc_forced_cfg; WIP)

    [MgU.GzR.GzReadContractsG.gz_avail_stmtG] on minigzip's UBSan image MU, from [MgU.GzR.RAvail]'s fatal / eof
    segments, [MgU.GzR.RAvailG]'s walk and [MgU.GzR.RLoad]'s error arm, the callee [MgU.GzR.GzReadCallsG.read_spec]
    and [GzEnvLaws]' laws, with [MgU.GzR.PAvail]'s section hypotheses. Every path is proved, read's error arm
    included ([pag_err_arm]: strerror and gz_error by [GzReadCallsG.strerror_spec] and
    [GzContracts.gz_error_stmt]; the handle after by [gerr_rel]).

    MgU copy at zlib 1.4 (      , 2026-11-12): a three-way merge of the plain 1.4 GzR/PAvailG (       , 2026-11-07)
    with what        's 1.3.1 MgU copy changed (H-ubsan U5 (a), 2026-11-04), then re-fitted to MU's 1.4 code.
    gz_load is out of line under UBSan ([MgU.GzR.RLoad]), so the read loop runs 96 bytes below gz_avail's sp, under
    two frames (gz_load's 64 at [sp - 96], gz_avail's 32 at [sp - 32] with [got] in it); the changes from the plain
    1.4 proof:
    - the stack hypotheses are [96 + _] for [48 + _]; [LALIGN] ([GzEnvLaws.law_owned_align]) gives the state's
      8-alignment; the errno laws are GzU.UErrno14's, with [errno_ptr_lawU] (UBSan checks __errno_location's
      result: nonnull, 4-aligned);
    - 1.4's gz_load calls __errno_location at its entry: three instructions, stepped by [RLoad.gzl_errno_loc] (no
      contract, no stack), then errno := 0 and got := 0 ([RAvailG.gavg_errno0]);
    - the loop's invariant [pag_inv] holds both frames, [got] in gz_avail's; a round that reads more stores [got]
      there, so [env] is carried over the store by popping to gz_avail's sp and pushing again ([pag_env_store]);
    - [pag_rok] states [env] at gz_avail's own sp ([pag_env_pop]), since gz_avail's tail writes the head after the
      frames are popped;
    - read never answers EAGAIN ([read_spec]'s appended conjunct), so MU's EAGAIN arm is not walked: the plain
      [pag_ragain] is gone and [pag_err_arm] takes [e <> 11] ([again] stays 0). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UErrno14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzRFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RAvail.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PAvail.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContractsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadCallsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RAvailG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PAvailGL.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLoad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** GzP.GzComp's three list / array lemmas, restated here (       , 2026-11-07) so that gz_avail does not wait on
    gz_comp's 1.4 walk (GzComp's statements and proofs, word for word). *)
Lemma pag_u8arr_app : forall m a l1 l2,
  u8arr usegs m a (l1 ++ l2) <-> u8arr usegs m a l1 /\ u8arr usegs m (a + Z.of_nat (length l1)) l2.
Proof.
  intros m a l1 l2. unfold u8arr. rewrite bytes_at_app, length_app, Nat2Z.inj_add. split.
  - intros [[B1 B2] (Ha & Hl & W)]. split; split; try assumption.
    + split; [lia|]. split; [lia|]. intros i Hi. apply W. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (a + Z.of_nat (length l1) + i) with (a + (Z.of_nat (length l1) + i)) by lia. apply W. lia.
  - intros [[B1 (Ha & Hl & W1)] [B2 (Ha2 & Hl2 & W2)]]. split; [split; assumption|].
    split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_le_dec i (Z.of_nat (length l1))) as [Hlt|Hge].
    + apply W1. lia.
    + replace (a + i) with (a + Z.of_nat (length l1) + (i - Z.of_nat (length l1))) by lia. apply W2. lia.
Qed.

Lemma pag_lput_len : forall l off bs, 0 <= off -> off + zlen bs <= zlen l -> zlen (lput l off bs) = zlen l.
Proof. intros l off bs H1 H2. unfold lput, zlen in *. rewrite !length_app, length_firstn, length_skipn. lia. Qed.

Lemma pag_ivs_disjoint_app : forall l1 l2,
  ivs_disjoint (l1 ++ l2) <->
  ivs_disjoint l1 /\ ivs_disjoint l2 /\ Forall (fun a => Forall (fun b => snd a <= fst b \/ snd b <= fst a) l2) l1.
Proof.
  induction l1 as [|a l1 IH]; intros l2; cbn [app ivs_disjoint].
  - split; [intros H; split; [exact I| split; [exact H| constructor]]| intros (_ & H & _); exact H].
  - split.
    + intros [Ha H]. apply Forall_app in Ha. destruct Ha as [Ha1 Ha2]. apply IH in H. destruct H as (H1 & H2 & H3).
      split; [split; assumption|]. split; [exact H2|]. constructor; assumption.
    + intros ((Ha1 & H1) & H2 & H3). apply Forall_cons_iff in H3. destruct H3 as [Ha2 H3].
      split; [apply Forall_app; split; assumption|]. apply IH. split; [exact H1| split; assumption].
Qed.

Section AvailG.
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
Hypothesis Hsa : 96 + read_stack <= stack_of FGz_avail.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_file : St -> Z -> Prop.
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
Variable errno_at : St -> mem -> Z -> Prop.
Hypothesis READ : read_spec usegs gops read_stack addr env frame client rd_file errno_at.
(** read's error arm: strerror, gz_error. *)
Variable strerror_stack : Z.
Hypothesis Hss : 96 + strerror_stack <= stack_of FGz_avail.
Hypothesis Hsg : 96 + stack_of FGz_error <= stack_of FGz_avail.
(** 1.4: errno's cell (GzU.UErrno14): it exists apart from the stack and the handle, writes to it keep [env], and
    a contract's [errno_at] is its word; UBSan: the cell's address is nonnull and 4-aligned. *)
Hypothesis law_errno_cell : errno_cell_lawU addr env.
Hypothesis law_errno : errno_write_lawU addr env frame.
Hypothesis law_errno_at : errno_at_lawU env errno_at.
Hypothesis law_errno_ptr : errno_ptr_lawU env.
(** The state block is owned, so 16-aligned (UBSan checks gz_avail's and gz_load's state pointer). *)
Hypothesis LALIGN : law_owned_align addr env.
Hypothesis STRERR : strerror_spec usegs gops strerror_stack env frame.
Hypothesis GZERR : gz_error_stmt usegs gops gzio_pc_u stack_of addr env frame.
(** A call keeps the fd reading its file ([GzR.PLook]'s [rd_frame] for [rd_eof]). *)
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_file s fd -> rd_file s' fd.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation rresG := (rd_resG usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).

(** [MgU.GzR.PAvail.pa_ret_local] for any pending input in [in]. *)
Lemma pag_ret_local : forall c s m m' (g : G) file sp tp lo r,
  env c s m (own (Some g)) sp tp lo -> gzh s m file (Some g) ->
  (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  gz_erG (Some g) -> rd_okG rd_file (Some g) s -> g_mode g = GZ_READ -> (r = 0 \/ r = -1) ->
  munch [(bv_unsigned sp - 96, bv_unsigned sp)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  lo <= bv_unsigned sp - 96 ->
  env c s m' (own (Some g)) sp tp lo /\ frame c s s m m' sp [] /\ rresG file (g, r) s m' (wz r).
Proof.
  intros c s m m' g file sp tp lo r Henv Hf Hsrc Her Hrok Hmode Hr MU WM MI Hlo.
  pose proof LAWS as L.
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L.
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [lia| exact I]. }
  destruct (Lown c s m m' _ sp tp lo Henv MU' WM MI) as [Henv' Hfr].
  split; [exact Henv'|]. split; [exact Hfr|].
  unfold rd_resG, rd_afterG. cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|].
  split; [exact Hr|]. split; [exact Hmode|].
  split; [|split; assumption].
  destruct Hf as [[Hfile Hrel] Hok]. split; [split; [exact Hfile|]| exact Hok].
  eapply (gz_rel_away_src usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame);
    [exact Hrel| exact Hfile| exact Hsrc| exact MU| exact WM|].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hb.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hb.
  eapply Forall_impl; [|exact Hb]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
  split; [lia| exact I].
Qed.

(** The model's read path: the pending input moved to the front of [in] ([pag_g1]), then gz_load, then the input
    counted ([pag_fin]). *)
Definition pag_g1 (g : G) : G :=
  if negb (s_ain (g_strm g) =? 0) then set_inb (lput (b_data (g_in g)) 0 (in_avail g)) g else g.

Definition pag_fin (g : G) (res : G * list Z * Z) : G :=
  let '(g2, got, _) := res in
  set_src (SrcIn 0) (set_ain (s_ain (g_strm g) + zlen got) (set_inb (lput (b_data (g_in g2)) (s_ain (g_strm g)) got) g2)).

Lemma pag_g1_size : forall g, g_size (pag_g1 g) = g_size g.
Proof. intros g. unfold pag_g1. destruct (negb _); reflexivity. Qed.

(** The model's handle when a read failed: the bytes read before it are in [in], avail_in / next_in untouched. *)
Definition pag_err (g : G) (res : G * list Z * Z) : G :=
  let '(g2, got, _) := res in set_inb (lput (b_data (g_in g2)) (s_ain (g_strm g)) got) g2.

Lemma pag_model_main : forall (g : G) s (Q : G * Z -> St -> machine_state -> Prop) ms,
  (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> g_eof g = 0 ->
  implM usegs (gz_load_loop gops gfuel (set_again 0 (pag_g1 g)) (g_size g - s_ain (g_strm g)) []) s
    (fun res s' ms' => (snd res = 0 /\ evt usegs (Q (pag_fin g res, 0) s') ms')
                       \/ (snd res = -1 /\ evt usegs (Q (pag_err g res, -1) s') ms')) ms ->
  implM usegs (gz_avail gops gfuel g) s Q ms.
Proof.
  intros g s Q ms He Eeof H. unfold gz_avail.
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:E1.
  { exfalso. destruct He as [He|He]; rewrite He in E1; cbv in E1; discriminate E1. }
  destruct (negb (g_eof g =? 0)) eqn:E2.
  { exfalso. rewrite Eeof in E2. cbv in E2. discriminate E2. }
  cbv zeta. fold (pag_g1 g). rewrite pag_g1_size. unfold gz_load.
  rewrite gbind_mbind. eapply implM_bind; [exact H|].
  intros [[g2 got] r] s' ms' [[Er Hev]|[Er Hev]]; cbn [snd] in Er; subst r.
  - replace (0 =? -1) with false by reflexivity. cbv beta iota.
    rewrite gret_mret. apply implM_ret. exact Hev.
  - replace (-1 =? -1) with true by reflexivity. cbv beta iota.
    rewrite gret_mret. apply implM_ret. exact Hev.
Qed.

(** A pure callee's contract read as a machine fact. *)
Lemma pag_call_ret : forall {X} (a : X) s Q ms, implM usegs (gret gops a) s Q ms -> evt usegs (Q a s) ms.
Proof. intros X a s Q ms H. rewrite gret_mret in H. exact H. Qed.

(** [pag_g1] only rewrites [in]. *)
Lemma pag_g1_eq : forall g : G, pag_g1 g = set_inb (b_data (g_in (pag_g1 g))) g.
Proof.
  intros g. unfold pag_g1. destruct (negb _); [reflexivity|].
  destruct g as [self x mode fd path size want [bp bd] out direct how start eof past level strategy reset skip seek err
                 msg strm]. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* read's error arm: the handle gz_error leaves                               *)
(* ------------------------------------------------------------------------- *)

(** What gz_error keeps of a live read handle (its [Orest]): [in], [out], the path, the stream's blocks. *)
Definition own_err (g : G) : list (ptr * Z) :=
  buf_allocs (g_in g) ++ buf_allocs (g_out g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: z_allocs dblocks iblocks g.

(** What read's error arm keeps from gz_avail's entry: the stream's private half, [out], the path, the stream's blocks. *)
Definition kept_err (g : G) : list (Z * Z) :=
  (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE)
  :: fp_of addr (buf_allocs (g_out g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: z_allocs dblocks iblocks g).

(** The handle after the error arm: gz_error's x.have / error / message on [g] with [in] holding [D] and (1.4)
    [again] = [a] (1 after EAGAIN). *)
Definition gerr (g : G) (a h e : Z) (mg : option (ptr * list Z)) (D : list Z) : G :=
  set_msg mg (set_err e (set_have h (set_again a (set_inb D g)))).

Lemma own_err_perm : forall g : G, g_size g <> 0 ->
  Permutation (owned dblocks iblocks (Some g)) ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ own_err g).
Proof.
  intros g Hs. cbn [owned]. unfold gz_allocs, gz_owned, own_err, msg_allocs.
  rewrite (proj2 (Z.eqb_neq _ 0) Hs). apply perm_skip.
  rewrite <- app_assoc. apply Permutation_sym.
  eapply perm_trans; [apply Permutation_app_comm|].
  rewrite <- !app_assoc. cbn [app].
  apply Permutation_app_head. apply Permutation_app_head. apply perm_skip. apply Permutation_app_comm.
Qed.

Lemma own_err_owned : forall (g : G) pn, g_size g <> 0 -> In pn (own_err g) -> In pn (gz_owned dblocks iblocks g).
Proof.
  intros g pn Hs Hpn. unfold gz_owned. rewrite (proj2 (Z.eqb_neq _ 0) Hs). unfold own_err in Hpn.
  apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; apply in_or_app; left; exact Hpn|].
  apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; apply in_or_app; right; exact Hpn|].
  apply in_or_app. right. destruct Hpn as [<-|Hpn]; [left; reflexivity|]. right. apply in_or_app. right. exact Hpn.
Qed.

Lemma own_err_sep : forall g : G, g_size g <> 0 -> ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g)) (fp_of addr (own_err g)).
Proof.
  intros g Hs H. unfold gz_fp, gz_allocs, fp_of in H. cbn [map ivs_disjoint fst snd] in H. destruct H as [H _].
  rewrite Forall_forall in H |- *. intros iv Hiv. apply H.
  unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
  apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn))). exact (own_err_owned g pn Hs Hpn).
Qed.

Lemma own_err_in : forall (g : G) p, b_ptr (g_in g) = Some p ->
  In (addr p, addr p + zlen (b_data (g_in g))) (fp_of addr (own_err g)).
Proof. intros g p E. unfold own_err, buf_allocs. rewrite E. left. reflexivity. Qed.

Lemma pag_err_gerr : forall (g : G) ag h e mg D1 acc,
  pag_err g (set_msg mg (set_err e (set_have h (set_again ag (set_again 0 (set_inb D1 g))))), acc, -1)
  = gerr g ag h e mg (lput D1 (s_ain (g_strm g)) acc).
Proof.
  intros g ag h e mg D1 acc. unfold pag_err, gerr.
  destruct g as [self x mode fd path size want [bp bd] out direct how start eof past level strategy reset skip seek err
                 msg strm]. reflexivity.
Qed.

Lemma gz_fp_rd : forall (g : G) pi po, g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po ->
  gz_fp addr dblocks iblocks g =
    [(addr (g_self g), addr (g_self g) + GZ_STATE_SIZE); (addr pi, addr pi + zlen (b_data (g_in g)));
     (addr po, addr po + zlen (b_data (g_out g)));
     (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))]
    ++ fp_of addr (msg_allocs g) ++ fp_of addr (z_allocs dblocks iblocks g).
Proof.
  intros g pi po Hs Hpi Hpo. unfold gz_fp, gz_allocs, gz_owned, buf_allocs, msg_allocs.
  rewrite (proj2 (Z.eqb_neq _ 0) Hs), Hpi, Hpo. unfold fp_of. cbn [app map fst snd].
  rewrite map_app. reflexivity.
Qed.

Lemma gerr_perm : forall (g : G) ag h e mg D, g_size g <> 0 -> zlen D = zlen (b_data (g_in g)) ->
  Permutation ((g_self g, GZ_STATE_SIZE) :: msg_allocs (gerr g ag h e mg D) ++ own_err g)
              (owned dblocks iblocks (Some (gerr g ag h e mg D))).
Proof.
  intros g ag h e mg D Hs HD. cbn [owned]. unfold gz_allocs, gz_owned, own_err, msg_allocs.
  change (g_size (gerr g ag h e mg D)) with (g_size g). rewrite (proj2 (Z.eqb_neq _ 0) Hs).
  change (buf_allocs (g_in (gerr g ag h e mg D))) with (buf_allocs (mkBuf (b_ptr (g_in g)) D)).
  assert (EB : buf_allocs (mkBuf (b_ptr (g_in g)) D) = buf_allocs (g_in g)).
  { unfold buf_allocs. cbn [b_ptr b_data]. destruct (b_ptr (g_in g)); [rewrite HD|]; reflexivity. }
  rewrite EB. apply perm_skip.
  eapply perm_trans; [apply Permutation_app_comm|].
  rewrite <- !app_assoc. cbn [app].
  apply Permutation_app_head. apply Permutation_app_head. apply perm_skip. apply Permutation_app_comm.
Qed.

(** (1.4: [a] is the [again] gz_load left, 0 or 1.  Written for gz_ok with or without GzContracts r-next's 26th
    conjunct [in_int (g_again g)]: the tail after the 22nd conjunct is passed whole, or rebuilt with [a]'s range.) *)
Lemma gerr_ok : forall (g : G) ag h e mg D, gz_ok g -> (ag = 0 \/ ag = 1) -> (e = Z_ERRNO \/ e = Z_MEM_ERROR) ->
  (h = 0 \/ h = x_have (g_x g)) -> zlen D = zlen (b_data (g_in g)) -> gz_ok (gerr g ag h e mg D).
Proof.
  intros g ag h e mg D (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                       H19 & H20 & H21 & H22 & H23 & H24 & Htl) Ha He Hh HD.
  refine (conj _ (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj _ (conj H19 (conj H20 (conj H21
         (conj _ (conj H23 (conj H24 _)))))))))))))))))))))))).
  - change (0 <= h < 2 ^ 31). destruct Hh as [-> | ->]; lia.
  - change (in_int e). unfold in_int. destruct He as [-> | ->]; unfold Z_ERRNO, Z_MEM_ERROR; lia.
  - intros Hs. exact (eq_trans HD (H22 Hs)).
  - first [exact Htl
          | (split; [exact (proj1 Htl)|]; unfold in_int; cbn; destruct Ha as [-> | ->]; lia)].
Qed.

Lemma gerr_er : forall (g : G) ag h e mg D, er_rd g -> g_mode g = GZ_READ ->
  (e = Z_ERRNO \/ e = Z_MEM_ERROR) -> (h = 0 \/ h = x_have (g_x g)) -> msg_ok (gerr g ag h e mg D) ->
  Forall (fun c => 0 <= c < 256) D -> ag = 0 -> er_rd (gerr g ag h e mg D).
Proof.
  (* 1.4 (R): er_rd's appended [g_again g = 0]; the handle's [again] is [ag], so the premise [ag = 0] (s2, 2026-11-12) *)
  intros g ag h e mg D H Hm He Hh Hmo HDr Hag0 _.
  destruct (H Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & _ & H13 & H14 & _ & H16 & _ & _ & H19 & _).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj _ (conj H9 (conj H10 (conj H11
         (conj _ (conj H13 (conj H14 (conj Hmo (conj H16 (conj HDr (conj _ (conj H19 Hag0))))))))))))))))))).
  - change (h <> 0 -> 0 <= x_next (g_x g) /\ x_next (g_x g) + h <= 2 * g_size g). intros Hn.
    destruct Hh as [E|E]; [contradiction|]. rewrite E in Hn |- *. exact (H8 Hn).
  - change (e = Z_OK \/ e = Z_BUF_ERROR \/ e = Z_MEM_ERROR \/ e = Z_DATA_ERROR \/ e = Z_STREAM_ERROR \/ e = Z_ERRNO).
    destruct He as [-> | ->]; [right; right; right; right; right; reflexivity| right; right; left; reflexivity].
  - change (e = Z_BUF_ERROR -> g_eof g = 1 /\ s_ain (g_strm g) = 0 /\ g_how g = GZIP). intros E. exfalso.
    destruct He as [-> | ->]; unfold Z_ERRNO, Z_MEM_ERROR, Z_BUF_ERROR in E; lia.
Qed.

(** gz_avail's handle after read's error arm: [in] holds [D] (in memory at [m']), the stream and the rest as at [m]
    (kept: [kept_err]), the head and the message gz_error's. *)
Lemma gerr_rel : forall (m m' : mem) (g : G) ag h e mg D nxt inp outp start skip ni no ti to how past rst ao pad0 pad1 p1 p2,
  gz_fields addr g inp outp nxt start skip ni no how 0 past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  rw_cells usegs m (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  g_mode g = GZ_READ -> g_size g <> 0 -> (h = 0 \/ h = x_have (g_x g)) ->
  (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  keeps usegs (kept_err g) m m' -> u8arr usegs m' inp (gz_bytes D) -> zlen D = zlen (b_data (g_in g)) ->
  rw_cells usegs m' (addr (g_self g)) (head_cells addr (gerr g ag h e mg D) nxt inp outp start skip how 0 past rst pad0 pad1) ->
  (forall p bs, mg = Some (p, bs) ->
     u8arr usegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
               ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (own_err g))) ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) (gerr g ag h e mg D).
Proof.
  intros m m' g ag h e mg D nxt inp outp start skip ni no ti to how past rst ao pad0 pad1 p1 p2
         Hf Hmem Hz Hdisj Hrng Hzs Hm Hs Hh Hsrc KP U HD Hhead Hmsg.
  pose proof Hf as (Hfi & Hfo & _).
  destruct (Hfi Hs) as (pi & Epi & Einp).
  assert (Hol : out_live g) by (split; [exact Hs| left; exact Hm]).
  destruct (Hfo Hol) as (po & Epo & Eoutp).
  subst inp outp.
  set (pre := [(addr (g_self g), addr (g_self g) + GZ_STATE_SIZE); (addr pi, addr pi + zlen (b_data (g_in g)));
               (addr po, addr po + zlen (b_data (g_out g)));
               (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))]).
  assert (Efp : gz_fp addr dblocks iblocks g = pre ++ fp_of addr (msg_allocs g) ++ fp_of addr (z_allocs dblocks iblocks g))
    by exact (gz_fp_rd g pi po Hs Epi Epo).
  assert (Efp' : gz_fp addr dblocks iblocks (gerr g ag h e mg D)
                 = pre ++ fp_of addr (msg_allocs (gerr g ag h e mg D)) ++ fp_of addr (z_allocs dblocks iblocks g)).
  { rewrite (gz_fp_rd (gerr g ag h e mg D) pi po Hs Epi Epo).
    change (zlen (b_data (g_in (gerr g ag h e mg D)))) with (zlen D). rewrite HD. reflexivity. }
  assert (Eoe : fp_of addr (own_err g) = tl pre ++ fp_of addr (z_allocs dblocks iblocks g)).
  { unfold own_err, buf_allocs, fp_of. rewrite Epi, Epo. cbn [app map fst snd]. reflexivity. }
  pose proof Hdisj as Hdisj0. rewrite Efp in Hdisj0.
  apply pag_ivs_disjoint_app in Hdisj0. destruct Hdisj0 as (Dpre & Drest & Dx).
  apply pag_ivs_disjoint_app in Drest. destruct Drest as (_ & Dz & _).
  pose proof Hrng as Hrng0. rewrite Efp in Hrng0.
  apply Forall_app in Hrng0. destruct Hrng0 as [Rpre Rrest]. apply Forall_app in Rrest. destruct Rrest as [_ Rz].
  assert (Dxz : Forall (fun a => Forall (fun b => snd a <= fst b \/ snd b <= fst a)
                                        (fp_of addr (z_allocs dblocks iblocks g))) pre).
  { eapply Forall_impl; [| exact Dx]. intros a Ha. apply Forall_app in Ha. exact (proj2 Ha). }
  (* the new message lies apart from everything else *)
  assert (Hm' : forall q cs, mg = Some (q, cs) ->
            Forall (fun iv => addr q + zlen cs + 1 <= fst iv \/ snd iv <= addr q)
                   (pre ++ fp_of addr (z_allocs dblocks iblocks g))
            /\ 0 < addr q /\ addr q + zlen cs + 1 < 2 ^ 63).
  { intros q cs Em. destruct (Hmsg q cs Em) as (_ & Hq1 & Hq2 & Hq3). rewrite Eoe in Hq3.
    split; [| split; assumption]. unfold pre in Hq3 |- *. cbn [tl app] in Hq3 |- *. exact Hq3. }
  assert (KO : In (addr po, addr po + zlen (b_data (g_out g))) (kept_err g)).
  { right. unfold buf_allocs. rewrite Epo. left. reflexivity. }
  assert (KPa : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) (kept_err g)).
  { right. unfold fp_of. rewrite map_app. apply in_or_app. right. left. reflexivity. }
  exists nxt, (addr pi), (addr po), start, skip, ni, no, ti, to, how, 0, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|].
  split.
  { apply (GzCall.rw_cells_agree usegs m m' _ _ Hzs). eapply keeps_agree_iv; [exact KP| left; reflexivity| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  split.
  { destruct Hf as (Hf1 & Hf2 & Hf3 & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
    split; [exact Hf1|]. split; [exact Hf2|].
    split.
    { intros Hol' Hhv. destruct Hh as [Eh|Eh].
      - exfalso. apply (Hhv Hm). exact Eh.
      - apply Hf3; [exact Hol'|]. intros Hmr. rewrite <- Eh. exact (Hhv Hmr). }
    split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7|].
    split; [exact (proj1 Hf8)|].
    (* P1 (gzrel-nx-cand1): a read handle's next_in is not pinned *)
    intros Hw. exfalso. change (g_mode g = GZ_WRITE) in Hw. rewrite Hm in Hw. unfold GZ_WRITE, GZ_READ in Hw.
    discriminate. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg0).
    split; [intros _; exact U|].
    split.
    { intros _. apply (GzCall.u8arr_agree usegs m m' _ _ (Hou Hol)).
      eapply keeps_agree_iv; [exact KP| exact KO| lia|]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros Ha. destruct (Hsrc Ha) as (off & Eoff). specialize (Huser Ha). rewrite Eoff in Huser.
      change (s_src (g_strm (gerr g ag h e mg D))) with (s_src (g_strm g)). rewrite Eoff. cbv iota.
      change (zlen (b_data (g_in (gerr g ag h e mg D)))) with (zlen D). rewrite HD. exact Huser. }
    split.
    { apply (GzCall.u8arr_agree usegs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact KP| exact KPa| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. exact (proj1 (Hmsg p bs Em)). }
  split.
  { unfold gz_zstate in Hz |- *.
    change (s_z (g_strm (gerr g ag h e mg D))) with (s_z (g_strm g)).
    change (gz_live (gerr g ag h e mg D)) with (gz_live g).
    assert (Hz_keep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              keeps usegs ((addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
                           :: fp_of addr l) m m').
    { intros l Hl. eapply keeps_sub; [exact KP|]. apply not_outside_sub. constructor.
      - exists (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      - apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        right. apply in_fp. apply in_or_app. right. right. apply Hl. exact Hpn. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
    - destruct Hz as [j Hj]. exists j. apply (GzCall.rw_cells_agree usegs m m' _ _ Hj).
      eapply keeps_agree_iv; [exact KP| left; reflexivity| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
      change (Z.of_nat (cells_size [CB 64 j])) with 64. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
      apply (zrd_keeps _ m m' _ d Hd). apply Hz_keep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      apply (zri_keeps m m' _ i Hi). apply Hz_keep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn. }
  rewrite Efp'. unfold msg_allocs. change (g_msg (gerr g ag h e mg D)) with mg.
  split.
  - apply pag_ivs_disjoint_app. split; [exact Dpre|]. split.
    + apply pag_ivs_disjoint_app. split; [destruct mg as [[q cs]|]; cbn; [split; [constructor| exact I]| exact I]|].
      split; [exact Dz|].
      destruct mg as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
      constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs' & _ & _).
      apply Forall_app in Hs'. destruct Hs' as [_ Hs']. eapply Forall_impl; [| exact Hs'].
      intros b Hb. cbn [fst snd] in Hb |- *. lia.
    + rewrite Forall_forall. intros a Ha. apply Forall_app. split.
      * destruct mg as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
        constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs' & _ & _).
        rewrite Forall_forall in Hs'. specialize (Hs' a ltac:(apply in_or_app; left; exact Ha)). cbn [fst snd]. lia.
      * rewrite Forall_forall in Dxz. exact (Dxz a Ha).
  - apply Forall_app. split; [exact Rpre|]. apply Forall_app. split; [| exact Rz].
    destruct mg as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
    constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (_ & Hq1 & Hq2). cbn [fst snd]. lia.
Qed.

(** The handle after the read path: [again] = [ag] (1.4: 1 after EAGAIN), eof [e], [in]'s bytes [D], [a] bytes
    available at its start. *)
Definition gfin (g : G) (ag e a : Z) (D : list Z) : G :=
  set_src (SrcIn 0) (set_ain a (set_inb D (set_eof e (set_again ag g)))).

Lemma pag_fin_gfin : forall (g : G) ag eofb acc, g_eof g = 0 -> (eofb = 0 \/ eofb = 1) ->
  pag_fin g ((if eofb =? 1 then set_eof 1 (set_again ag (set_again 0 (pag_g1 g)))
              else set_again ag (set_again 0 (pag_g1 g))), acc, 0)
  = gfin g ag eofb (s_ain (g_strm g) + zlen acc) (lput (b_data (g_in (pag_g1 g))) (s_ain (g_strm g)) acc).
Proof.
  intros g ag eofb acc E0 He. unfold pag_fin, pag_g1, gfin.
  destruct g. cbn in E0. subst.
  destruct He as [-> | ->]; destruct (negb _); reflexivity.
Qed.

Lemma gfin_allocs : forall (g : G) ag e a D, zlen D = zlen (b_data (g_in g)) ->
  gz_allocs dblocks iblocks (gfin g ag e a D) = gz_allocs dblocks iblocks g.
Proof.
  intros g ag e a D HD. unfold gz_allocs, gz_owned, buf_allocs.
  change (b_data (g_in (gfin g ag e a D))) with D. rewrite HD. reflexivity.
Qed.

(** (Written for gz_ok with or without GzContracts r-next's 26th conjunct, as [gerr_ok].) *)
Lemma pag_ok_fin : forall (g : G) ag e a D, gz_ok g -> (ag = 0 \/ ag = 1) -> 0 <= a < 2 ^ 32 ->
  zlen D = zlen (b_data (g_in g)) -> in_int e -> gz_ok (gfin g ag e a D).
Proof.
  intros g ag e a D (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                     H19 & H20 & H21 & H22 & H23 & H24 & Htl) Hag Ha HD He.
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj He
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj Ha (conj H20 (conj H21
         (conj _ (conj H23 (conj H24 _)))))))))))))))))))))))).
  - intros Hs. exact (eq_trans HD (H22 Hs)).
  - first [exact Htl
          | (split; [exact (proj1 Htl)|]; unfold in_int; cbn; destruct Hag as [-> | ->]; lia)].
Qed.

Lemma pag_er_fin : forall (g : G) ag e a D, er_rd g -> g_mode g = GZ_READ -> g_size g <> 0 -> (e = 0 \/ e = 1) ->
  0 <= a <= g_size g -> Forall (fun c => 0 <= c < 256) D -> g_eof g = 0 -> ag = 0 -> er_rd (gfin g ag e a D).
Proof.
  (* 1.4 (R): er_rd's appended [g_again g = 0]; the premise [ag = 0] (s2, 2026-11-12) *)
  intros g ag e a D H Hm Hs He Ha HDr E0 Hag0 _.
  destruct (H Hm) as (H1 & H2 & H3 & H4 & _ & _ & _ & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & _ & H18 &
                      H19 & _).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj He (conj _ (conj _ (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj HDr (conj _ (conj H19 Hag0))))))))))))))))))).
  - intros E. exfalso. exact (Hs E).
  - intros _. exists 0. split; [reflexivity|]. change (0 <= 0 /\ 0 + a <= g_size g). lia.
  - change (g_err g = Z_BUF_ERROR -> e = 1 /\ a = 0 /\ g_how g = GZIP). intros E. exfalso.
    destruct (H18 E) as (E1 & _). lia.
Qed.

Lemma pag_fields_fin : forall (g : G) ag e a D inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (gfin g ag e a D) inp outp nxt start skip inp no how e past rst ao.
Proof.
  intros g ag e a D inp outp nxt start skip ni no how eof past rst ao (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9) Hm.
  refine (conj H1 (conj H2 (conj H3 (conj _ (conj H5 (conj H6 (conj _ (conj H8 _)))))))).
  - intros _. destruct (H4 Hm) as (E1 & E2 & _ & E4). exact (conj E1 (conj E2 (conj eq_refl E4))).
  - intros _. change (inp = inp + 0). lia.
  - (* P1 (gzrel-nx-cand1): a read handle's next_in is not pinned *)
    intros Hw. exfalso. change (g_mode g = GZ_WRITE) in Hw. rewrite Hm in Hw. unfold GZ_WRITE, GZ_READ in Hw.
    discriminate.
Qed.

Lemma lput_nil : forall (l : list Z) off, lput l off [] = l.
Proof. intros l off. unfold lput. cbn [app length]. rewrite Nat.add_0_r. apply firstn_skipn. Qed.

Lemma pag_in_avail0 : forall g : G, s_ain (g_strm g) = 0 -> in_avail g = [].
Proof. intros g E. unfold in_avail, lsub. rewrite E. destruct (s_src (g_strm g)); reflexivity. Qed.

(** [in] after the copy, as the model has it, for any [avail_in]. *)
Lemma pag_g1_in : forall g : G, b_data (g_in (pag_g1 g)) = lput (b_data (g_in g)) 0 (in_avail g).
Proof.
  intros g. unfold pag_g1. destruct (s_ain (g_strm g) =? 0) eqn:E; cbn [negb]; cbv iota.
  - apply Z.eqb_eq in E. rewrite (pag_in_avail0 g E). symmetry. apply lput_nil.
  - reflexivity.
Qed.

Lemma pag_g1_fd : forall g : G, g_fd (pag_g1 g) = g_fd g.
Proof. intros g. unfold pag_g1. destruct (negb _); reflexivity. Qed.

(** [in]'s bytes stay in 0..255 through the copy and the reads ([er_rd]'s last conjunct). *)
Lemma pag_Forall_firstn : forall (P : Z -> Prop) k (l : list Z), Forall P l -> Forall P (firstn k l).
Proof. intros P k l H. rewrite <- (firstn_skipn k l) in H. apply Forall_app in H. exact (proj1 H). Qed.

Lemma pag_Forall_skipn : forall (P : Z -> Prop) k (l : list Z), Forall P l -> Forall P (skipn k l).
Proof. intros P k l H. rewrite <- (firstn_skipn k l) in H. apply Forall_app in H. exact (proj2 H). Qed.

Lemma pag_Forall_lput : forall (P : Z -> Prop) (l : list Z) off bs, Forall P l -> Forall P bs -> Forall P (lput l off bs).
Proof.
  intros P l off bs Hl Hb. unfold lput. apply Forall_app. split; [apply pag_Forall_firstn; exact Hl|].
  apply Forall_app. split; [exact Hb| apply pag_Forall_skipn; exact Hl].
Qed.

Lemma pag_g1_rng : forall g : G, (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  Forall (fun c => 0 <= c < 256) (b_data (g_in g)) -> Forall (fun c => 0 <= c < 256) (b_data (g_in (pag_g1 g))).
Proof.
  intros g Hs H. rewrite pag_g1_in. apply pag_Forall_lput; [exact H|].
  destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E]; [rewrite (pag_in_avail0 g E); apply Forall_nil|].
  destruct (Hs E) as (off & Eo). unfold in_avail. rewrite Eo. unfold lsub.
  apply pag_Forall_firstn. apply pag_Forall_skipn. exact H.
Qed.

Lemma pag_in_avail_len : forall (g : G) off, (s_ain (g_strm g) <> 0 -> s_src (g_strm g) = SrcIn off) ->
  0 <= off -> 0 <= s_ain (g_strm g) -> off + s_ain (g_strm g) <= zlen (b_data (g_in g)) ->
  zlen (in_avail g) = s_ain (g_strm g).
Proof.
  intros g off Es H0 H1 H2. destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E].
  - rewrite (pag_in_avail0 g E), E. reflexivity.
  - unfold in_avail. rewrite (Es E). unfold lsub, zlen in *. rewrite length_firstn, length_skipn. lia.
Qed.

(** The copy loop's view of the pending bytes. *)
Lemma pag_nth_sub : forall (d : list Z) off n j, 0 <= off -> 0 <= n -> off + n <= zlen d -> 0 <= j < n ->
  nth_error (gz_bytes d) (Z.to_nat (off + j)) = nth_error (gz_bytes (lsub d off n)) (Z.to_nat j).
Proof.
  intros d off n j H0 H1 H2 Hj. unfold gz_bytes, lsub. rewrite !nth_error_map, nth_error_firstn.
  replace (Z.to_nat j <? Z.to_nat n)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
  rewrite nth_error_skipn. rewrite Z2Nat.inj_add by lia. reflexivity.
Qed.

(** The array the copy leaves is the model's [lput d 0 S]. *)
Lemma pag_d1 : forall (d S : list Z) (D' : list byte) n, zlen S = n -> n <= zlen d ->
  length D' = length (gz_bytes d) ->
  (forall j, 0 <= j < n -> nth_error D' (Z.to_nat j) = nth_error (gz_bytes S) (Z.to_nat j)) ->
  (forall j, n <= j -> nth_error D' (Z.to_nat j) = nth_error (gz_bytes d) (Z.to_nat j)) ->
  D' = gz_bytes (lput d 0 S).
Proof.
  intros d S D' n ES Hn HL HS HD. apply nth_error_ext. intros i.
  unfold lput. replace (Z.to_nat 0) with O by reflexivity. rewrite firstn_O, app_nil_l, Nat.add_0_l.
  unfold zlen in ES, Hn.
  destruct (Nat.lt_ge_cases i (Z.to_nat n)) as [Hi|Hi].
  - specialize (HS (Z.of_nat i) ltac:(lia)). rewrite Nat2Z.id in HS. rewrite HS.
    rewrite <- ES, Nat2Z.id in Hi.
    assert (Hl : (i < length (map (Z_to_bv 8) S))%nat) by (rewrite length_map; exact Hi).
    unfold gz_bytes. rewrite map_app, (nth_error_app1 _ _ Hl). reflexivity.
  - specialize (HD (Z.of_nat i) ltac:(lia)). rewrite Nat2Z.id in HD. rewrite HD.
    rewrite <- ES, Nat2Z.id in Hi.
    assert (Hl : (length (map (Z_to_bv 8) S) <= i)%nat) by (rewrite length_map; exact Hi).
    unfold gz_bytes. rewrite map_app, (nth_error_app2 _ _ Hl).
    rewrite length_map, !nth_error_map, nth_error_skipn. f_equal. f_equal.
    rewrite Nat.add_comm. symmetry. apply Nat.sub_add. exact Hi.
Qed.
(* ------------------------------------------------------------------------- *)
(* gz_load's read loop                                                       *)
(* ------------------------------------------------------------------------- *)

(** A model head's pad0 is 16 bytes. *)
Lemma pad0_14_len : forall (h : G) p, (16 <= length p)%nat -> length (pad0_14 h p) = 16%nat.
Proof.
  intros h p L. unfold pad0_14.
  destruct (g_mode h =? GZ_READ); rewrite ?length_app, ?length_firstn, ?length_skipn, ?le4_length14; lia.
Qed.

Section Loop.
Variables (g g1 : G) (c : Cl) (s0 : St) (m0 : mem) (sp tp gp ra : word) (lo : Z).
Variables (s0r s1r s2r s3r s4r s5 s6 s7 s8 s9 s10 s11 : word).
Variables (A : Z) (have nxt pos mode fdv path size want inp outp direct how start past level strategy reset skip seek
           err msg : Z) (pad0r pad1 : list byte) (ni ti no ao to : Z) (p1 p2 : list byte).
Variables (n : Z) (d1 : list Z).

(** 1.4: the head's pad0 is the model's ([GzRel.pad0_14] of the raw bytes [pad0r]); [heada ag] is the head once
    gz_load has stored [again] = [ag] there. *)
Local Notation pad0 := (pad0_14 g pad0r).
Local Notation head eof := (gz_head have nxt pos mode fdv path size want inp outp direct how start eof past level
                                    strategy reset skip seek err msg pad0 pad1).
Local Notation heada ag eof := (gz_head have nxt pos mode fdv path size want inp outp direct how start eof past level
                                        strategy reset skip seek err msg (pad0_ag ag pad0) pad1).
Local Notation zpub ni ain := (zs_head ni ain ti no ao to p1 p2).
Local Notation O := (own (Some g)).
Local Notation usp := (bv_unsigned sp).
Local Notation len := (size - n).
Local Notation ecell := (bv_unsigned tp + -164).
Local Notation frm := [C8 s4r; C8 s3r; C8 s2r; C8 s1r; C8 s0r; C8 ra].

(** What the handle owns besides [in]: the state block, [out], the path, the message, the stream's blocks. *)
Definition own_rest : list (ptr * Z) :=
  (g_self g, GZ_STATE_SIZE) :: buf_allocs (g_out g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
  :: (match g_msg g with Some (p, bs) => [(p, zlen bs + 1)] | None => [] end) ++ z_allocs dblocks iblocks g.

(** [own_rest] past the state block. *)
Definition own_tail : list (ptr * Z) :=
  buf_allocs (g_out g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
  :: (match g_msg g with Some (p, bs) => [(p, zlen bs + 1)] | None => [] end) ++ z_allocs dblocks iblocks g.

(** 1.4: what the loop keeps from its first head on: [own_rest] without the head (gz_load writes [again] there
    before the loop, and the end writes eof / next_in / avail_in), so the z_stream's private half and the tail. *)
Definition rest_iv : list (Z * Z) :=
  (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr own_tail.

(** MU's two frames: gz_load's at [sp - 96] (8 free bytes, gz_avail's caller's s5 .. s1, then s0 = state and the
    return into gz_avail) and gz_avail's at [sp - 32] (12 free bytes, [got], the caller's s0 and ra). *)
Local Notation frl jl := [CB 8 jl; C8 s5; C8 s4r; C8 s3r; C8 s2r; C8 s1r; C8 (wz A); C8 (wz PC_GAV_LOAD_RET)].
Local Notation fra j got := [CB 12 j; C4 (wz got); C8 s0r; C8 ra].

(** The loop's invariant at its head, [acc] read so far (1.4: [again] cleared). *)
Definition pag_inv (acc : list Z) (s : St) (m : mem) (j jl : list byte) : Prop :=
  env c s m O (wz (usp - 96)) tp lo /\ frame c s0 s m0 m sp [] /\ rd_file s fdv
  /\ rw_cells usegs m (usp + -96) (frl jl) /\ rw_cells usegs m (usp + -32) (fra j (zlen acc))
  /\ stk usegs m lo (usp + -96)
  /\ rw_cells usegs m A (heada 0 0) /\ rw_cells usegs m (A + 136) (zpub ni n)
  /\ u8arr usegs m inp (gz_bytes (lput d1 n acc)) /\ keeps usegs rest_iv m0 m /\ mem_inv usegs m.

Hypothesis HA : 0 < A.
Hypothesis HAg : A = addr (g_self g).
Hypothesis HAal : A mod 8 = 0.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis Hsp64 : lo <= usp - 96.
Hypothesis Hsp63 : usp < 2 ^ 63.
(** gz_avail's entry [env] (to pop to and push from again around the [got] store). *)
Hypothesis Henv0 : env c s0 m0 O sp tp lo.
Hypothesis Hsp16 : usp mod 16 = 0.
Hypothesis Herr : err = Z_OK \/ err = Z_BUF_ERROR.
Hypothesis Hn : 0 <= n.
Hypothesis Hnl : n <= size.
Hypothesis Hsz : 0 < size < 2 ^ 30.
Hypothesis Hd1 : zlen d1 = size.
Hypothesis Hfd : 0 <= fdv < 2 ^ 31.
Hypothesis Hg1fd : g_fd g1 = fdv.
Hypothesis Hinp : 0 < inp.
Hypothesis Hinlo : inp + size <= lo.
Hypothesis HinA : inp + size <= A \/ A + 184 <= inp.
Hypothesis Hin_owned : owned_in addr O [(inp, inp + size)].
Hypothesis Hrest_owned : Forall (fun iv => owned_in addr O [iv]) (fp_of addr own_rest).
Hypothesis Hrest_disj : Forall (fun iv => snd iv <= inp \/ inp + size <= fst iv) (fp_of addr own_rest).
Hypothesis Hlostk : lo <= usp - 96 - read_stack.

(** read's error arm: the model's handle (1.4: gz_load's, with [again] cleared), the head, gz_error's callee
    facts.  [Hhead_eq] for any pad0, so that it serves the head with [again] stored. *)
Hypothesis Eg1 : g1 = set_again 0 (set_inb d1 g).
Hypothesis Hhead_eq : forall p,
  gz_head have nxt pos mode fdv path size want inp outp direct how start 0 past level strategy reset skip seek err msg p
          pad1
  = gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp
            outp (g_direct g) how start 0 past (g_level g) (g_strategy g) reset skip (g_seek g) (g_err g)
            (msg_addr addr g) p pad1.
Hypothesis Hp16 : (16 <= length pad0r)%nat.
Hypothesis HA63 : A + GZ_STATE_SIZE < 2 ^ 63.
Hypothesis Hpath0 : cstr usegs m0 (addr (fst (g_path g))) (snd (g_path g)).
Hypothesis Hplen : zlen (snd (g_path g)) < 32.
Hypothesis Hinterr : in_int (g_err g).
Hypothesis Hmsgok : msg_ok g.
Hypothesis Hmsgr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63.
Hypothesis HOperm : Permutation O ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ own_err g).
Hypothesis HOdisj : Forall (fun iv => A + GZ_STATE_SIZE <= fst iv \/ snd iv <= A) (fp_of addr (own_err g)).
Hypothesis Hin_err : In (inp, inp + size) (fp_of addr (own_err g)).
Hypothesis Hloss : lo <= usp - 96 - strerror_stack.
Hypothesis Hlosg : lo <= usp - 96 - stack_of FGz_error.

Lemma pag_sp96_mod : (usp - 96) mod 16 = 0.
Proof. rewrite <- (Z.mod_add (usp - 96) 6 16) by lia. replace (usp - 96 + 6 * 16) with usp by lia. exact Hsp16. Qed.

(** [env] at gz_avail's own sp, from [env] at the loop's (the two frames are stack). *)
Lemma pag_env_pop : forall s m cs1 cs2,
  env c s m O (wz (usp + -96)) tp lo -> stk usegs m lo (usp + -96) ->
  rw_cells usegs m (usp + -96) cs1 -> cells_size cs1 = 64%nat ->
  rw_cells usegs m (usp + -32) cs2 -> cells_size cs2 = 32%nat ->
  env c s m O sp tp lo.
Proof.
  pose proof LAWS as L.
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L.
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  intros s m cs1 cs2 He ST C1 S1 C2 S2.
  assert (Hspi : bv_unsigned (wz (usp + -96)) = usp - 96) by (rewrite unsigned_lit by lia; lia).
  pose proof (stk_release usegs m lo (usp + -96) cs1 ST C1 ltac:(lia)) as ST1. rewrite S1 in ST1.
  replace (usp + -96 + Z.of_nat 64) with (usp + -32) in ST1 by lia.
  pose proof (stk_release usegs m lo (usp + -32) cs2 ST1 C2 ltac:(lia)) as ST2. rewrite S2 in ST2.
  replace (usp + -32 + Z.of_nat 32) with usp in ST2 by lia.
  eapply Lpop; [exact He| exact Henv0| rewrite Hspi; lia|]. rewrite Hspi. eapply pa_stk_sub; [exact ST2| lia].
Qed.

(** A store in gz_avail's frames keeps [env] at the loop's sp, and is a frame of gz_avail's own. *)
Lemma pag_env_store : forall s m m' cs1 cs2,
  env c s m O (wz (usp + -96)) tp lo -> stk usegs m lo (usp + -96) ->
  rw_cells usegs m (usp + -96) cs1 -> cells_size cs1 = 64%nat ->
  rw_cells usegs m (usp + -32) cs2 -> cells_size cs2 = 32%nat ->
  munch [(usp - 32, usp)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  env c s m' O (wz (usp + -96)) tp lo /\ frame c s s m m' sp [].
Proof.
  pose proof LAWS as L.
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L.
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  intros s m m' cs1 cs2 He ST C1 S1 C2 S2 MU WM MI.
  assert (Hspi : bv_unsigned (wz (usp + -96)) = usp - 96) by (rewrite unsigned_lit by lia; lia).
  pose proof (pag_env_pop s m cs1 cs2 He ST C1 S1 C2 S2) as E1.
  assert (MU' : munch ((lo, usp) :: fp_of addr O) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [lia| exact I]. }
  destruct (Lown c s m m' O sp tp lo E1 MU' WM MI) as [_ Hfr].
  split; [eapply Lpush; [exact E1| rewrite Hspi; lia| exact MU'| exact WM| exact MI]| exact Hfr].
Qed.

(** What the handle owns besides [in] lies below the free stack. *)
Lemma pag_rest_below : Forall (fun iv => snd iv <= lo) (fp_of addr own_rest).
Proof.
  pose proof (law_below _ _ _ _ _ _ _ Henv0) as Hb.
  eapply Forall_impl; [|exact Hrest_owned]. intros iv H.
  inversion H as [|iv' l (lo' & hi' & Hin & L1 & L2) _ E]. subst.
  pose proof (proj1 (Forall_forall _ _) Hb _ Hin) as D. cbn [snd] in D. lia.
Qed.

(** 1.4: so does what the loop keeps ([rest_iv]: the z_stream's private half and [own_rest]'s tail). *)
Lemma pag_restiv_below : Forall (fun iv => snd iv <= lo) rest_iv.
Proof.
  unfold rest_iv. constructor.
  - cbn [snd]. rewrite <- HAg. exact HAlo.
  - pose proof pag_rest_below as H.
    change (fp_of addr own_rest)
      with ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr own_tail) in H.
    exact (Forall_inv_tail H).
Qed.

(** The invariant over a store of [got] in gz_avail's frame. *)
Lemma pag_inv_store : forall acc s m m' j jl cs2,
  env c s m O (wz (usp + -96)) tp lo -> frame c s0 s m0 m sp [] -> rd_file s fdv ->
  rw_cells usegs m (usp + -96) (frl jl) -> rw_cells usegs m (usp + -32) cs2 -> cells_size cs2 = 32%nat ->
  rw_cells usegs m' (usp + -32) (fra j (zlen acc)) -> stk usegs m lo (usp + -96) ->
  rw_cells usegs m A (heada 0 0) -> rw_cells usegs m (A + 136) (zpub ni n) ->
  u8arr usegs m inp (gz_bytes (lput d1 n acc)) -> keeps usegs rest_iv m0 m ->
  0 <= zlen acc <= len ->
  munch [(usp - 32, usp)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  pag_inv acc s m' j jl.
Proof.
  pose proof LAWS as L.
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L.
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  intros acc s m m' j jl cs2 He Hfr Hrd FRL FR0 S2 FR' STK GH ZP U KP Hacc MU WM MI'.
  destruct (pag_env_store s m m' _ _ He STK FRL eq_refl FR0 S2 MU WM MI') as [He' Hfr'].
  assert (Hspe : wz (usp - 96) = wz (usp + -96)) by (f_equal; lia).
  assert (LU : Z.of_nat (length (gz_bytes (lput d1 n acc))) = size).
  { unfold gz_bytes. rewrite length_map. pose proof (pag_lput_len d1 n acc ltac:(lia) ltac:(lia)) as E.
    unfold zlen in E, Hd1. lia. }
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  split; [rewrite Hspe; exact He'|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr')|].
  split; [exact Hrd|].
  split; [eapply rw_cells_transport; [exact FRL| exact MU| exact WM| cbn; split; [lia| exact I]]|].
  split; [exact FR'|].
  split; [eapply stk_transport_disjoint; [exact STK| exact MU| exact WM| cbn; split; [lia| exact I]]|].
  split; [unfold gz_head; eapply rw_cells_transport; [exact GH| exact MU| exact WM| cbn; split; [lia| exact I]]|].
  split; [unfold zs_head; eapply rw_cells_transport; [exact ZP| exact MU| exact WM| cbn; split; [lia| exact I]]|].
  split; [eapply u8arr_transport; [exact U| exact MU| exact WM| cbn; rewrite LU; split; [lia| exact I]]|].
  split; [| exact MI'].
  eapply keeps_trans; [exact KP|]. eapply munch_keeps; [exact MU| exact WM|]. intros x Hx.
  destruct (not_outside_in _ _ Hx) as (a & b & Hab & Hx').
  pose proof (proj1 (Forall_forall _ _) pag_restiv_below _ Hab) as D1. cbn [fst snd] in D1.
  cbn [outside]. split; [lia| exact I].
Qed.

(** gz_load's last store of [got] (in gz_avail's frame), seen from gz_avail's own sp. *)
Lemma pag_after_store : forall s m m1 acc,
  env c s m O sp tp lo -> frame c s0 s m0 m sp [] -> keeps usegs rest_iv m0 m ->
  u8arr usegs m inp (gz_bytes (lput d1 n acc)) -> 0 <= zlen acc <= len ->
  munch [(usp - 32, usp)] m m1 -> wmono usegs m m1 -> mem_inv usegs m1 ->
  env c s m1 O sp tp lo /\ frame c s0 s m0 m1 sp [] /\ keeps usegs rest_iv m0 m1
  /\ u8arr usegs m1 inp (gz_bytes (lput d1 n acc)).
Proof.
  pose proof LAWS as L.
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L.
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  intros s m m1 acc He Hfr KP U Hacc MU WM MI.
  assert (MU' : munch ((lo, usp) :: fp_of addr O) m m1).
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [lia| exact I]. }
  destruct (Lown c s m m1 O sp tp lo He MU' WM MI) as [He' Hfr'].
  assert (LU : Z.of_nat (length (gz_bytes (lput d1 n acc))) = size).
  { unfold gz_bytes. rewrite length_map. pose proof (pag_lput_len d1 n acc ltac:(lia) ltac:(lia)) as E.
    unfold zlen in E, Hd1. lia. }
  split; [exact He'|]. split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr')|].
  split.
  - eapply keeps_trans; [exact KP|]. eapply munch_keeps; [exact MU| exact WM|]. intros x Hx.
    destruct (not_outside_in _ _ Hx) as (a & b & Hab & Hx').
    pose proof (proj1 (Forall_forall _ _) pag_restiv_below _ Hab) as D1. cbn [fst snd] in D1.
    cbn [outside]. split; [lia| exact I].
  - eapply u8arr_transport; [exact U| exact MU| exact WM| cbn; rewrite LU; split; [lia| exact I]].
Qed.

Lemma pag_owned_sub : forall a b a' b', owned_in addr O [(a, b)] -> a <= a' -> b' <= b -> owned_in addr O [(a', b')].
Proof.
  intros a b a' b' H H1 H2. inversion H as [|iv l (lo' & hi' & Hin & L1 & L2) _ E]. subst.
  constructor; [| constructor]. exists lo', hi'. cbn [fst snd] in *. split; [exact Hin| lia].
Qed.

Lemma pag_gbind' : forall {X Y} (x : @M St X) (f : X -> @M St Y) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof. intros X Y x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pag_gret : forall {X} (a : X) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof. intros X a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

(** gz_avail returned 0 after the loop: [acc] read, eof set iff the last read returned 0; (1.4) [again] = [ag], 1
    only when a read answered EAGAIN after some bytes ([pag_ragain]'s case: eof 0, [acc] not empty). *)
Definition pag_rok (res : G * list Z * Z) (s' : St) (ms' : machine_state) : Prop :=
  exists acc ag eofb m_last m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc',
    res = ((if eofb =? 1 then set_eof 1 (set_again ag g1) else set_again ag g1), acc, 0)
    /\ ms' = MS (mkR ra sp gp tp t0 t1 t2 s0r s1r (wz 0) a1 a2 a3 a4 a5 a6 a7 s2r s3r s4r s5 s6 s7 s8 s9 s10 s11
                     t3 t4 t5 t6) F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ frm0 fc' /\ (eofb = 0 \/ eofb = 1) /\ zlen acc <= len
    /\ ((ag = 0 /\ (eofb = 0 -> zlen acc = len)) \/ (ag = 1 /\ eofb = 0 /\ 0 < zlen acc))
    /\ Forall (fun c => 0 <= c < 256) acc
    /\ env c s' m_last O sp tp lo /\ frame c s0 s' m0 m_last sp [] /\ rd_file s' fdv
    /\ keeps usegs rest_iv m0 m_last /\ u8arr usegs m_last inp (gz_bytes (lput d1 n acc))
    /\ munch [(A, A + 184)] m_last m' /\ wmono usegs m_last m' /\ mem_inv usegs m' /\ stk usegs m' lo usp
    /\ rw_cells usegs m' A (heada ag eofb) /\ rw_cells usegs m' (A + 136) (zpub inp (n + zlen acc))
    (* 1.4 (R), APPENDED (s2, 2026-11-12): read_spec's [r <> - EAGAIN] leaves [again] at 0, for er_rd's last conjunct *)
    /\ ag = 0.

(** gz_avail returned -1 after a failed read: [acc] read before it, the handle gz_error made of [g1] with
    (1.4) [again] = [ag] (1 after EAGAIN). *)
Definition pag_rerr (res : G * list Z * Z) (s' : St) (ms' : machine_state) : Prop :=
  exists acc ag g' m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc',
    res = (g', acc, -1)
    /\ ms' = MS (mkR ra sp gp tp t0 t1 t2 s0r s1r (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2r s3r s4r s5 s6 s7 s8 s9 s10 s11
                     t3 t4 t5 t6) F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ frm0 fc' /\ zlen acc <= len /\ Forall (fun c => 0 <= c < 256) acc
    /\ (ag = 0 \/ ag = 1) /\ err_result (set_again ag g1) Z_ERRNO g' /\ msg_ok g'
    /\ env c s' m' ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ own_err g) (wz (usp - 96)) tp lo
    /\ frame c s0 s' m0 m' sp [] /\ rd_file s' fdv
    /\ keeps usegs (kept_err g) m0 m' /\ u8arr usegs m' inp (gz_bytes (lput d1 n acc))
    /\ rw_cells usegs m' A (head_cells addr g' nxt inp outp start skip how 0 past reset pad0r pad1)
    /\ (forall p bs, g_msg g' = Some (p, bs) ->
          u8arr usegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
          /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
                    ((A, A + GZ_STATE_SIZE) :: fp_of addr (own_err g)))
    /\ mem_inv usegs m' /\ stk usegs m' lo usp
    (* 1.4 (R), APPENDED (s2, 2026-11-12): as in [pag_rok] *)
    /\ ag = 0.

Definition pag_ret (res : G * list Z * Z) (s' : St) (ms' : machine_state) : Prop :=
  pag_rok res s' ms' \/ pag_rerr res s' ms'.

(** The [in] buffer after a read of [bs] into its slice [a, b): the parts before and after kept, the slice written. *)
Lemma pag_inbuf : forall (m m2 : mem) K (X bs : list Z) a b,
  u8arr usegs m inp (gz_bytes X) -> zlen X = size -> 0 <= a <= b -> b <= size -> zlen bs <= b - a ->
  keeps usegs K m m2 -> In (inp, inp + a) K -> In (inp + b, inp + size) K ->
  u8arr usegs m2 (inp + a) (gz_bytes (lput (lsub X a (b - a)) 0 bs)) ->
  u8arr usegs m2 inp (gz_bytes (lput X a bs)).
Proof.
  intros m m2 K X bs a b U HX Hab Hb Hbs Hk K1 K3 Um.
  pose proof U as U0. rewrite (pgl_split3 X a b) in U0 by lia.
  unfold gz_bytes in U0. rewrite !map_app in U0.
  apply pag_u8arr_app in U0 as [U1 U0]. apply pag_u8arr_app in U0 as [_ U3].
  assert (LA : length (map (Z_to_bv 8) (firstn (Z.to_nat a) X)) = Z.to_nat a)
    by (rewrite length_map, length_firstn; unfold zlen in HX; lia).
  assert (LB : length (map (Z_to_bv 8) (lsub X a (b - a))) = Z.to_nat (b - a))
    by (unfold lsub; rewrite length_map, length_firstn, length_skipn; unfold zlen in HX; lia).
  rewrite LA, LB in U3.
  replace (inp + Z.of_nat (Z.to_nat a) + Z.of_nat (Z.to_nat (b - a))) with (inp + b) in U3 by lia.
  replace (inp + Z.of_nat (Z.to_nat a)) with (inp + a) in * by lia.
  assert (AG1 : agree_on m m2 inp (Z.of_nat (length (map (Z_to_bv 8) (firstn (Z.to_nat a) X))))).
  { eapply keeps_agree_iv; [exact Hk| exact K1| lia| rewrite LA; lia]. }
  pose proof (GzCall.u8arr_agree usegs m m2 inp _ U1 AG1) as U1'.
  assert (AG3 : agree_on m m2 (inp + b) (Z.of_nat (length (map (Z_to_bv 8) (skipn (Z.to_nat b) X))))).
  { eapply keeps_agree_iv; [exact Hk| exact K3| lia| rewrite length_map, length_skipn; unfold zlen in HX; lia]. }
  pose proof (GzCall.u8arr_agree usegs m m2 (inp + b) _ U3 AG3) as U3'.
  rewrite <- (pgl_join3 X bs a b) by lia. unfold gz_bytes. rewrite !map_app.
  apply pag_u8arr_app. split; [exact U1'|]. rewrite LA.
  replace (inp + Z.of_nat (Z.to_nat a)) with (inp + a) by lia.
  apply pag_u8arr_app. split; [exact Um|].
  assert (LM : length (map (Z_to_bv 8) (lput (lsub X a (b - a)) 0 bs)) = Z.to_nat (b - a)).
  { rewrite length_map. pose proof (pag_lput_len (lsub X a (b - a)) 0 bs ltac:(lia)) as E.
    unfold lsub, zlen in E |- *. rewrite length_firstn, length_skipn in E. unfold zlen in HX, Hbs. lia. }
  rewrite LM. replace (inp + a + Z.of_nat (Z.to_nat (b - a))) with (inp + b) by lia. exact U3'.
Qed.
(** [kept_err] inside what a call keeps. *)
Lemma kept_err_sub : forall K (m m' : mem),
  (exists iv, In iv K /\ fst iv <= A + GZ_OFF_STRM /\ A + GZ_STATE_SIZE <= snd iv) ->
  (forall pn, In pn (buf_allocs (g_out g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: z_allocs dblocks iblocks g) ->
     In (addr (fst pn), addr (fst pn) + snd pn) K) ->
  keeps usegs K m m' -> keeps usegs (kept_err g) m m'.
Proof.
  intros K m m' (iv & HK & H1 & H2) HT Hk. eapply keeps_sub; [exact Hk|]. apply not_outside_sub. constructor.
  - exists iv. split; [exact HK|]. cbn [fst snd]. rewrite <- HAg. lia.
  - apply Forall_forall. intros jv Hjv. exists jv. split; [|lia].
    unfold fp_of in Hjv. apply in_map_iff in Hjv. destruct Hjv as (pn & <- & Hpn). exact (HT pn Hpn).
Qed.

(** The loop's handle with [again] = 0 is itself (1.4: gz_load cleared it). *)
Lemma g1_again0 : set_again 0 g1 = g1.
Proof. rewrite Eg1. reflexivity. Qed.

(** [kept_err] inside what the loop keeps. *)
Lemma kept_err_rest : forall (m m' : mem), keeps usegs rest_iv m m' -> keeps usegs (kept_err g) m m'.
Proof.
  intros m m' Hk. eapply kept_err_sub; [| | exact Hk].
  - exists (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
    cbn [fst snd]. lia.
  - intros pn Hpn. right. apply in_fp. unfold own_tail. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn].
    + apply in_or_app. left. exact Hpn.
    + apply in_or_app. right. destruct Hpn as [<-|Hpn]; [left; reflexivity| right; apply in_or_app; right; exact Hpn].
Qed.

(** [kept_err] lies outside the head's first [GZ_OFF_STRM] bytes, which the error arm's [again] store writes. *)
Lemma kept_err_head : forall (m m' : mem), munch [(A, A + 136)] m m' -> wmono usegs m m' ->
  keeps usegs (kept_err g) m m'.
Proof.
  intros m m' MU WM. eapply munch_keeps; [exact MU| exact WM|]. intros x Hx.
  destruct (not_outside_in _ _ Hx) as (a & b & Hab & Hx'). cbn [outside]. split; [|exact I].
  unfold kept_err in Hab. destruct Hab as [Eab|Hab].
  - injection Eab as Ea Eb. subst a b. unfold GZ_OFF_STRM in Hx'. lia.
  - assert (Hin : In (a, b) (fp_of addr (own_err g))).
    { unfold fp_of in Hab |- *. apply in_map_iff in Hab. destruct Hab as (pn & E & Hpn).
      apply in_map_iff. exists pn. split; [exact E|]. unfold own_err. apply in_or_app. right. exact Hpn. }
    pose proof (proj1 (Forall_forall _ _) HOdisj _ Hin) as D. cbn [fst snd] in D. unfold GZ_STATE_SIZE in D. lia.
Qed.

(** read failed ([e] its errno, read back from errno's cell, 1.4): unless EAGAIN came after some bytes,
    [again] = 1 on EAGAIN, strerror(e), gz_error(state, Z_ERRNO, text), gz_avail returns -1. *)
Lemma pag_err_arm : forall (acc : list Z) (s' : St) (m2 : mem) (j jl : list byte) (e : Z)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  0 < e < 4096 -> e <> 11 -> 0 <= zlen acc <= len -> Forall (fun c => 0 <= c < 256) acc ->
  env c s' m2 O (wz (usp + -96)) tp lo -> frame c s0 s' m0 m2 sp [] -> rd_file s' fdv -> errno_at s' m2 e ->
  rw_cells usegs m2 (usp + -96) (frl jl) -> rw_cells usegs m2 (usp + -32) (fra j (zlen acc)) ->
  rw_cells usegs m2 A (heada 0 0) ->
  keeps usegs rest_iv m0 m2 -> u8arr usegs m2 inp (gz_bytes (lput d1 n acc)) -> frm0 fc ->
  implM usegs (gbind gops (gz_error gops (set_again (if e =? 11 then 1 else 0) g1) Z_ERRNO (Some (gstrerror gops e)))
                     (fun g' => gret gops (g', acc, -1))) s'
    pag_ret
    (MS (mkR (wz PC_GAV_READ_RET) (wz (usp + -96)) gp tp t0 t1 t2 (wz A) (wz (usp + -20)) (wz (-1)) a1 a2 a3 a4 a5 a6
             a7 (wz ecell) (wz len) (wz (inp + n)) (wz 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GAV_READ_RET) fc None m2
        (seg_rom usegs)).
Proof.
  pose proof LAWS as L.
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L.
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  intros acc s' m2 j jl e t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc He He11 Hacc Hacr Henv2 Fr2 Hrd2 Herrno FRL2 FR2
         GH2 KP2 U2 Hfc.
  pose proof He11 as Hne11.
  assert (Hspi : bv_unsigned (wz (usp + -96)) = usp - 96) by (rewrite unsigned_lit by lia; lia).
  assert (Hspe : wz (usp - 96) = wz (usp + -96)) by (f_equal; lia).
  assert (Hsp48 : (bv_unsigned (wz (usp + -96))) mod 16 = 0) by (rewrite Hspi; exact pag_sp96_mod).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  (* errno's cell: it holds [e], apart from the handle *)
  pose proof (law_errno_at _ _ _ _ _ _ _ _ Henv2 Herrno) as EC.
  destruct (law_errno_cell _ _ _ _ _ _ _ Henv2) as (_ & Htp1 & Htp2 & Htpd).
  assert (HtpA : ecell + 4 <= A \/ A + GZ_STATE_SIZE <= ecell).
  { change (fp_of addr O) with (gz_fp addr dblocks iblocks g) in Htpd.
    pose proof (proj1 (Forall_forall _ _) Htpd _ (in_gzfp_self addr dblocks iblocks g)) as D. cbn [fst snd] in D. lia. }
  set (ag := if e =? 11 then 1 else 0).
  assert (Hag : ag = 0 \/ ag = 1) by (unfold ag; destruct (e =? 11); [right| left]; reflexivity).
  assert (Hag0 : ag = 0) by (unfold ag; rewrite (proj2 (Z.eqb_neq e 11) Hne11); reflexivity).
  assert (LU : Z.of_nat (length (gz_bytes (lput d1 n acc))) = size).
  { unfold gz_bytes. rewrite length_map. pose proof (pag_lput_len d1 n acc ltac:(lia) ltac:(lia)) as E.
    unfold zlen in E, Hd1. lia. }
  set (Kall := fp_of addr O).
  assert (KA : In (A, A + GZ_STATE_SIZE) Kall).
  { unfold Kall. change (fp_of addr O) with (gz_fp addr dblocks iblocks g). rewrite HAg. apply in_gzfp_self. }
  assert (KT : forall pn, In pn (own_err g) -> In (addr (fst pn), addr (fst pn) + snd pn) Kall).
  { intros pn Hpn. unfold Kall. apply in_fp. apply (Permutation_in _ (Permutation_sym HOperm)).
    right. apply in_or_app. right. exact Hpn. }
  (* the frame cells survive each call (they lie above its sp) *)
  assert (FRk : forall c' sa sb ma mb Fa cs, frame c' sa sb ma mb (wz (usp + -96)) [] -> usp - 96 <= Fa ->
            rw_cells usegs ma Fa cs -> rw_cells usegs mb Fa cs).
  { intros c' sa sb ma mb Fa cs Hf HF Hc. apply (pa_rw_cells_eq usegs ma mb _ _ Hc). intros x Hx.
    eapply Labove; [exact Hf| rewrite Hspi; lia| exact I]. }
  assert (FRm : forall sa sb ma mb, frame c sa sb ma mb (wz (usp + -96)) [] -> frame c sa sb ma mb sp []).
  { intros sa sb ma mb Hf. eapply Lmono; [exact Hf| rewrite Hspi; lia| intros x H; exact H]. }
  (* 1.4, MU: errno read back through its cell (s2); [e] is not EAGAIN, so nothing is stored; to strerror *)
  assert (Eag : ag = 0)
    by (unfold ag; replace (e =? 11) with false by (symmetry; apply Z.eqb_neq; exact He11); reflexivity).
  destruct (law_errno_ptr _ _ _ _ _ _ _ Henv2) as [Htp0 _].
  change (wz PC_GAV_READ_RET) with (wz PC_GZL_READ_RET).
  eapply implM_evt.
  { eapply gzl_err with (A := A) (B := inp + n) (L := len) (H := usp + -20) (P := ecell) (e := e);
      first [exact EC | exact MI2 | exact He | exact He11 | lia]. }
  intros ms3 (a1' & ->).
  (* no store on this path: the plain proof's m3 is m2 here *)
  pose proof (munch_refl [(A, A + 136)] m2) as MU3. pose proof (wmono_refl usegs m2) as WM3.
  destruct (Lown c s' m2 m2 _ _ tp lo Henv2
              (munch_refl ((lo, bv_unsigned (wz (usp + -96))) :: fp_of addr O) m2) WM3 MI2) as [Henv3 Hfr3].
  assert (GH3 : rw_cells usegs m2 A (heada ag 0)) by (rewrite Eag; exact GH2).
  pose proof U2 as U3.
  (* the path: kept by the loop *)
  assert (LP : Z.of_nat (length (gz_bytes (snd (g_path g) ++ [0]))) = zlen (snd (g_path g)) + 1).
  { unfold gz_bytes. rewrite length_map, <- zlen_app1. reflexivity. }
  assert (KPp : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) rest_iv).
  { right. apply (in_fp addr own_tail (fst (g_path g), zlen (snd (g_path g)) + 1)). unfold own_tail.
    apply in_or_app. right. left. reflexivity. }
  assert (HpE : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) (fp_of addr (own_err g))).
  { apply (in_fp addr (own_err g) (fst (g_path g), zlen (snd (g_path g)) + 1)). unfold own_err.
    apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (proj1 (Forall_forall _ _) HOdisj _ HpE) as Dp. cbn [fst snd] in Dp. unfold GZ_STATE_SIZE in Dp.
  pose proof Hpath0 as [Hpb Hpc].
  assert (Hpb3 : bytes_at usegs m2 (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0]))).
  { apply (GzCall.bytes_at_agree usegs m0 m2 _ _ Hpb).
    eapply keeps_agree_iv; [exact KP2| exact KPp| lia| rewrite LP; lia]. }
  (* strerror(e) *)
  change (wz GZL_STRERROR) with (wz GZC_STRERROR).
  pose proof (STRERR O Kall e He) as SE. unfold call_contract in SE.
  eapply implM_evt.
  { eapply pag_call_ret. eapply SE; [exact Henv3| reflexivity| rewrite Hspi; lia| exact Hsp48| exact Hfc]. }
  intros ms6 Hp6. unfold gz_post in Hp6.
  destruct Hp6 as (q0 & q1 & q2 & c0' & c1' & c2' & c3' & c4' & c5' & c6' & c7' & q3 & q4 & q5 & q6 & F6 & fc6 & m6 & -> &
                   Hfc6 & Henv6 & Hfr6 & Hk6 & (M & -> & HMc & HMro & HMl & HMs)).
  rewrite ret_pc_even by (unfold PC_GZL_STRERR_RET; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv6) as MI6.
  eapply implM_evt; [eapply gzl_err_strerr; first [exact MI6| assumption| lia]|].
  intros ms7 ->.
  (* what strerror kept *)
  pose proof (pa_keeps_cells _ _ _ _ _ _ _ _ GH3 Hk6 KA) as GH6.
  rewrite gz_head_size in GH6. unfold GZ_STATE_SIZE in GH6. specialize (GH6 ltac:(lia) ltac:(lia)).
  assert (Hpath6 : cstr usegs m6 (addr (fst (g_path g))) (snd (g_path g))).
  { split; [|exact Hpc].
    assert (KAp : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) Kall).
    { apply (KT (fst (g_path g), zlen (snd (g_path g)) + 1)). unfold own_err. apply in_or_app. right.
      apply in_or_app. right. left. reflexivity. }
    apply (GzCall.bytes_at_agree usegs m2 m6 _ _ Hpb3).
    eapply keeps_agree_iv; [exact Hk6| exact KAp| lia| rewrite LP; lia]. }
  (* gz_error(state, Z_ERRNO, text) on gz_load's handle, [again] = [ag] *)
  apply pag_gbind'. rewrite Eg1.
  set (X := set_again ag (set_again 0 (set_inb d1 g))).
  assert (Hpin : In (fst (g_path X), zlen (snd (g_path X)) + 1) (own_err g)).
  { unfold own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  assert (HOd' : Forall (fun iv => addr (g_self X) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self X))
                        (fp_of addr (own_err g))).
  { change (addr (g_self X)) with (addr (g_self g)). rewrite <- HAg. exact HOdisj. }
  pose proof (GZERR X Z_ERRNO (Some (gstrerror gops e)) M (own_err g) nxt inp outp start skip how 0 past
                reset pad0r pad1 ltac:(unfold in_int, Z_ERRNO; lia) Hinterr ltac:(change (0 < addr (g_self g)); lia)
                ltac:(change (addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63); lia) Hplen Hpin HOd' Hmsgok Hmsgr) as GE.
  cbv zeta in GE. unfold call_contract in GE.
  change (wz GZL_GZERROR) with (wz (gzio_pc_u FGz_error)).
  assert (Henv6' : env c s' m6 ((g_self X, GZ_STATE_SIZE) :: msg_allocs X ++ own_err g) (wz (usp + -96)) tp lo).
  { eapply Lperm; [exact HOperm| exact Henv6]. }
  rewrite (Hhead_eq (pad0_ag ag pad0)) in GH6. rewrite (pad0_ag_14 g pad0r ag Hp16) in GH6.
  eapply implM_mono.
  { eapply GE; [exact Henv6' | | rewrite Hspi; lia | exact Hsp48 | exact Hfc6].
    cbv beta. split; [|split; [|split; [|split]]].
    - change (rw_cells usegs m6 (addr (g_self g))
                (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g)
                         (g_want g) inp outp (g_direct g) how start 0 past (g_level g) (g_strategy g) reset skip
                         (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 (set_again ag g) pad0r) pad1)).
      rewrite <- HAg. exact GH6.
    - exact Hpath6.
    - change (addr (g_self X)) with (addr (g_self g)). rewrite <- HAg. reflexivity.
    - rewrite pa_gzw_wz. reflexivity.
    - split; [exact HMc|]. split; [exact HMro|]. split; [exact HMl|]. split; [reflexivity|].
      intros _. exact HMs. }
  intros g' st8 ms8 Hp8. unfold gz_post in Hp8.
  destruct Hp8 as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F8 & fc8 & m8 & -> &
                   Hfc8 & Henv8 & Hfr8 & Hk8 & (Her8 & Hmok8 & Hhead8 & Hmsg8)).
  rewrite ret_pc_even by (unfold PC_GZL_GZERR_RET; lia).
  change (wz PC_GZL_GZERR_RET) with (wz PC_GAV_GZERR_RET).
  apply pag_gret.
  pose proof (Lmi _ _ _ _ _ _ _ Henv8) as MI8.
  pose proof (Lstk _ _ _ _ _ _ _ Henv8) as STK8. rewrite Hspi in STK8.
  replace (usp - 96) with (usp + -96) in STK8 by lia.
  assert (FRL8 : rw_cells usegs m8 (usp + -96) (frl jl)).
  { apply (FRk _ _ _ _ _ _ _ Hfr8); [lia|]. apply (FRk _ _ _ _ _ _ _ Hfr6); [lia| exact FRL2]. }
  assert (FR8 : rw_cells usegs m8 (usp + -32) (fra j (zlen acc))).
  { apply (FRk _ _ _ _ _ _ _ Hfr8); [lia|]. apply (FRk _ _ _ _ _ _ _ Hfr6); [lia| exact FR2]. }
  eapply evt_mono.
  { eapply gavg_err_ret with (lo := lo) (j := j) (jl := jl) (got := zlen acc);
      first [exact FRL8 | exact FR8 | exact STK8 | exact MI8 | eassumption | lia]. }
  intros ms9 (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & -> & STK9).
  right. exists acc, ag, g', m8, w0, w1, w2, e1, e2, e3, e4, e5, e6, e7, w3, w4, w5, w6, F8, fc8.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Hfc8|]. split; [lia|]. split; [exact Hacr|].
  split; [exact Hag|].
  split; [rewrite Eg1; exact Her8|]. split; [exact Hmok8|].
  split; [rewrite Hspe; exact Henv8|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Fr2 (FRm _ _ _ _ Hfr3))
                                                   (FRm _ _ _ _ Hfr6)) (FRm _ _ _ _ Hfr8))|].
  split; [exact (rd_frame _ _ _ _ _ _ _ _ Hfr8 (rd_frame _ _ _ _ _ _ _ _ Hfr6 Hrd2))|].
  assert (KTail : forall pn, In pn (buf_allocs (g_out g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
                                    :: z_allocs dblocks iblocks g) -> In pn (own_err g)).
  { intros pn Hpn. unfold own_err. apply in_or_app. right. exact Hpn. }
  split.
  { eapply keeps_trans; [eapply keeps_trans; [eapply keeps_trans|]|].
    - exact (kept_err_rest m0 m2 KP2).
    - exact (kept_err_head m2 m2 MU3 WM3).
    - eapply kept_err_sub; [| | exact Hk6].
      + exists (A, A + GZ_STATE_SIZE). split; [exact KA| cbn [fst snd]; unfold GZ_OFF_STRM; lia].
      + intros pn Hpn. apply KT. apply KTail. exact Hpn.
    - eapply kept_err_sub; [| | exact Hk8].
      + exists (addr (g_self X) + GZ_OFF_STRM, addr (g_self X) + GZ_STATE_SIZE).
        split; [left; reflexivity| cbn [fst snd]; change (addr (g_self X)) with (addr (g_self g)); lia].
      + intros pn Hpn. right. apply in_fp. apply KTail. exact Hpn. }
  split.
  { pose proof Hin_owned as HIO. inversion HIO as [|iv l (lo' & hi' & Hin' & L1 & L2) _ EIO].
    cbn [fst snd] in L1, L2.
    apply (GzCall.u8arr_agree usegs m6 m8).
    - apply (GzCall.u8arr_agree usegs m2 m6 _ _ U3).
      eapply keeps_agree_iv; [exact Hk6| exact Hin'| lia| rewrite LU; lia].
    - eapply keeps_agree_iv; [exact Hk8| right; exact Hin_err| lia| rewrite LU; lia]. }
  split.
  { change (addr (g_self X)) with (addr (g_self g)) in Hhead8. rewrite <- HAg in Hhead8. exact Hhead8. }
  split.
  { intros p bs Em. rewrite HAg. exact (Hmsg8 p bs Em). }
  split; [exact MI8|]. split; [exact STK9| exact Hag0].
Qed.

(** The loop from its head, [acc] read so far ([len = 0] when [in] was full: one read of 0 bytes, as C's do-while).
    1.4 at MU: s1 = &got (in gz_avail's frame), s2 = errno's cell, s3 = [len], s4 = [in + n], s5 = 1. *)
Lemma pag_loop : forall (k : nat) (acc : list Z) (s : St) (m : mem) (j jl : list byte)
    (ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pag_inv acc s m j jl -> 0 <= zlen acc <= len -> Forall (fun c => 0 <= c < 256) acc -> frm0 fc ->
  implM usegs (gz_load_loop gops k g1 len acc) s pag_ret
    (MS (mkR ra' (wz (usp + -96)) gp tp t0 t1 t2 (wz A) (wz (usp + -20)) (wz (zlen acc)) a1 a2 a3 a4 a5 a6 a7 (wz ecell)
             (wz len) (wz (inp + n)) (wz 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GAV_LOOP) fc None m (seg_rom usegs)).
Proof.
  pose proof LAWS as L.
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L.
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  induction k as [|k IH]; intros acc s m j jl ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc INV Hacc Hacr Hfc.
  { cbn [gz_load_loop]. rewrite gunr_munr. apply implM_unr. }
  destruct INV as (Henv & Hfr & Hrd & FRL & FR & STK & GH & ZP & U & KP & MI).
  set (got := zlen acc) in *.
  set (get := Z.min (len - got) GZ_MAXPUT).
  assert (Hget : 0 <= get <= len - got /\ get <= 2 ^ 30) by (subst get; unfold GZ_MAXPUT; lia).
  (* the machine to read's entry *)
  eapply implM_evt.
  { eapply gavg_loop_read with (A := A) (have := have) (nxt := nxt) (pos := pos) (mode := mode) (fd := fdv)
      (path := path) (size := size) (want := want) (inp := inp) (outp := outp) (direct := direct) (how := how)
      (start := start) (past := past) (level := level) (strategy := strategy) (reset := reset) (skip := skip)
      (seek := seek) (msg := msg) (pad1 := pad1) (p0 := pad0_ag 0 pad0) (n := n) (got := got) (len := len) (eof := 0)
      (err := err) (H := usp + -20);
      first [exact GH | exact MI | assumption | lia]. }
  intros ms1 (t0' & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->).
  cbn [gz_load_loop]. rewrite Hg1fd. change (Z.min (len - zlen acc) GZ_MAXPUT) with get.
  apply pag_gbind'. unfold c_read. apply pag_gbind'.
  set (Bf := inp + n + got). set (w := lsub d1 (n + got) get).
  assert (Hwl : zlen w = get) by (unfold w, lsub, zlen in *; rewrite length_firstn, length_skipn; lia).
  set (Kx := fp_of addr own_rest ++ [(inp, Bf); (Bf + get, inp + size); (usp + -96, usp)]).
  assert (Hdst : dst_ok addr O [] Bf (zlen w)).
  { left. split; [reflexivity|]. apply (pag_owned_sub inp (inp + size)); [exact Hin_owned| lia| lia]. }
  assert (Hdisj : disj_all [(Bf, Bf + zlen w)] Kx).
  { unfold disj_all, Kx. apply Forall_app. split.
    - eapply Forall_impl; [|exact Hrest_disj]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
      split; [lia| exact I].
    - repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd disjoint_from]; (split; [lia | exact I]). }
  pose proof (READ O [] Kx fdv Bf w Hfd ltac:(lia) Hdst Hdisj) as RD. unfold call_contract in RD.
  replace (gsys_read gops fdv get) with (gsys_read gops fdv (zlen w)) by (rewrite Hwl; reflexivity).
  assert (LX : Z.of_nat (length (lput d1 n acc)) = size).
  { pose proof (pag_lput_len d1 n acc ltac:(lia) ltac:(unfold got in *; lia)) as E. unfold zlen in E, Hd1. lia. }
  assert (Usl : u8arr usegs m Bf (gz_bytes w)).
  { pose proof U as U0.
    rewrite (pgl_split3 (lput d1 n acc) (n + got) (n + got + get)) in U0 by (unfold zlen; lia).
    unfold gz_bytes in U0. rewrite !map_app in U0.
    apply pag_u8arr_app in U0 as [_ U0]. apply pag_u8arr_app in U0 as [U0 _].
    rewrite length_map, length_firstn in U0.
    replace (inp + Z.of_nat (Nat.min (Z.to_nat (n + got)) (length (lput d1 n acc)))) with Bf in U0
      by (unfold Bf; lia).
    replace (n + got + get - (n + got)) with get in U0 by lia.
    rewrite pgl_lsub_lput in U0 by lia. exact U0. }
  assert (Hspi : bv_unsigned (wz (usp + -96)) = usp - 96) by (rewrite unsigned_lit by lia; lia).
  assert (Hspe0 : wz (usp - 96) = wz (usp + -96)) by (f_equal; lia).
  rewrite Hspe0 in Henv.
  eapply implM_mono.
  { change (wz GI_READ) with (wz GZC_READ). eapply RD; [exact Henv | | | | exact Hfc].
    - cbv beta. split; [exact Hrd|]. split; [exact Usl|]. split; [reflexivity|]. split; [reflexivity|].
      split; [rewrite Hwl; reflexivity|]. split; [| left; reflexivity].
      unfold kx_off, Kx. apply Forall_app. split.
      + eapply Forall_impl; [|exact Hrest_owned]. intros iv H. left. exact H.
      + apply Forall_cons; [left; apply (pag_owned_sub inp (inp + size)); [exact Hin_owned| cbn; lia| cbn; lia]|].
        apply Forall_cons; [left; apply (pag_owned_sub inp (inp + size)); [exact Hin_owned| cbn; lia| cbn; lia]|].
        apply Forall_cons; [right; rewrite Hspi; cbn; lia|]. apply Forall_nil.
    - rewrite Hspi. lia.
    - rewrite Hspi. exact pag_sp96_mod. }
  intros [r bs] s' ms2 Hpost.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Ec0 & Hrd2 & Hrr & Hpos & Hneg).
  cbn [fst snd] in *. subst c0.
  rewrite ret_pc_even by (unfold PC_GAV_READ_RET; lia).
  (* what the read kept *)
  assert (KA : In (A, A + GZ_STATE_SIZE) Kx).
  { unfold Kx, own_rest. apply in_or_app. left. cbn [fp_of map fst snd]. left. rewrite HAg. reflexivity. }
  assert (KF : In (usp + -96, usp) Kx) by (unfold Kx; apply in_or_app; right; right; right; left; reflexivity).
  assert (KP1 : In (inp, Bf) Kx) by (unfold Kx; apply in_or_app; right; left; reflexivity).
  assert (KP3 : In (Bf + get, inp + size) Kx) by (unfold Kx; apply in_or_app; right; right; left; reflexivity).
  pose proof (pa_keeps_cells _ _ _ _ _ _ _ _ FRL Hk2 KF) as FRL2. specialize (FRL2 ltac:(lia) ltac:(cbn; lia)).
  pose proof (pa_keeps_cells _ _ _ _ _ _ _ _ FR Hk2 KF) as FR2. specialize (FR2 ltac:(lia) ltac:(cbn; lia)).
  pose proof (pa_keeps_cells _ _ _ _ _ _ _ _ GH Hk2 KA) as GH2.
  rewrite gz_head_size in GH2. unfold GZ_STATE_SIZE in GH2. specialize (GH2 ltac:(lia) ltac:(lia)).
  pose proof (pa_keeps_cells _ _ _ _ _ _ _ _ ZP Hk2 KA) as ZP2.
  rewrite zs_head_size in ZP2. unfold GZ_STATE_SIZE, ZSTREAM_PUB in ZP2. specialize (ZP2 ltac:(lia) ltac:(lia)).
  pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite Hspi in STK2.
  replace (usp - 96) with (usp + -96) in STK2 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  assert (Fr2' : frame c s0 s' m0 m2 sp []).
  { eapply Ltrans; [exact Hfr|]. eapply Lmono; [exact Hfr2| rewrite Hspi; lia| intros x H; exact H]. }
  (* 1.4: the loop keeps the head-less rest *)
  assert (KP2 : keeps usegs rest_iv m0 m2).
  { eapply keeps_trans; [exact KP|]. eapply keeps_sub; [exact Hk2|]. apply not_outside_sub. constructor.
    - exists (A, A + GZ_STATE_SIZE). split; [exact KA|]. cbn [fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. lia.
    - apply Forall_forall. intros jv Hjv. exists jv. split; [|lia]. unfold Kx. apply in_or_app. left.
      unfold fp_of in Hjv |- *. apply in_map_iff in Hjv. destruct Hjv as (pn & <- & Hpn).
      apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn))). unfold own_rest. right. exact Hpn. }
  destruct (Z_lt_le_dec r 0) as [Rneg | Rnn].
  { (* read failed: errno read back, EAGAIN, strerror, gz_error, or (EAGAIN after bytes) a return of 0 *)
    destruct (Hneg Rneg) as (Herrno & Uw & Hnag).  (* 1.4 (R): read_spec's appended `r <> - EAGAIN` *)
    assert (Ef : (r <? 0) = true) by (apply Z.ltb_lt; exact Rneg). rewrite Ef in *.
    rewrite pa_gzw_wz in *.
    replace (sys_failed r) with true
      by (unfold sys_failed; symmetry; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
    apply pag_gret. apply evt_done. cbv beta iota zeta.
    (* the in buffer is as before the read *)
    assert (U2 : u8arr usegs m2 inp (gz_bytes (lput (lput d1 n acc) (n + got) []))).
    { eapply (pag_inbuf m m2 Kx (lput d1 n acc) [] (n + got) (n + got + get));
        [exact U | rewrite pag_lput_len by (unfold got in *; lia); exact Hd1 | lia | lia | change (zlen (@nil Z)) with 0; lia | exact Hk2 | | |].
      - replace (inp + (n + got)) with Bf by (unfold Bf; lia). exact KP1.
      - replace (inp + (n + got + get)) with (Bf + get) by (unfold Bf; lia). exact KP3.
      - rewrite lput_nil. replace (n + got + get - (n + got)) with get by lia. rewrite pgl_lsub_lput by lia.
        replace (inp + (n + got)) with Bf by (unfold Bf; lia). exact Uw. }
    rewrite lput_nil in U2.
    unfold blocked, EAGAIN.
    assert (N11 : - r <> 11) by (unfold EAGAIN in Hnag; lia).
    assert (Ega : (if - r =? 11 then set_again 1 g1 else g1) = set_again (if - r =? 11 then 1 else 0) g1)
      by (destruct (- r =? 11); [reflexivity| symmetry; exact g1_again0]).
    rewrite Ega.
    replace ((- r =? 11) && negb (zlen acc =? 0)) with false
      by (symmetry; apply andb_false_intro1; apply Z.eqb_neq; exact N11).
    cbv iota.
    (* strerror, gz_error, -1 *)
    apply (pag_err_arm acc s' m2 j jl (- r)); first [exact Henv2 | exact Fr2' | exact Hrd2 | exact Herrno | exact FRL2
                                                    | exact FR2 | exact GH2 | exact KP2 | exact U2 | exact Hfc2
                                                    | exact Hacr | exact N11 | lia]. }
  destruct (Hpos Rnn) as (Erl & Erw & Umid & Hbr).
  assert (Ef : (r <? 0) = false) by (apply Z.ltb_ge; exact Rnn). rewrite Ef in *.
  rewrite pa_gzw_wz in *.
  replace (sys_failed r) with false by (unfold sys_failed; symmetry; apply andb_false_intro2; apply Z.ltb_ge; lia).
  apply pag_gret. apply evt_done. cbv beta iota.
  assert (U2 : u8arr usegs m2 inp (gz_bytes (lput d1 n (acc ++ bs)))).
  { rewrite <- lput_app by (unfold got in *; lia).
    eapply (pag_inbuf m m2 Kx (lput d1 n acc) bs (n + got) (n + got + get));
      [exact U | rewrite pag_lput_len by (unfold got in *; lia); exact Hd1 | lia | lia | lia | exact Hk2 | | |].
    - replace (inp + (n + got)) with Bf by (unfold Bf; lia). exact KP1.
    - replace (inp + (n + got + get)) with (Bf + get) by (unfold Bf; lia). exact KP3.
    - replace (n + got + get - (n + got)) with get by lia. rewrite pgl_lsub_lput by lia.
      replace (inp + (n + got)) with Bf by (unfold Bf; lia). exact Umid. }
  assert (Hzb : zlen bs = r) by (symmetry; exact Erl).
  assert (Hspe : wz (usp - 96) = wz (usp + -96)) by (f_equal; lia).
  pose proof (pag_env_pop s' m2 _ _ Henv2 STK2 FRL2 eq_refl FR2 eq_refl) as Henv2s.
  destruct (Z.eq_dec r 0) as [R0 | RP].
  - (* end of file *)
    rewrite R0 in *. clear R0.
    assert (Ebs : bs = []) by (destruct bs as [|b0 bs']; [reflexivity| unfold zlen in Hzb; cbn [length] in Hzb; lia]).
    subst bs.
    rewrite app_nil_r in U2. cbv iota. apply pag_gret.
    eapply evt_mono.
    { eapply gavg_done with (A := A) (lo := lo) (have := have) (nxt := nxt) (pos := pos) (mode := mode) (fd := fdv)
        (path := path) (size := size) (want := want) (inp := inp) (outp := outp) (direct := direct) (how := how)
        (start := start) (past := past) (level := level) (strategy := strategy) (reset := reset) (skip := skip)
        (seek := seek) (msg := msg) (pad1 := pad1) (ni := ni) (ti := ti) (no := no) (ao := ao)
        (to := to) (zp1 := p1) (zp2 := p2) (p0 := pad0_ag 0 pad0) (err := err) (n := n) (got := got) (len := len)
        (r := 0) (j := j) (jl := jl);
        first [exact FRL2 | exact FR2 | exact STK2 | exact GH2 | exact ZP2 | exact MI2 | assumption | left; reflexivity
              | lia]. }
    intros ms3 (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & m1 & m3 &
                -> & MU1 & WM1 & MI1 & MU3 & WM3 & MI3 & STK3 & GH3 & ZP3).
    destruct (pag_after_store s' m2 m1 acc Henv2s Fr2' KP2 U2 ltac:(unfold got in *; lia) MU1 WM1 MI1)
      as (Henv1s & Fr1' & KPm & Um).
    left. exists acc, 0, 1, m1, m3, w0, w1, w2, e1, e2, e3, e4, e5, e6, e7, w3, w4, w5, w6, F2, fc2.
    split; [rewrite g1_again0; reflexivity|]. split; [reflexivity|]. split; [exact Hfc2|]. split; [right; reflexivity|].
    split; [unfold got in *; lia|]. split; [left; split; [reflexivity| intros C; discriminate C]|].
    split; [exact Hacr|].
    split; [exact Henv1s|]. split; [exact Fr1'|]. split; [exact Hrd2|]. split; [exact KPm|].
    split; [exact Um|]. split; [exact MU3|]. split; [exact WM3|]. split; [exact MI3|]. split; [exact STK3|].
    split; [exact GH3|]. rewrite Z.add_0_r in ZP3. split; [exact ZP3| reflexivity].
  - (* bytes came in *)
    assert (Rp : 0 < r) by lia.
    assert (Ezl : zlen (acc ++ bs) = got + r) by (unfold got, zlen in *; rewrite length_app; lia).
    destruct r as [|p|p]; [lia | | lia].
    cbv beta iota zeta.
    rewrite (firstn_all2 bs) by (unfold zlen in Hzb; lia).
    destruct (zlen (acc ++ bs) <? len) eqn:Elt.
    + (* more to read: the loop again *)
      apply Z.ltb_lt in Elt.
      eapply implM_evt.
      { eapply gavg_more with (A := A) (inp := inp) (n := n) (got := got) (len := len) (r := Zpos p) (j := j)
          (s0r := s0r) (rar := ra);
          first [exact FR2 | exact MI2 | lia]. }
      intros ms3 (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & -> & FR3 & MU3 & WM3
                  & MI3).
      rewrite <- Ezl. rewrite <- Ezl in FR3.
      apply (IH (acc ++ bs) s' m3 j jl); [| lia | apply Forall_app; split; [exact Hacr| exact Hbr] | exact Hfc2].
      eapply (pag_inv_store (acc ++ bs) s' m2 m3 j jl); first [exact Henv2 | exact Fr2' | exact Hrd2 | exact FRL2
                                                               | exact FR2 | exact FR3 | exact STK2 | exact GH2
                                                               | exact ZP2 | exact U2 | exact KP2 | exact MU3
                                                               | exact WM3 | exact MI3 | reflexivity | lia].
    + (* the last chunk: gz_avail returns 0 *)
      apply Z.ltb_ge in Elt. apply pag_gret.
      eapply evt_mono.
      { eapply gavg_done with (A := A) (lo := lo) (have := have) (nxt := nxt) (pos := pos) (mode := mode) (fd := fdv)
          (path := path) (size := size) (want := want) (inp := inp) (outp := outp) (direct := direct) (how := how)
          (start := start) (past := past) (level := level) (strategy := strategy) (reset := reset) (skip := skip)
          (seek := seek) (msg := msg) (pad1 := pad1) (ni := ni) (ti := ti) (no := no) (ao := ao)
          (to := to) (zp1 := p1) (zp2 := p2) (p0 := pad0_ag 0 pad0) (err := err) (n := n) (got := got) (len := len)
          (r := Zpos p) (j := j) (jl := jl);
          first [exact FRL2 | exact FR2 | exact STK2 | exact GH2 | exact ZP2 | exact MI2 | assumption | right; lia
                | lia]. }
      intros ms3 (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & m1 & m3 &
                  -> & MU1 & WM1 & MI1 & MU3 & WM3 & MI3 & STK3 & GH3 & ZP3).
      destruct (pag_after_store s' m2 m1 (acc ++ bs) Henv2s Fr2' KP2 U2 ltac:(lia) MU1 WM1 MI1)
        as (Henv1s & Fr1' & KPm & Um).
      left. exists (acc ++ bs), 0, 0, m1, m3, w0, w1, w2, e1, e2, e3, e4, e5, e6, e7, w3, w4, w5, w6, F2, fc2.
      split; [rewrite g1_again0; reflexivity|]. split; [reflexivity|]. split; [exact Hfc2|]. split; [left; reflexivity|].
      split; [lia|]. split; [left; split; [reflexivity| intros _; lia]|].
      split; [apply Forall_app; split; [exact Hacr| exact Hbr]|].
      split; [exact Henv1s|]. split; [exact Fr1'|]. split; [exact Hrd2|]. split; [exact KPm|].
      split; [exact Um|]. split; [exact MU3|]. split; [exact WM3|]. split; [exact MI3|]. split; [exact STK3|].
      split; [exact GH3|]. replace (n + zlen (acc ++ bs)) with (n + got + Zpos p) by lia.
      split; [exact ZP3| reflexivity].
Qed.
End Loop.

(* ------------------------------------------------------------------------- *)
(* The handle after the loop                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma own_rest_incl : forall g : G, g_size g <> 0 -> incl (own_rest g) (gz_allocs dblocks iblocks g).
Proof.
  intros g Hs x Hx. unfold own_rest in Hx. unfold gz_allocs, gz_owned.
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs).
  destruct Hx as [<-|Hx]; [left; reflexivity| right].
  apply in_app_or in Hx. destruct Hx as [Hx|Hx].
  - apply in_or_app. left. apply in_or_app. right. exact Hx.
  - apply in_or_app. right. exact Hx.
Qed.

(** What the handle owns besides [in] misses [in]. *)
Lemma pag_rest_disj : forall (g : G) p, g_size g <> 0 -> b_ptr (g_in g) = Some p ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => snd iv <= addr p \/ addr p + zlen (b_data (g_in g)) <= fst iv) (fp_of addr (own_rest g)).
Proof.
  intros g p Hs Ep H. unfold gz_fp, gz_allocs, gz_owned in H.
  replace (g_size g =? 0) with false in H by (symmetry; apply Z.eqb_neq; exact Hs).
  assert (Eb : buf_allocs (g_in g) = [(p, zlen (b_data (g_in g)))]) by (unfold buf_allocs; rewrite Ep; reflexivity).
  rewrite Eb in H. unfold own_rest.
  cbn [fp_of map app ivs_disjoint fst snd] in H |- *.
  destruct H as [H0 [H1 _]]. apply Forall_cons_iff in H0. destruct H0 as [H0 _]. cbn [fst snd] in H0.
  constructor; [cbn [fst snd]; lia|].
  eapply Forall_impl; [|exact H1]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. lia.
Qed.

(** 1.4: [own_tail] (what the handle owns past its state block) is owned, apart from the state block. *)
Lemma own_tail_owned : forall (g : G) pn, g_size g <> 0 -> In pn (own_tail g) -> In pn (gz_owned dblocks iblocks g).
Proof.
  intros g pn Hs Hpn. unfold gz_owned. rewrite (proj2 (Z.eqb_neq _ 0) Hs). unfold own_tail in Hpn.
  apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; apply in_or_app; right; exact Hpn|].
  apply in_or_app. right. exact Hpn.
Qed.

Lemma own_tail_sep : forall g : G, g_size g <> 0 -> ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g)) (fp_of addr (own_tail g)).
Proof.
  intros g Hs H. unfold gz_fp, gz_allocs, fp_of in H. cbn [map ivs_disjoint fst snd] in H. destruct H as [H _].
  rewrite Forall_forall in H |- *. intros iv Hiv. apply H.
  unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
  apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn))). exact (own_tail_owned g pn Hs Hpn).
Qed.

(** gz_avail's handle after the loop and the head / stream writes: [in] holds [D] (in memory at [m1]), the rest is
    as at [m] (kept through [m1]), the head and the stream head are [gfin]'s. *)
Lemma gfin_rel : forall (m m1 m' : mem) (g : G) ag e a D nxt inp outp start skip ni no ti to how eof past rst ao
                        pad0 pad1 p1 p2,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  g_mode g = GZ_READ -> g_size g <> 0 ->
  keeps usegs (rest_iv g) m m1 ->
  munch [(addr (g_self g), addr (g_self g) + 184)] m1 m' -> wmono usegs m1 m' ->
  u8arr usegs m1 inp (gz_bytes D) -> zlen D = zlen (b_data (g_in g)) -> 0 <= a <= zlen D ->
  rw_cells usegs m' (addr (g_self g))
    (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
             (g_size g) (g_want g) inp outp (g_direct g) how start e past
             (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
             (pad0_14 (gfin g ag e a D) pad0) pad1) ->
  rw_cells usegs m' (addr (g_self g) + 136) (zs_head inp a ti no ao to p1 p2) ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) (gfin g ag e a D).
Proof.
  intros m m1 m' g ag e a D nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hf Hmem Hz Hdisj Hrng Hm Hs KP MU WM U HD Ha Hhead Hzs.
  assert (MUh : munch (hz_iv addr g) m1 m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB in Hx.
    cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia| exact I]. }
  assert (Hself : In (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE) (rest_iv g)).
  { unfold rest_iv. left. reflexivity. }
  (* an owned array other than [in]: kept to [m1], then missed by the head writes *)
  assert (Hrest : forall p n bs, In (p, n) (own_tail g) -> In (p, n) (gz_owned dblocks iblocks g) ->
            n = Z.of_nat (length bs) -> u8arr usegs m (addr p) (gz_bytes bs) -> u8arr usegs m' (addr p) (gz_bytes bs)).
  { intros p n bs H1 H2 En U0.
    eapply u8arr_owned_hz with (segs := usegs) (addr := addr) (dblocks := dblocks) (iblocks := iblocks) (g := g)
      (m := m1) (n := n);
      [exact Hdisj| exact (in_fp addr (gz_owned dblocks iblocks g) (p, n) H2)| exact En| exact MUh| exact WM|].
    apply (GzCall.u8arr_agree usegs m m1 _ _ U0).
    eapply keeps_agree_iv; [exact KP| unfold rest_iv; right; exact (in_fp addr (own_tail g) (p, n) H1)
                           | cbn [fst snd]; lia|].
    unfold gz_bytes. rewrite length_map. cbn [fst snd]. lia. }
  assert (Efp : gz_fp addr dblocks iblocks (gfin g ag e a D) = gz_fp addr dblocks iblocks g).
  { unfold gz_fp. rewrite (gfin_allocs g ag e a D HD). reflexivity. }
  exists nxt, inp, outp, start, skip, inp, no, ti, to, how, e, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|]. split; [exact Hzs|].
  split; [exact (pag_fields_fin g ag e a D inp outp nxt start skip ni no how eof past rst ao Hf Hm)|].
  split.
  { destruct Hmem as (Hin & Hout & _ & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
    split; [|split; [|split; [|split]]].
    - intros _. change (u8arr usegs m' inp (gz_bytes D)). destruct (Hfi Hs) as (p & Ep & ->).
      eapply u8arr_owned_hz with (segs := usegs) (addr := addr) (dblocks := dblocks) (iblocks := iblocks) (g := g)
        (m := m1) (n := zlen (b_data (g_in g)));
        [exact Hdisj| | unfold zlen in HD |- *; lia| exact MUh| exact WM| exact U].
      apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_in g)))).
      apply in_owned_in; [exact Hs| exact Ep].
    - intros Hol. destruct (Hfo Hol) as (p & Ep & ->).
      apply (Hrest p (zlen (b_data (g_out g)))); [| | unfold zlen; reflexivity| exact (Hout Hol)].
      + unfold own_tail. apply in_or_app. left. unfold buf_allocs. rewrite Ep. left. reflexivity.
      + apply in_owned_out; [exact Hs| exact Ep].
    - intros _. change (0 <= 0 /\ 0 + a <= zlen D). lia.
    - apply (Hrest (fst (g_path g)) (zlen (snd (g_path g)) + 1));
        [| apply in_owned_path| rewrite <- zlen_app1; reflexivity| exact Hpath].
      unfold own_tail. apply in_or_app. right. left. reflexivity.
    - intros p bs Em. change (g_msg g = Some (p, bs)) in Em.
      apply (Hrest p (zlen bs + 1));
        [| apply (in_owned_msg dblocks iblocks g p bs Em)| rewrite <- zlen_app1; reflexivity| exact (Hmsg p bs Em)].
      unfold own_tail. apply in_or_app. right. right. apply in_or_app. left. rewrite Em. left. reflexivity. }
  split.
  { unfold gz_zstate in Hz |- *.
    change (s_z (g_strm (gfin g ag e a D))) with (s_z (g_strm g)).
    change (gz_live (gfin g ag e a D)) with (gz_live g).
    assert (Hz_sep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              Forall (fun iv => disjoint_from (hz_iv addr g) (fst iv) (snd iv - fst iv)) (fp_of addr l)).
    { intros l Hl. apply Forall_forall. intros iv Hiv. eapply owned_sep_hz; [exact Hdisj|].
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
      apply in_fp. apply in_owned_z. apply Hl. exact Hpn. }
    assert (Hz_keep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              keeps usegs ((addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
                           :: fp_of addr l) m m1).
    { intros l Hl. eapply keeps_sub; [exact KP|]. apply not_outside_sub. constructor.
      - exists (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE). split; [exact Hself|].
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      - apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        unfold rest_iv. right. apply in_fp. unfold own_tail. apply in_or_app. right. right. apply in_or_app. right.
        apply Hl. exact Hpn. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
    - destruct Hz as [j Hj]. exists j.
      eapply rw_cells_transport; [| exact MUh| exact WM|].
      + eapply pa_keeps_cells; [exact Hj| exact KP| exact Hself| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
        change (Z.of_nat (cells_size [CB 64 j])) with 64. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
      + unfold hz_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I].
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
      eapply zrd_frame; [eapply zrd_keeps; [exact Hd|] | exact MUh| exact WM| |].
      + apply Hz_keep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
      + unfold hz_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. split; [lia|exact I].
      + apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      eapply zri_frame; [eapply zri_keeps; [exact Hi|] | exact MUh| exact WM| |].
      + apply Hz_keep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
      + unfold hz_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. split; [lia|exact I].
      + apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn. }
  rewrite Efp. split; assumption.
Qed.

(** gz_decomp's form [gz_avail_stmtGd] (        (d)): the next_out / avail_out words, read off the stream head's
    cells, which every return keeps. *)
Lemma pa_bytes_unique : forall (m : mem) a bs bs',
  bytes_at usegs m a bs -> bytes_at usegs m a bs' -> length bs = length bs' -> bs = bs'.
Proof.
  intros m a bs bs' (_ & _ & H) (_ & _ & H') E. apply List.nth_error_ext. intros i.
  destruct (Nat.lt_ge_cases i (length bs)) as [Hi|Hi].
  - rewrite <- (H i Hi), <- (H' i ltac:(lia)). reflexivity.
  - rewrite (proj2 (nth_error_None bs i) Hi), (proj2 (nth_error_None bs' i) ltac:(lia)). reflexivity.
Qed.

Lemma pa_zs_out : forall (m : mem) Sa ni ai ti no ao to (q1 q2 : list byte),
  rw_cells usegs m Sa (zs_head ni ai ti no ao to q1 q2) -> rw_cells usegs m (Sa + 24) (zs_out_cells no ao).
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
  destruct Hw as (Ha & Hl & Hw3). change (Z.of_nat (cells_size (zs_out_cells no ao))) with 12.
  split; [lia|]. split; [lia|]. intros i Hi.
  replace (Sa + 24 + i) with (Sa + (24 + i)) by lia. apply Hw3. lia.
Qed.

Lemma pa_cells_eq : forall (m : mem) a cs cs',
  rw_cells usegs m a cs -> cells_wf cs' -> cells_bytes cs = cells_bytes cs' -> cells_size cs = cells_size cs' ->
  rw_cells usegs m a cs'.
Proof.
  intros m a cs cs' [[_ Hb] Hw] Hwf' Eb Es. split; [split; [exact Hwf'| rewrite <- Eb; exact Hb]|].
  rewrite <- Es. exact Hw.
Qed.

Theorem gz_avail_okGd :
  gz_avail_stmtGd usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_file.
Proof.
  unfold gz_avail_stmtGd, gz_contract, call_contract. intros g file no0 ao0 Hsz.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (([Hf Ha0] & Hmode & Her & Hrok) & Hcells0).
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  destruct (Her g eq_refl Hmode) as (Ehow & Ecopy & Egzip & Edir & Heof & Hsz0 & Hsrc & Hhave & Hsize & Hwant & Hfd
                                     & Herr & Hz0 & Hz1 & Hmok & Hout & Hinr & Hbuf).
  assert (Hsrc' : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off).
  { intros N. destruct (Hsrc N) as (off & E & _). exists off. exact E. }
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
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof Hgok as Hgok0.
  destruct Hgok as (_ & _ & _ & _ & Hfdr & Hszr & Hwr & _ & _ & _ & Heofr & _ & _ & _ & _ & _ & _ & Herrr & _).
  unfold in_int in *.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as Hfields0.
  destruct Hfields as (Hfin & Hfout & Hfnxt & Hfrd & Hfrst & Hfskip & Hfni & Hfcomp).
  destruct (Hfrd Hmode) as (Est & Ehw & Eef & Eps).
  assert (Hsp64 : lo <= bv_unsigned sp - 96) by lia.
  assert (HAal : addr (g_self g) mod 8 = 0).
  { pose proof (LALIGN _ _ _ _ _ _ _ Henv) as HL16. pose proof (Forall_inv HL16) as H16. cbn [fst] in H16.
    rewrite (Z.div_mod (addr (g_self g)) 16) by lia. rewrite H16, Z.add_0_r.
    replace (16 * (addr (g_self g) / 16)) with ((2 * (addr (g_self g) / 16)) * 8) by lia. apply Z.mod_mul. lia. }
  change (wz (gzio_pc_u FGz_avail)) with (wz GZ_AVAIL).
  assert (Hok3 : (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) \/ (g_err g <> Z_OK /\ g_err g <> Z_BUF_ERROR)).
  { destruct (Z.eq_dec (g_err g) Z_OK) as [E|E]; [left; left; exact E|].
    destruct (Z.eq_dec (g_err g) Z_BUF_ERROR) as [E'|E']; [left; right; exact E'| right; split; assumption]. }
  destruct Hok3 as [Eok | [N1 N2]].
  2: {
    (* a fatal error: -1 *)
    apply pa_model_fatal; [exact gret_mret| exact N1| exact N2|].
    eapply evt_mono.
    { eapply gav_fatal with (A := addr (g_self g)) (lo := lo) (eof := eof) (err := g_err g)
        (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
        (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
        (direct := g_direct g) (how := how) (start := start) (past := past) (level := g_level g)
        (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g) (msg := msg_addr addr g)
        (pad0 := pad0_14 g pad0) (pad1 := pad1);
        first [exact Hhead | exact STK | exact MI | exact N1 | exact N2 | exact HAal | lia]. }
    intros ms' Hret. unfold gav_ret in Hret.
    destruct Hret as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' &
                      -> & MU & WM & MI' & STK' & GH').
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    destruct (pag_ret_local c s m m' g (addr (g_self g)) sp tp lo (-1) Henv Hf0 Hsrc' Her Hrok Hmode (or_intror eq_refl)
                MU WM MI' ltac:(lia))
      as (He' & Hfr' & Hres').
    split; [exact He'|]. split; [exact Hfr'|]. split; [apply keeps_nil|]. split; [| split; [reflexivity| split; [intros _ E; cbn in E; discriminate E| split; [intros E; cbn in E; discriminate E| split; [repeat split|]]]]].
    2: { eapply (GzCall.rw_cells_agree usegs m m' _ _ Hcells0). intros x Hx. apply MU. cbn [outside].
         split; [|exact I]. change (Z.of_nat (cells_size (zs_out_cells no0 ao0))) with 12 in Hx.
         unfold GZ_OFF_STRM in Hx. lia. }
    unfold rd_posG. split; [exact Hres'|].
    split; [split; [reflexivity| split; [reflexivity| split; reflexivity]]|].
    unfold look_resG. cbn [fst snd]. split; [intros E; discriminate E| intros _; split; assumption]. }
  destruct Heof as [E0|E1].
  2: {
    (* at end of file already: 0 *)
    apply pa_model_eof; [exact gret_mret| exact Eok| lia|].
    eapply evt_mono.
    { eapply gav_eof with (A := addr (g_self g)) (lo := lo) (eof := eof) (err := g_err g)
        (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
        (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
        (direct := g_direct g) (how := how) (start := start) (past := past) (level := g_level g)
        (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g) (msg := msg_addr addr g)
        (pad0 := pad0_14 g pad0) (pad1 := pad1);
        first [exact Hhead | exact STK | exact MI | exact Eok | exact HAal | lia]. }
    intros ms' Hret. unfold gav_ret in Hret.
    destruct Hret as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' &
                      -> & MU & WM & MI' & STK' & GH').
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    destruct (pag_ret_local c s m m' g (addr (g_self g)) sp tp lo 0 Henv Hf0 Hsrc' Her Hrok Hmode (or_introl eq_refl)
                MU WM MI' ltac:(lia))
      as (He' & Hfr' & Hres').
    split; [exact He'|]. split; [exact Hfr'|]. split; [apply keeps_nil|]. split; [| split; [reflexivity| split; [intros H _; exact H| split; [intros _; split; [reflexivity| intros _; exact E1]| split; [repeat split|]]]]].
    2: { eapply (GzCall.rw_cells_agree usegs m m' _ _ Hcells0). intros x Hx. apply MU. cbn [outside].
         split; [|exact I]. change (Z.of_nat (cells_size (zs_out_cells no0 ao0))) with 12 in Hx.
         unfold GZ_OFF_STRM in Hx. lia. }
    unfold rd_posG. split; [exact Hres'|].
    split; [split; [reflexivity| split; [reflexivity| split; reflexivity]]|].
    unfold look_resG. cbn [fst snd]. split; [intros _; exact Hsz| intros E; discriminate E]. }
  (* the read path: the pending input to the front of [in], then gz_load's loop *)
  assert (Eeof0 : eof = 0) by lia. clear Eef. subst eof.
  (* lia case-splits every disjunction in the context: drop the ones this path does not use *)
  clear Ehow Ecopy Egzip Edir Herr Hz0 Hz1 Hhave Hsz0 Hfnxt Hfrst Hfskip Hfcomp Est Ehw Eps Hout Hbuf.
  pose proof Hgok0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hain0 & _ & _ & Hinl & _).
  assert (Hinl' : zlen (b_data (g_in g)) = g_size g).
  { rewrite (Hinl Hsz), Hmode, Z.eqb_refl. cbv iota. lia. }
  clear Hinl.
  assert (Hsz30 : 0 < g_size g < 2 ^ 30) by (destruct Hsize as [E|E]; [contradiction| lia]).
  destruct (Hfin Hsz) as (pin & Epin & Einp).
  pose proof Hmem as (Hmin & _).
  pose proof (Hmin Hsz) as Uin. clear Hmin.
  assert (Hin_o : In (inp, inp + g_size g) (fp_of addr (gz_owned dblocks iblocks g))).
  { rewrite Einp, <- Hinl'. apply (in_fp addr (gz_owned dblocks iblocks g) (pin, zlen (b_data (g_in g)))).
    apply in_owned_in; [exact Hsz| exact Epin]. }
  pose proof (in_gzfp_owned addr dblocks iblocks g _ Hin_o) as Hin_fp.
  pose proof (proj1 (Forall_forall _ _) Hbelow _ Hin_fp) as Hinlo. cbn [snd] in Hinlo.
  pose proof (proj1 (Forall_forall _ _) Hrng _ Hin_fp) as Hinrng. cbn [fst snd] in Hinrng.
  pose proof (owned_sep_hz addr dblocks iblocks g _ Hdisj Hin_o) as HinA.
  unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB in HinA. cbn [disjoint_from fst snd] in HinA.
  assert (Hoff : exists off, (s_ain (g_strm g) <> 0 -> s_src (g_strm g) = SrcIn off) /\ 0 <= off
                             /\ off + s_ain (g_strm g) <= g_size g).
  { destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [N0|N0].
    - exists 0. split; [intros C; contradiction| lia].
    - destruct (Hsrc N0) as (off & E & H1 & H2). exists off. split; [intros _; exact E| lia]. }
  destruct Hoff as (off & Eoff & Hoff0 & Hoffn).
  assert (Hni : 0 < s_ain (g_strm g) -> ni = inp + off /\ 0 <= off /\ off + s_ain (g_strm g) <= g_size g).
  { intros Hp. split; [|lia]. assert (N0 : s_ain (g_strm g) <> 0) by lia. specialize (Hfni N0).
    rewrite (Eoff N0) in Hfni. exact Hfni. }
  assert (Hdl : Z.of_nat (length (gz_bytes (b_data (g_in g)))) = g_size g).
  { unfold gz_bytes. rewrite length_map. exact Hinl'. }
  assert (Hnth : forall j, 0 <= j < s_ain (g_strm g) ->
            nth_error (gz_bytes (b_data (g_in g))) (Z.to_nat (off + j)) = nth_error (gz_bytes (in_avail g)) (Z.to_nat j)).
  { intros j Hj. assert (N0 : s_ain (g_strm g) <> 0) by lia. unfold in_avail. rewrite (Eoff N0).
    apply pag_nth_sub; lia. }
  (* the arithmetic the walk and the loop take, once *)
  assert (HA0 : 0 < addr (g_self g)) by lia.
  assert (Hn0 : 0 <= s_ain (g_strm g)) by lia.
  assert (Hnsz : s_ain (g_strm g) <= g_size g) by lia.
  assert (Hfd31 : 0 <= g_fd g < 2 ^ 31) by lia.
  assert (Hinp0 : 0 < inp) by lia.
  assert (HinA' : inp + g_size g <= addr (g_self g) \/ addr (g_self g) + 184 <= inp) by lia.
  assert (Hlostk : lo <= bv_unsigned sp - 96 - read_stack) by lia.
  assert (Hz0' : 0 <= zlen (@nil Z) <= g_size g - s_ain (g_strm g)) by (change (zlen (@nil Z)) with 0; lia).
  clear Hsize HinA.
  (* what read's error arm takes: gz_error's facts, the stacks of its two callees *)
  assert (Hloss : lo <= bv_unsigned sp - 96 - strerror_stack) by lia.
  assert (Hlosg : lo <= bv_unsigned sp - 96 - stack_of FGz_error) by lia.
  assert (Hinterr : in_int (g_err g)) by (unfold in_int; lia).
  pose proof (pag_g1_eq g) as HEg1.
  pose proof (own_err_perm g Hsz) as HOperm.
  pose proof (own_err_sep g Hsz Hdisj) as HOdisj.
  assert (Hin_err : In (inp, inp + g_size g) (fp_of addr (own_err g))).
  { rewrite Einp, <- Hinl'. exact (own_err_in g pin Epin). }
  (* (gz_ok with or without GzContracts r-next's 26th conjunct) *)
  pose proof Hgok0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpc & Hplt).
  assert (Hplen : zlen (snd (g_path g)) < 32) by (first [exact Hplt | exact (proj1 Hplt)]).
  clear Hplt.
  assert (Hpath0 : cstr usegs m (addr (fst (g_path g))) (snd (g_path g))).
  { pose proof Hmem as (_ & _ & _ & Hp & _). split; [exact (proj1 Hp)| exact Hpc]. }
  assert (Hmsgr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs Em.
    pose proof (proj1 (Forall_forall _ _) Hrng (addr p, addr p + (zlen bs + 1))
                  (in_gzfp_owned addr dblocks iblocks g _
                     (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs Em))))
      as H.
    cbn [fst snd] in H. unfold zlen in H. lia. }
  (* 1.4: the head's raw pad0 is 16 bytes; errno's cell, apart from the stack, the state block and [in] *)
  assert (Hp16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  destruct (law_errno_cell _ _ _ _ _ _ _ Henv) as ((ev & ER) & TP1 & TP2 & TPd).
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in TPd.
  assert (TP3 : bv_unsigned tp + -160 <= addr (g_self g) \/ addr (g_self g) + GZ_STATE_SIZE <= bv_unsigned tp + -164).
  { pose proof (proj1 (Forall_forall _ _) TPd _ (in_gzfp_self addr dblocks iblocks g)) as D. cbn [fst snd] in D. lia. }
  assert (TP4 : bv_unsigned tp + -160 <= inp \/ inp + g_size g <= bv_unsigned tp + -164).
  { pose proof (proj1 (Forall_forall _ _) TPd _ Hin_fp) as D. cbn [fst snd] in D. lia. }
  apply pag_model_main; [exact Eok| exact E0|].
  (* the machine to the loop head: the frame, the copy, again and errno cleared *)
  eapply implM_evt.
  { eapply gavg_entry with (A := addr (g_self g)) (lo := lo) (err := g_err g)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
      (direct := g_direct g) (how := how) (start := start) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g) (msg := msg_addr addr g)
      (pad1 := pad1) (ni := ni) (ti := ti) (no := no) (ao := ao) (to := to) (zp1 := p1) (zp2 := p2)
      (p0 := pad0_14 g pad0) (n := s_ain (g_strm g)) (off := off) (data := gz_bytes (b_data (g_in g)))
      (S := gz_bytes (in_avail g)).
    all: first [exact Hhead | exact Hzs | assumption | lia]. }
  intros ms1 (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & j & j4 & jl &
              D' & -> & FRL1 & FR1 & STK1 & GH1 & ZP1 & U1 & L1 & N1 & N2 & MU1 & WM1 & MI1).
  assert (Hspi : bv_unsigned (wz (bv_unsigned sp + -96)) = bv_unsigned sp - 96) by (rewrite unsigned_lit by lia; lia).
  assert (Hsp2 : bv_unsigned (wz (bv_unsigned sp - 96)) = bv_unsigned sp - 96) by (rewrite unsigned_lit by lia; lia).
  assert (Hspe : wz (bv_unsigned sp - 96) = wz (bv_unsigned sp + -96)) by (f_equal; lia).
  (* MU: gz_load's call of __errno_location (three instructions: a0 = tp - 164), then errno := 0 and got := 0 *)
  destruct (law_errno_ptr _ _ _ _ _ _ _ Henv) as [TP0 TPal].
  pose proof TP3 as TP3'. unfold GZ_STATE_SIZE in TP3'.
  assert (HP4 : (bv_unsigned tp + -164) mod 4 = 0).
  { rewrite <- (Z.mod_add (bv_unsigned tp + -164) 41 4) by lia.
    replace (bv_unsigned tp + -164 + 41 * 4) with (bv_unsigned tp) by lia. exact TPal. }
  assert (ER1 : rw_cells usegs m1 (bv_unsigned tp + -164) [C4 ev]).
  { eapply rw_cells_transport; [exact ER| exact MU1| exact WM1|]. cbn.
    split; [lia|]. split; [lia|]. split; [lia| exact I]. }
  change (wz GAV_ERRNO) with (wz GZL_ERRNO).
  eapply implM_evt; [eapply gzl_errno_loc; exact MI1|].
  intros ms1b ->.
  rewrite ret_pc_even by (unfold PC_GAV_ERRNO_RET; lia).
  eapply implM_evt.
  { eapply gavg_errno0 with (A := addr (g_self g)) (inp := inp) (n := s_ain (g_strm g))
      (len := g_size g - s_ain (g_strm g)) (P := bv_unsigned tp + -164) (ev := ev) (j := j) (j4 := j4)
      (s0r := s0) (rar := ra);
      first [exact FR1 | exact ER1 | exact MI1 | exact HP4 | assumption | lia]. }
  intros ms2 (m2 & -> & FR2 & ER2 & MU2 & WM2 & MI2).
  (* the in buffer after the copy is the model's [pag_g1 g] *)
  assert (Hial : zlen (in_avail g) = s_ain (g_strm g)).
  { apply (pag_in_avail_len g off); [exact Eoff| exact Hoff0| lia| lia]. }
  assert (ED : D' = gz_bytes (b_data (g_in (pag_g1 g)))).
  { rewrite pag_g1_in. apply (pag_d1 _ _ D' (s_ain (g_strm g))); [exact Hial| lia| exact L1| exact N1| exact N2]. }
  subst D'.
  assert (Hd1 : zlen (b_data (g_in (pag_g1 g))) = g_size g).
  { rewrite pag_g1_in. rewrite pag_lput_len by lia. exact Hinl'. }
  (* what the entry left at m1, carried over the errno / got stores (m1 to m2) *)
  assert (FRL2 := FRL1).
  eapply rw_cells_transport in FRL2; [| exact MU2 | exact WM2 | cbn; split; [lia| split; [lia| exact I]]].
  assert (STK2 := STK1).
  eapply stk_transport_disjoint in STK2; [| exact MU2 | exact WM2 | cbn; split; [lia| split; [lia| exact I]]].
  assert (GH2 := GH1). unfold gz_head in GH2.
  eapply rw_cells_transport in GH2; [| exact MU2 | exact WM2 | cbn; split; [lia| split; [lia| exact I]]].
  assert (ZP2 := ZP1). unfold zs_head in ZP2.
  eapply rw_cells_transport in ZP2; [| exact MU2 | exact WM2 | cbn; split; [lia| split; [lia| exact I]]].
  assert (U2 : u8arr usegs m2 inp (gz_bytes (b_data (g_in (pag_g1 g))))).
  { assert (LD : Z.of_nat (length (gz_bytes (b_data (g_in (pag_g1 g))))) = g_size g).
    { unfold gz_bytes. rewrite length_map. pose proof Hd1 as Hd1'. unfold zlen in Hd1'. exact Hd1'. }
    revert U1 LD. generalize (gz_bytes (b_data (g_in (pag_g1 g)))). intros DD U1 LD.
    eapply u8arr_transport; [exact U1| exact MU2| exact WM2|]. cbn. rewrite LD.
    split; [lia| split; [lia| exact I]]. }
  (* env and frame after the pushes, the copy and the again / errno / got stores (1.4: errno's write law) *)
  assert (MU12 : munch ((lo, bv_unsigned sp) :: (bv_unsigned tp + -164, bv_unsigned tp + -160)
                        :: fp_of addr (own (Some g))) m m2).
  { eapply munch_trans.
    - eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (Hx1 & Hx2 & Hx3).
      change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hx3.
      pose proof (outside_in _ _ _ _ Hx3 (in_gzfp_self addr dblocks iblocks g)) as HnA. unfold GZ_STATE_SIZE in HnA.
      split; [lia|]. split; [lia|]. split; [exact (outside_mem _ _ _ _ Hin_fp Hx3)| exact I].
    - eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (Hx1 & Hx2 & Hx3).
      split; [lia|]. split; [lia| exact I]. }
  destruct (law_errno c s m m2 (own (Some g)) sp (wz (bv_unsigned sp + -96)) tp lo Henv ltac:(rewrite Hspi; lia)
              MU12 (wmono_trans _ _ _ _ WM1 WM2) MI2
              (ex_intro (fun e => rw_cells usegs m2 (bv_unsigned tp + -164) [C4 e]) (wz 0) ER2))
    as [Henv1 Fr1].
  (* what the handle owns besides [in] *)
  assert (Hrest_fp : forall iv, In iv (fp_of addr (own_rest g)) -> In iv (gz_fp addr dblocks iblocks g)).
  { intros iv Hiv. unfold gz_fp, fp_of in Hiv |- *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
    apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn))). apply (own_rest_incl g Hsz). exact Hpn. }
  assert (Hrest_owned : Forall (fun iv => owned_in addr (own (Some g)) [iv]) (fp_of addr (own_rest g))).
  { apply Forall_forall. intros iv Hiv. constructor; [|constructor]. exists (fst iv), (snd iv). split; [|lia].
    change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g). destruct iv as [x y].
    exact (Hrest_fp _ Hiv). }
  assert (Hrest_disj : Forall (fun iv => snd iv <= inp \/ inp + g_size g <= fst iv) (fp_of addr (own_rest g))).
  { pose proof (pag_rest_disj g pin Hsz Epin Hdisj) as H. rewrite <- Einp, Hinl' in H. exact H. }
  assert (Hin_owned : owned_in addr (own (Some g)) [(inp, inp + g_size g)]).
  { constructor; [|constructor]. exists inp, (inp + g_size g). split; [|cbn [fst snd]; lia].
    change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g). exact Hin_fp. }
  (* 1.4: the loop keeps the head-less rest from gz_avail's entry on *)
  pose proof (own_tail_sep g Hsz Hdisj) as HTdisj.
  assert (KP0 : keeps usegs (rest_iv g) m m1).
  { eapply munch_keeps; [exact MU1| exact WM1|]. intros x Hx.
    destruct (not_outside_in _ _ Hx) as (a & b & Hab & Hx').
    unfold rest_iv in Hab. destruct Hab as [Eab|Hab].
    - injection Eab as Ea Eb. subst a b.
      pose proof (proj1 (Forall_forall _ _) Hrest_disj (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
                    ltac:(unfold own_rest; cbn [fp_of map fst snd]; left; reflexivity)) as D1. cbn [fst snd] in D1.
      cbn [outside]. unfold GZ_OFF_STRM, GZ_STATE_SIZE in *. repeat split; lia.
    - assert (Hab' : In (a, b) (fp_of addr (own_rest g))).
      { unfold fp_of in Hab |- *. apply in_map_iff in Hab. destruct Hab as (pn & E & Hpn). apply in_map_iff.
        exists pn. split; [exact E|]. unfold own_rest. right. exact Hpn. }
      pose proof (proj1 (Forall_forall _ _) Hrest_disj _ Hab') as D1. cbn [fst snd] in D1.
      pose proof (proj1 (Forall_forall _ _) Hbelow _ (Hrest_fp _ Hab')) as D2. cbn [fst snd] in D2.
      pose proof (proj1 (Forall_forall _ _) TPd _ (Hrest_fp _ Hab')) as D3. cbn [fst snd] in D3.
      pose proof (proj1 (Forall_forall _ _) HTdisj _ Hab) as D4. cbn [fst snd] in D4.
      cbn [outside]. unfold GZ_STATE_SIZE in *. repeat split; lia. }
  (* MU: and over the errno / got stores (m1 to m2) *)
  assert (KP12 : keeps usegs (rest_iv g) m1 m2).
  { eapply munch_keeps; [exact MU2| exact WM2|]. intros x Hx.
    destruct (not_outside_in _ _ Hx) as (a & b & Hab & Hx').
    unfold rest_iv in Hab. destruct Hab as [Eab|Hab].
    - injection Eab as Ea Eb. subst a b.
      cbn [outside]. unfold GZ_OFF_STRM, GZ_STATE_SIZE in *. repeat split; lia.
    - assert (Hab' : In (a, b) (fp_of addr (own_rest g))).
      { unfold fp_of in Hab |- *. apply in_map_iff in Hab. destruct Hab as (pn & E & Hpn). apply in_map_iff.
        exists pn. split; [exact E|]. unfold own_rest. right. exact Hpn. }
      pose proof (proj1 (Forall_forall _ _) Hbelow _ (Hrest_fp _ Hab')) as D2. cbn [fst snd] in D2.
      pose proof (proj1 (Forall_forall _ _) TPd _ (Hrest_fp _ Hab')) as D3. cbn [fst snd] in D3.
      cbn [outside]. repeat split; lia. }
  assert (KP02 : keeps usegs (rest_iv g) m m2) by (eapply keeps_trans; [exact KP0| exact KP12]).
  (* the loop *)
  eapply implM_mono.
  { eapply pag_loop with (g := g) (g1 := set_again 0 (pag_g1 g)) (c := c) (s0 := s) (m0 := m) (sp := sp) (tp := tp)
      (gp := gp) (ra := ra) (lo := lo) (s0r := s0) (s1r := s1) (s2r := s2) (s3r := s3) (s4r := s4) (s5 := s5)
      (A := addr (g_self g))
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fdv := g_fd g)
      (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
      (direct := g_direct g) (how := how) (start := start) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g) (err := g_err g)
      (msg := msg_addr addr g) (pad0r := pad0) (pad1 := pad1) (ni := ni) (ti := ti) (no := no) (ao := ao) (to := to)
      (p1 := p1) (p2 := p2) (n := s_ain (g_strm g)) (d1 := b_data (g_in (pag_g1 g))) (acc := []) (s := s) (m := m2) (j := j) (jl := jl).
    all: first [assumption | reflexivity | exact (pag_g1_fd g) | apply Forall_nil | (f_equal; exact HEg1)
               | (intros p; reflexivity) | idtac].
    all: lazymatch goal with
         | |- context [pag_inv] =>
             unfold pag_inv; rewrite lput_nil, Hspe;
             split; [exact Henv1|]; split; [exact Fr1|]; split; [exact (Hrok g eq_refl Hmode)|];
             split; [exact FRL2|]; split; [exact FR2|]; split; [exact STK2|]; split; [exact GH2|]; split; [exact ZP2|];
             split; [exact U2|]; split; [exact KP02| exact MI2]
         | |- _ => idtac
         end. }
  intros res s' ms' Hret. unfold pag_ret in Hret.
  destruct Hret as [Hret | Hret].
  2: {
    (* gz_avail returned -1 after a failed read: the handle gz_error made, with the bytes read before *)
    unfold pag_rerr in Hret.
    destruct Hret as (acc & ag & g' & m' & w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F' &
                      fc' & -> & -> & Hfc' & Hacc & Hacr & Hag & Her' & Hmok' & Henv' & Hfr' & Hrd' & KP' & U' & GH' &
                      Hmsg' & MI' & STK' & Hag00).
    assert (Hacc0 : 0 <= zlen acc) by (unfold zlen; lia).
    right. cbn [snd]. split; [reflexivity|]. apply evt_done.
    rewrite HEg1 in Her'.
    destruct Her' as (h' & e' & mg & -> & He' & Hh').
    rewrite pag_err_gerr.
    set (D := lput (b_data (g_in (pag_g1 g))) (s_ain (g_strm g)) acc) in *.
    assert (HD : zlen D = zlen (b_data (g_in g))).
    { unfold D. rewrite pag_lput_len by lia. rewrite Hd1, Hinl'. reflexivity. }
    unfold gz_post. exists w0, w1, w2, (wz (-1)), e1, e2, e3, e4, e5, e6, e7, w3, w4, w5, w6, F', fc', m'.
    split; [reflexivity|]. split; [exact Hfc'|].
    split.
    { cbv beta. cbn [fst].
      assert (STKt : stk usegs m' (bv_unsigned (wz (bv_unsigned sp - 96))) (bv_unsigned sp)).
      { rewrite Hsp2. eapply pa_stk_sub; [exact STK'| lia]. }
      assert (Henv3 : env c s' m' (owned dblocks iblocks (Some (gerr g ag h' e' mg D))) (wz (bv_unsigned sp - 96)) tp lo).
      { eapply Lperm; [| exact Henv']. exact (gerr_perm g ag h' e' mg D Hsz HD). }
      exact (Lpop c s' m' _ sp (wz (bv_unsigned sp - 96)) tp lo s m _ Henv3 Henv ltac:(rewrite Hsp2; lia) STKt). }
    split; [exact Hfr'|].
    split; [apply keeps_nil|]. split; [| split; [reflexivity| split; [intros _ E; cbn in E; discriminate E| split; [intros E; cbn in E; discriminate E| split; [repeat split|]]]]].
    2: { eapply (GzCall.rw_cells_agree usegs m m' _ _ Hcells0).
         eapply (GzCall.keeps_agree usegs (kept_err g) m m'); [exact KP'|]. intros x Hx Ho.
         unfold kept_err in Ho. cbn [outside] in Ho. destruct Ho as [Ho _]. apply Ho.
         change (Z.of_nat (cells_size (zs_out_cells no0 ao0))) with 12 in Hx.
         unfold GZ_OFF_STRM, GZ_STATE_SIZE in *. lia. }
    unfold rd_posG, rd_resG, rd_afterG. cbn [fst snd].
    split.
    { split; [rewrite pa_gzw_wz; reflexivity|].
      split; [right; reflexivity|]. split; [exact Hmode|].
      split; [|split].
      - split; [split; [reflexivity|]|].
        + apply (gerr_rel m m' g ag h' e' mg D nxt inp outp start skip ni no ti to how past rst ao pad0 pad1 p1 p2);
            first [exact Hfields0 | exact Hmem | exact Hz | exact Hdisj | exact Hrng | exact Hzs | exact Hmode
                   | exact Hsz | exact Hh' | exact Hsrc' | exact KP' | exact U' | exact HD | exact GH' | exact Hmsg'].
        + intros g0 E. injection E as <-. split; [|split; lia].
          apply gerr_ok; [exact Hgok0| exact Hag| exact He'| exact Hh'| exact HD].
      - intros g0 E. injection E as <-.
        apply gerr_er; [exact (Her g eq_refl)| exact Hmode| exact He'| exact Hh'| exact Hmok'| | exact Hag00].
        unfold D. apply pag_Forall_lput; [apply pag_g1_rng; [exact Hsrc'| exact Hinr]| exact Hacr].
      - intros g0 E _. injection E as <-. exact Hrd'. }
    split.
    - split; [reflexivity| split; [reflexivity| split; reflexivity]].
    - unfold look_resG. cbn [fst snd]. split; [intros E; discriminate E|].
      intros _. change (e' <> Z_OK /\ e' <> Z_BUF_ERROR).
      destruct He' as [-> | ->]; unfold Z_ERRNO, Z_MEM_ERROR, Z_OK, Z_BUF_ERROR; lia. }
  (* gz_avail returned 0: the handle is [gfin] of the bytes read *)
  unfold pag_rok in Hret.
  destruct Hret as (acc & ag & eofb & m_last & m' & w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 &
                    F' & fc' & -> & -> & Hfc' & Heofb & Hacc & Hfill & Hacr & Henv' & Hfr' & Hrd' & KP' & U' & MU' & WM' & MI' &
                    STK' & GH' & ZP' & Hag00).
  assert (Hacc0 : 0 <= zlen acc) by (unfold zlen; lia).
  assert (Hag0 : ag = 0 \/ ag = 1) by (destruct Hfill as [(H & _)|(H & _)]; [left|right]; exact H).
  left. cbn [snd]. split; [reflexivity|]. apply evt_done.
  rewrite (pag_fin_gfin g ag eofb acc E0 Heofb).
  assert (HD : zlen (lput (b_data (g_in (pag_g1 g))) (s_ain (g_strm g)) acc) = zlen (b_data (g_in g))).
  { rewrite pag_lput_len by lia. rewrite Hd1, Hinl'. reflexivity. }
  assert (Eown : owned dblocks iblocks
                   (Some (gfin g ag eofb (s_ain (g_strm g) + zlen acc)
                               (lput (b_data (g_in (pag_g1 g))) (s_ain (g_strm g)) acc)))
                 = own (Some g)).
  { cbn [owned]. apply gfin_allocs. exact HD. }
  unfold gz_post. exists w0, w1, w2, (wz 0), e1, e2, e3, e4, e5, e6, e7, w3, w4, w5, w6, F', fc', m'.
  split; [reflexivity|]. split; [exact Hfc'|].
  (* env: the head writes are the handle's own, the frames' are the free stack's (MU: [env] at gz_avail's sp) *)
  assert (MU3 : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m_last m').
  { eapply munch_weaken; [|exact MU']. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx1 Hx].
    split; [| exact I]. change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g)) as Hn. unfold GZ_STATE_SIZE in Hn. lia. }
  destruct (Lown c s' m_last m' _ sp tp lo Henv' MU3 WM' MI') as [Henv3 Hfr3].
  split.
  { cbv beta. cbn [fst]. rewrite Eown. exact Henv3. }
  (* frame: the push and the copy, the loop, the head writes *)
  split.
  { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' Hfr3). }
  split; [apply keeps_nil|]. split; [| split; [reflexivity| split; [intros H _; exact H| split; [intros _; split; [reflexivity| intros Ha0; cbn [fst gfin set_src set_ain set_inb set_eof set_again set_strm set_in g_eof g_strm s_ain] in Ha0 |- *; destruct Heofb as [Eb|Eb]; [exfalso; destruct Hfill as [(_ & Hf)|(_ & _ & Hf)]; [specialize (Hf Eb)|]; lia| exact Eb]]| split; [repeat split|]]]]].
  2: { (* the stream head's next_out / avail_out are the relation's [no] / [ao] in m and m', so the pre's two words *)
       pose proof (pa_zs_out _ _ _ _ _ _ _ _ _ _ ZP') as Zm'.
       pose proof (pa_zs_out _ _ _ _ _ _ _ _ _ _ Hzs) as Zm.
       assert (Eb : cells_bytes (zs_out_cells no ao) = cells_bytes (zs_out_cells no0 ao0)).
       { destruct Zm as [[_ B1] _]. destruct Hcells0 as [[_ B2] _].
         apply (pa_bytes_unique m _ _ _ B1 B2). rewrite !cells_bytes_length by (cbn; repeat split). reflexivity. }
       replace (addr (g_self g) + 136 + 24) with (addr (g_self g) + GZ_OFF_STRM + 24) in Zm' by reflexivity.
       exact (pa_cells_eq m' _ _ (zs_out_cells no0 ao0) Zm' ltac:(cbn; repeat split) Eb eq_refl). }
  (* the result: 0, the handle [gfin] *)
  unfold rd_posG, rd_resG, rd_afterG. cbn [fst snd].
  split.
  { split; [rewrite pa_gzw_wz; reflexivity|].
    split; [left; reflexivity|]. split; [exact Hmode|].
    split; [|split].
    - split; [split; [reflexivity|]|].
      + rewrite (pad0_ag_14 g pad0 ag Hp16) in GH'.
        apply (gfin_rel m m_last m' g ag eofb _ _ nxt inp outp start skip ni no ti to how 0 past rst ao pad0 pad1 p1 p2);
          [exact Hfields0| exact Hmem| exact Hz| exact Hdisj| exact Hrng| exact Hmode| exact Hsz| exact KP'| exact MU'
          | exact WM'| exact U'| exact HD| | exact GH'| exact ZP'].
        rewrite HD, Hinl'. lia.
      + intros g0 E. injection E as <-. split; [|split; lia].
        apply pag_ok_fin; [exact Hgok0| exact Hag0| lia| exact HD| unfold in_int; lia].
    - intros g0 E. injection E as <-. apply pag_er_fin; [exact (Her g eq_refl)| exact Hmode| exact Hsz| exact Heofb| lia| |
                                                          exact E0| exact Hag00].
      apply pag_Forall_lput; [apply pag_g1_rng; [exact Hsrc'| exact Hinr]| exact Hacr].
    - intros g0 E _. injection E as <-. exact Hrd'. }
  split.
  - split; [reflexivity| split; [reflexivity| split; reflexivity]].
  - unfold look_resG. cbn [fst snd]. split; [intros _; exact Hsz| intros E; discriminate E].
Qed.

(** [gz_avail_stmtG] from the d-form: the relation's stream head gives the two words. *)
Theorem gz_avail_okG :
  gz_avail_stmtG usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_file.
Proof.
  unfold gz_avail_stmtG, gz_contract, call_contract. intros g file Hsz.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  pose proof Hpre as ([[[Hfile Hrel] _] _] & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & _).
  pose proof (pa_zs_out _ _ _ _ _ _ _ _ _ _ Hzs) as Hc.
  assert (Hc' : rw_cells usegs m (file + GZ_OFF_STRM + 24) (zs_out_cells no ao)) by exact Hc.
  eapply implM_mono.
  { exact (gz_avail_okGd g file no ao Hsz ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6 F fc m c s lo Henv (conj Hpre Hc') Hlo Hsp Hfc). }
  intros r s' ms' Hp. unfold gz_post in Hp |- *.
  destruct Hp as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & q14 & q15 & q16 & q17 &
                  E1 & E2 & E3 & E4 & E5 & R1 & R2 & R3 & R4 & _).
  exists q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17.
  repeat (split; [eassumption|]). exact R4.
Qed.

End AvailG.
