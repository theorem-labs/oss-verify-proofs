(** * GzR.PReadG — gz_read's contract on a GZP of any content, plain image (HNE-3 R5;        , 2026-11-02; gzio row 1
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
    MgU copy at minigzip's UBSan image MU (       , H-ubsan U5 (a), 2026-11-04), over MgU.GzR.RRead / RReadG / RSkip
    / RLoad: gz_read's frame is 80 bytes with its local [n] at sp + 12 ([pg_inv_write], [pg_inv_fstore] move [env]
    across that cell's stores); gz_skip runs out of line under it ([skinv], [pg_skip]); gz_load runs out of line
    with [have = &n] ([ldinv], [pg_copy_loop], [pg_copy_err]); UBSan's checks need the state 8-aligned ([HAal],
    from [LALIGN]) and the errno cell 4-aligned ([ERRNO] is [errno_spec4]). Stack budgets: 112 + gz_fetch, 80 +
    gz_decomp, 128 + read / errno / strerror / gz_error.
    at alloc_forced_cfg; WIP)

    [MgU.GzR.GzReadContractsG.gz_read_stmtG] on gzio's image, from the segments of [GzR.RRead] and [GzR.RReadG], memcpy's
    machine contract ([MgU.P.F_memcpy.memcpy_spec]), gz_fetch's and gz_decomp's contracts ([GzReadContractsG]'s
    [gz_fetch_stmtG] / [gz_decomp_stmtGr]: section hypotheses, R4 and R3 prove them), and read's, __errno_location's,
    strerror's and gz_error's ([GzReadCallsG], [GzContracts.gz_error_stmt]). [GzR.PRead]'s proof for the empty file,
    carried to [er_rd] and [rd_file], with the arms a file of any content reaches: the copy loop's gz_fetch at any
    [how] when [n < 2 * size]; gz_load inlined, reading into the caller's buffer ([how = COPY], [n >= 2 * size]: a
    loop of reads); gz_decomp into the caller's buffer ([how = GZIP]); and both loops' end-of-file test with input
    pending.
    r2 (        20:1xZ): gz_decomp is        's [MgU.GzR.GzReadContractsGN.gz_decomp_stmtGrN] (the old gz_decomp_stmtGr is
    unprovable: the inflate N forms' G3), so the theorem is [MgU.GzR.GzReadContractsGNr.gz_read_stmtGN]: the caller's buffer
    outside the plain image ([rd_offimgN]), which gives gz_decomp's [buf_offimg] on every window of it. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws
  GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UErrno14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzP Require Import GzKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_memcpy.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzRFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLook.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RFetch.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PAvail.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PFetch.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContractsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadCallsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RAvail.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RAvailG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLoad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLoadE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RReadGW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require PDecompGS PFetchGS PFetchGR.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RSkip.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadCallsU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PAvailG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContractsGN.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContractsGNr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzComp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzCompU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require GzContractsRs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
(* BENCH EXPERIMENT x2 (       2026-11-13): the 1.3.1 text with its model, handle and relation lemmas (old lines
   276 - 772) cut out and the two kits imported: which later lemma fails first? *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import PReadGK.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PReadGK.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(* ------------------------------------------------------------------------- *)
(* Byte ranges                                                               *)
(* ------------------------------------------------------------------------- *)

Lemma pg_bytes_sub : forall (m : mem) a (l : list byte) off k,
  bytes_at usegs m a l -> 0 <= off -> 0 <= k -> off + k <= Z.of_nat (length l) ->
  bytes_at usegs m (a + off) (firstn (Z.to_nat k) (skipn (Z.to_nat off) l)).
Proof.
  intros m a l off k H Ho Hk Hl.
  rewrite <- (firstn_skipn (Z.to_nat off) l) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite length_firstn in H. replace (Z.of_nat (Nat.min (Z.to_nat off) (length l))) with off in H by lia.
  rewrite <- (firstn_skipn (Z.to_nat k) (skipn (Z.to_nat off) l)) in H. apply bytes_at_app in H. exact (proj1 H).
Qed.

Lemma pg_wr_at_split : forall (m : mem) a n k, wr_at usegs m a n -> 0 <= k <= n ->
  wr_at usegs m a k /\ wr_at usegs m (a + k) (n - k).
Proof.
  intros m a n k (H0 & H1 & H) Hk. split.
  - split; [lia|]. split; [lia|]. intros i Hi. apply H. lia.
  - split; [lia|]. split; [lia|]. intros i Hi. replace (a + k + i) with (a + (k + i)) by lia. apply H. lia.
Qed.

(** The first [k] bytes of an array as a cell for memcpy, and the rest. *)
Lemma pg_u8arr_split : forall (m : mem) a (l : list byte) k, u8arr usegs m a l -> 0 <= k <= Z.of_nat (length l) ->
  rw_cells usegs m a [CB (Z.to_nat k) (firstn (Z.to_nat k) l)] /\ u8arr usegs m (a + k) (skipn (Z.to_nat k) l).
Proof.
  intros m a l k [Hb Hw] Hk.
  rewrite <- (firstn_skipn (Z.to_nat k) l) in Hb. apply bytes_at_app in Hb. destruct Hb as [Hb1 Hb2].
  rewrite length_firstn in Hb2. replace (Z.of_nat (Nat.min (Z.to_nat k) (length l))) with k in Hb2 by lia.
  destruct (pg_wr_at_split m a _ k Hw Hk) as [Hw1 Hw2].
  split.
  - replace (Z.to_nat k) with (length (firstn (Z.to_nat k) l)) at 1 by (rewrite length_firstn; lia).
    apply rw_cells_of_u8arr. split; [exact Hb1|]. rewrite length_firstn. replace (Z.of_nat _) with k by lia.
    exact Hw1.
  - split; [exact Hb2|]. rewrite length_skipn. replace (Z.of_nat (length l - Z.to_nat k)) with (Z.of_nat (length l) - k)
      by lia. exact Hw2.
Qed.

Lemma pg_wr_at_app : forall (m : mem) a n1 n2, 0 <= n1 -> 0 <= n2 -> wr_at usegs m a n1 -> wr_at usegs m (a + n1) n2 ->
  wr_at usegs m a (n1 + n2).
Proof.
  intros m a n1 n2 H1 H2 (Ha & Hb & Hc) (Ha' & Hb' & Hc'). split; [lia|]. split; [lia|].
  intros i Hi. destruct (Z_lt_le_dec i n1) as [L|L]; [apply Hc; lia|].
  replace (a + i) with (a + n1 + (i - n1)) by lia. apply Hc'. lia.
Qed.

Lemma pg_u8arr_app : forall (m : mem) a (l1 l2 : list byte), u8arr usegs m a l1 ->
  u8arr usegs m (a + Z.of_nat (length l1)) l2 -> u8arr usegs m a (l1 ++ l2).
Proof.
  intros m a l1 l2 [B1 W1] [B2 W2]. split.
  - apply bytes_at_app. split; assumption.
  - rewrite length_app, Nat2Z.inj_add. apply pg_wr_at_app; [lia| lia| exact W1| exact W2].
Qed.

Lemma pg_u8arr_nil : forall (m : mem) a, 0 <= a <= 2 ^ 64 -> u8arr usegs m a [].
Proof.
  intros m a H. split; [apply bytes_at_nil; exact H|]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

Section ReadS.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Hypothesis Hs128 : 128 <= stack_of FGz_read.
(** MU: gz_fetch is called from gz_read's frame (sp - 80) and from gz_skip's under it (sp - 112). *)
Hypothesis Hsf : 112 + stack_of FGz_fetch <= stack_of FGz_read.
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
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_file s fd -> rd_file s' fd.
(** The stream's private half survives what keeps it ([GzContracts.zrd_keep_law], as [GzR.PAvailG]'s). *)
Hypothesis Hzrd : zrd_keep_law usegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law usegs addr zri iblocks.
(** A call keeps the caller's own memory ([GzEnvLaws.client_laws]): [client] survives the call's state change,
    the call writes none of it outside its client footprint, and that memory is not free stack. *)
Hypothesis CLAWS : client_laws env frame client.

Lemma pg_client_frame : forall c s s' m m' sp X E n, frame c s s' m m' sp X -> client c s sp E n -> client c s' sp E n.
Proof. exact (proj1 CLAWS). Qed.

Lemma pg_client_keep : forall c s s' m m' sp X E n (x : word), frame c s s' m m' sp X -> client c s sp E n ->
  E <= bv_unsigned x < E + n -> outside X (bv_unsigned x) -> m' x = m x.
Proof. exact (proj1 (proj2 CLAWS)). Qed.

Lemma pg_client_stack : forall c s m O sp tp lo E n, env c s m O sp tp lo -> client c s sp E n ->
  E + n <= lo \/ bv_unsigned sp <= E.
Proof. exact (proj2 (proj2 CLAWS)). Qed.
(** The caller's buffer stays the caller's below gz_read's frame ([GzEnvLaws.law_client_sp]), and so does each slice
    of it: gz_read's direct arms hand the rest of the buffer to read and to gz_decomp (NEW: no law states it yet). *)
Hypothesis CLSP : law_client_sp client.
Hypothesis CLSUB : forall c s sp E n E' n', client c s sp E n -> E <= E' -> 0 <= n' -> E' + n' <= E + n ->
  client c s sp E' n'.
(** The callees: gz_fetch and gz_decomp (R4, R3), read and its error arm (__errno_location, strerror, gz_error). *)
Hypothesis FETCHC :
  MgU.GzR.PFetchGS.gz_fetch_stmtG14 usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_file.
(** 1.4: gz_decomp's contract is [MgU.GzR.PDecompGS.gz_decomp_spec14]; gz_read's direct GZIP arm uses its
    user = true half ([MgU.GzR.PDecompG.gz_decomp_okG14_half true] proves it): x.have counts the bytes delivered
    after both results, and the handle's relation holds once the caller has stored x.have = 0. *)
Hypothesis DECOMPC :
  MgU.GzR.PDecompGS.gz_decomp_half14 usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
    iblocks env frame client rd_file true.
Hypothesis Hsd : 80 + stack_of FGz_decomp <= stack_of FGz_read.
Variables (read_stack strerror_stack : Z).
Hypothesis Hrs : 16 <= read_stack.
(** MU: read and its error arm run in gz_load, whose 64-byte frame (1.4) is under gz_read's (sp - 144). *)
Hypothesis Hsr : 144 + read_stack <= stack_of FGz_read.
Hypothesis Hss : 144 + strerror_stack <= stack_of FGz_read.
Hypothesis Hsg : 144 + stack_of FGz_error <= stack_of FGz_read.
Variable errno_at : St -> mem -> Z -> Prop.
Hypothesis READ : read_spec usegs gops read_stack addr env frame client rd_file errno_at.
(** MU: the errno cell nonnull and 4-aligned (UBSan's checks in gz_load); the state block 8-aligned (gz_read's,
    gz_skip's and gz_load's entry checks). *)
(** 1.4: errno's cell (GzU.UErrno14): it exists apart from the stack and the handle, writes to it keep [env], a
    contract's [errno_at] is its word, and its address is nonnull and 4-aligned (UBSan's checks in gz_load). *)
Hypothesis law_errno_cell : errno_cell_lawU addr env.
Hypothesis law_errno : errno_write_lawU addr env frame.
Hypothesis law_errno_at : errno_at_lawU env errno_at.
Hypothesis law_errno_ptr : errno_ptr_lawU env.
Hypothesis LALIGN : law_owned_align addr env.
Hypothesis STRERR : strerror_spec usegs gops strerror_stack env frame.
Hypothesis GZERR : gz_error_stmt usegs gops gzio_pc_u stack_of addr env frame.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
(** [GzR.PAvailG]'s read-error pieces, closed over this section's variables. *)
Local Notation own_err := (MgU.GzR.PAvailG.own_err dblocks iblocks).
Local Notation kept_err := (MgU.GzR.PAvailG.kept_err addr dblocks iblocks).
Local Notation gz_fp_rd := (MgU.GzR.PAvailG.gz_fp_rd addr dblocks iblocks).

Lemma pg_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pg_implM_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Lemma pg_implM_gunr : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM usegs (gunr gops (A:=A)) s Q ms.
Proof. intros A s Q ms. rewrite gunr_munr. apply implM_unr. Qed.

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

(* ------------------------------------------------------------------------- *)
(* The model                                                                 *)
(* ------------------------------------------------------------------------- *)

(** A copy or skip of [k] bytes out of [out]. *)
Definition pg_upd (g : G) (k : Z) : G :=
  set_pos (x_pos (g_x g) + k) (set_have (x_have (g_x g) - k) (set_xnext (x_next (g_x g) + k) g)).

(** gz_read's result from its loop's. *)

Lemma pg_lsub_len : forall (l : list Z) off k, 0 <= off -> 0 <= k -> off + k <= zlen l -> zlen (lsub l off k) = k.
Proof. intros l off k H1 H2 H3. unfold lsub, zlen in *. rewrite length_firstn, length_skipn. lia. Qed.

(** A pure callee's contract read as a machine fact ([MgU.GzR.PAvailG.pag_call_ret]). *)
Lemma pg_call_ret : forall {X} (a : X) s Q ms, implM usegs (gret gops a) s Q ms -> evt usegs (Q a s) ms.
Proof. intros X a s Q ms H. rewrite gret_mret in H. exact H. Qed.

(** gz_error's handle on a read handle whose [in] it keeps: [MgU.GzR.PAvailG.gerr] with [in]'s own bytes. *)
(** Bytes as model values and back. *)
Lemma pg_gzb_un : forall l : list byte, gz_bytes (map (fun b : byte => bv_unsigned b) l) = l.
Proof.
  intros l. unfold gz_bytes. rewrite map_map. rewrite <- (map_id l) at 2. apply map_ext. intros b.
  pose proof (bv_unsigned_in_range _ b) as R. unfold bv_modulus in R. cbn in R.
  apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with (2 ^ 8). apply Z.mod_small. lia.
Qed.

Lemma pg_un_range : forall l : list byte, Forall (fun c => 0 <= c < 256) (map (fun b : byte => bv_unsigned b) l).
Proof.
  intros l. apply Forall_forall. intros c Hc. apply in_map_iff in Hc. destruct Hc as (b & <- & _).
  pose proof (bv_unsigned_in_range _ b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

Lemma pg_lput0 : forall (w bs : list Z), lput w 0 bs = bs ++ skipn (length bs) w.
Proof. intros w bs. unfold lput. reflexivity. Qed.

Lemma pg_implM_of_evt : forall {A} (x : @M St A) s Q ms, evt usegs (fun ms' => implM usegs x s Q ms') ms ->
  implM usegs x s Q ms.
Proof. intros A x s Q ms H. eapply implM_evt; [exact H|]. intros ms' H'. exact H'. Qed.

Lemma pg_used0 : forall g : G, g_seek g = 0 -> gz_used g = x_pos (g_x g).
Proof. intros g H. unfold gz_used. rewrite H. cbn [Z.eqb]. lia. Qed.

Lemma pg_used_seek0 : forall g : G, 0 <= g_skip g -> gz_used (set_seek 0 g) <= gz_used g.
Proof. intros g H. unfold gz_used. cbn. destruct (g_seek g =? 0); lia. Qed.

Lemma pg_rd_same : forall (g g' : G) st, rd_okG rd_file (Some g) st -> g_fd g' = g_fd g -> g_mode g' = g_mode g ->
  rd_okG rd_file (Some g') st.
Proof.
  intros g g' st H Efd Em g1 E Hm1. injection E as <-. rewrite Efd. rewrite Em in Hm1. exact (H g eq_refl Hm1).
Qed.

(** A read handle's pending input is in [in] ([er_rd]). *)
Lemma pg_src : forall g : G, gz_erG (Some g) -> g_mode g = GZ_READ -> src_ok g.
Proof.
  intros g H Hm Ha. destruct (H g eq_refl Hm) as (_ & _ & _ & _ & _ & _ & H7 & _).
  destruct (H7 Ha) as (off & E & _). exists off. exact E.
Qed.

(** [MgU.GzR.PAvail.pa_gzf_away] for any pending input in [in]. *)
Lemma pg_gzf_away : forall (s : St) (m m' : mem) file (g : G) W,
  gzh s m file (Some g) -> src_ok g -> munch W m m' -> wmono usegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (gz_fp addr dblocks iblocks g) ->
  gzh s m' file (Some g).
Proof.
  intros s m m' file g W [[Hfile Hrel] Hok] Hs Hmu Hwm HW. split; [split; [exact Hfile|]| exact Hok].
  eapply (gz_rel_away_src usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame);
    [exact Hrel| exact Hfile| exact Hs| exact Hmu| exact Hwm| exact HW].
Qed.

Lemma pg_same_fd : forall g g' : G, same_posG g g' -> g_fd g' = g_fd g.
Proof. intros g g' (_ & _ & _ & E). exact E. Qed.

(** [MgU.GzR.PAvailG.kept_err] inside what a call keeps ([kept_err_sub] there, for any handle). *)
Lemma pg_kept_err_sub : forall (g : G) K (m m' : mem),
  (exists iv, In iv K /\ fst iv <= addr (g_self g) + GZ_OFF_STRM /\ addr (g_self g) + GZ_STATE_SIZE <= snd iv) ->
  (forall pn, In pn (buf_allocs (g_out g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: z_allocs dblocks iblocks g) ->
     In (addr (fst pn), addr (fst pn) + snd pn) K) ->
  keeps usegs K m m' -> keeps usegs (kept_err g) m m'.
Proof.
  intros g K m m' (iv & HK & H1 & H2) HT Hk. eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
  unfold MgU.GzR.PAvailG.kept_err. constructor.
  - exists iv. split; [exact HK|]. cbn [fst snd]. lia.
  - apply Forall_forall. intros jv Hjv. exists jv. split; [|lia].
    unfold fp_of in Hjv. apply in_map_iff in Hjv. destruct Hjv as (pn & <- & Hpn). exact (HT pn Hpn).
Qed.

(** [MgU.GzR.PAvailG.gerr_rel] (              's) with [eof] any value: the handle gz_error makes of a read
    handle, its [in] holding [D] and the rest kept. *)
Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g0 : G).
Variables (A Bf len0 : Z).
Hypothesis HenvE : env c sE mE (own (Some g0)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_read.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hlo0 : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis Hsp63 : bv_unsigned sp < 2 ^ 63.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis HA0 : 0 < A.
(** MU: the state block 8-aligned (owned, so 16-aligned: [LALIGN]). *)
Hypothesis HAal : A mod 8 = 0.
Hypothesis HBf : 0 < Bf.
Hypothesis HBf63 : Bf + len0 < 2 ^ 63.
Hypothesis Hlen0 : 0 < len0 < 2 ^ 31.
Hypothesis HBfs : Bf + len0 <= lo \/ bv_unsigned sp <= Bf.
Hypothesis HBimg : rd_offimgN Bf len0.

Local Notation Q := (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo
                       [(Bf, Bf + len0)] [] (fun r : G * list Z => own (Some (fst r)))
                       (fun r s' m' a0' => a0' = wz (zlen (snd r))
                          /\ rd_afterG usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file A
                               (Some (fst r)) s' m'
                          /\ bytes_at usegs m' Bf (gz_bytes (snd r))
                          /\ g_mode (fst r) = GZ_READ /\ gz_used (fst r) <= gz_used g0 + len0 /\ zlen (snd r) <= len0
                          /\ rd_arrG usegs m' Bf len0 /\ g_fd (fst r) = g_fd g0
                          /\ x_pos (g_x g0) <= x_pos (g_x (fst r)))).
Hypothesis HB : gz_used g0 + len0 <= POS_MAX.

Lemma pg_sp' : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp - 80.
Proof. rewrite unsigned_lit; lia. Qed.

Lemma pg_sp_mod : bv_unsigned (wz (bv_unsigned sp + -80)) mod 16 = 0.
Proof.
  rewrite pg_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 80) 5 16) by lia.
  replace (bv_unsigned sp - 80 + 5 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

(** At gz_read's loops and calls: what the gz layer owns at the frame's sp, the client framed since the
    entry, the frame, the handle, the caller's buffer its own. *)
Definition pg_inv (st : St) (m : mem) (g : G) : Prop :=
  env c st m (own (Some g)) (wz (bv_unsigned sp + -80)) tp lo /\ frame c sE st mE m sp [(Bf, Bf + len0)]
  /\ grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 /\ gzh st m A (Some g) /\ gz_erG (Some g)
  /\ g_mode g = GZ_READ /\ rd_okG rd_file (Some g) st /\ client c st sp Bf len0.

Lemma pg_stk : forall st m g, pg_inv st m g -> stk usegs m lo (bv_unsigned sp + -80) /\ mem_inv usegs m.
Proof.
  intros st m g (Henv & _). laws. split.
  - pose proof (Lstk _ _ _ _ _ _ _ Henv) as S. rewrite pg_sp' in S.
    replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) in S by lia. exact S.
  - exact (Lmi _ _ _ _ _ _ _ Henv).
Qed.

(** [env] at gz_read's entry sp (its frame is stack again). *)
Lemma pg_env_sp : forall st m g, pg_inv st m g -> env c st m (own (Some g)) sp tp lo.
Proof.
  intros st m g Hinv. destruct (pg_stk st m g Hinv) as [STK _]. destruct Hinv as (Henv & _ & [j FR] & _). laws.
  pose proof (pf_frame_stk m lo (bv_unsigned sp) 80 _ STK FR eq_refl ltac:(lia)) as STKt.
  exact (Lpop c st m _ sp (wz (bv_unsigned sp + -80)) tp lo sE mE _ Henv HenvE ltac:(rewrite pg_sp'; lia)
           ltac:(rewrite pg_sp'; exact STKt)).
Qed.

(** What the handle owns misses the caller's buffer. *)
Lemma pg_sep : forall st m g, pg_inv st m g ->
  Forall (fun iv => Bf + len0 <= fst iv \/ snd iv <= Bf) (gz_fp addr dblocks iblocks g).
Proof.
  intros st m g Hinv. pose proof (pg_env_sp st m g Hinv) as Hsp. destruct Hinv as (_ & _ & _ & _ & _ & _ & _ & Hcl).
  laws. exact (Lcsep _ _ _ _ _ _ _ _ _ Hsp Hcl).
Qed.

(** gz_fetch returned: the invariant for its handle, the caller's buffer untouched. *)
Lemma pg_fetch_ret : forall st st' m m' g g',
  pg_inv st m g -> frame c st st' m m' (wz (bv_unsigned sp + -80)) [] ->
  env c st' m' (own (Some g')) (wz (bv_unsigned sp + -80)) tp lo ->
  gzh st' m' A (Some g') -> gz_erG (Some g') -> g_mode g' = GZ_READ -> rd_okG rd_file (Some g') st' ->
  pg_inv st' m' g' /\ (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m' x = m x).
Proof.
  intros st st' m m' g g' (Henv & Hfr & [j FR] & _ & _ & _ & _ & Hcl) Hfr' Henv' Hgf' Her' Hm' Hrok'. laws.
  pose proof (Lmono c st st' m m' sp (wz (bv_unsigned sp + -80)) [] [] Hfr' ltac:(rewrite pg_sp'; lia) (fun x H => H))
    as Fr0.
  split; [|intros x Hx; exact (pg_client_keep c st st' m m' sp [] Bf len0 x Fr0 Hcl Hx I)].
  refine (conj Henv' (conj _ (conj _ (conj Hgf' (conj Her' (conj Hm' (conj Hrok' _))))))).
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st' m m' sp (wz (bv_unsigned sp + -80)) [] [(Bf, Bf + len0)] Hfr'
                                            ltac:(rewrite pg_sp'; lia) (fun x _ => I))).
  - exists j. eapply pa_rw_cells_eq; [exact FR|]. intros x Hx. eapply Labove; [exact Hfr'| rewrite pg_sp'; lia| exact I].
  - exact (pg_client_frame c st st' m m' sp [] Bf len0 Fr0 Hcl).
Qed.

(** gz_decomp returned from writing the caller's buffer at [Bo, Bo + n): the invariant for its handle, the buffer
    below [Bo] untouched. *)
Lemma pg_decomp_ret : forall st st' m m' g g' Bo n,
  pg_inv st m g -> frame c st st' m m' (wz (bv_unsigned sp + -80)) [(Bo, Bo + n)] ->
  Bf <= Bo -> Bo + n <= Bf + len0 -> 0 <= n ->
  env c st' m' (own (Some g')) (wz (bv_unsigned sp + -80)) tp lo ->
  gzh st' m' A (Some g') -> gz_erG (Some g') -> g_mode g' = GZ_READ -> rd_okG rd_file (Some g') st' ->
  pg_inv st' m' g' /\ (forall x : word, Bf <= bv_unsigned x < Bo -> m' x = m x).
Proof.
  intros st st' m m' g g' Bo n (Henv & Hfr & [j FR] & _ & _ & _ & _ & Hcl) Hfr' HB1 HB2 Hn Henv' Hgf' Her' Hm' Hrok'.
  laws.
  assert (Fr0 : frame c st st' m m' sp [(Bo, Bo + n)])
    by (eapply Lmono; [exact Hfr'| rewrite pg_sp'; lia| intros x H; exact H]).
  split; [|intros x Hx; apply (pg_client_keep c st st' m m' sp [(Bo, Bo + n)] Bf len0 x Fr0 Hcl); [lia|];
           cbn [outside]; split; [lia| exact I]].
  refine (conj Henv' (conj _ (conj _ (conj Hgf' (conj Her' (conj Hm' (conj Hrok' _))))))).
  - refine (Ltrans _ _ _ _ _ _ _ _ _ Hfr _).
    eapply Lmono; [exact Hfr'| rewrite pg_sp'; lia|]. intros x [Hx _]. cbn [outside]. split; [lia| exact I].
  - exists j. apply (pa_rw_cells_eq usegs m m' _ _ FR). intros x Hx. cbn in Hx.
    eapply Labove; [exact Hfr'| rewrite pg_sp'; lia|]. cbn [outside]. split; [| exact I].
    destruct HBfs as [HB3|HB3]; lia.
  - exact (pg_client_frame c st st' m m' sp _ Bf len0 Fr0 Hcl).
Qed.

(** [pg_decomp_ret] without the handle (gz_decomp at [user = true] returned 0: its handle holds only once gz_read
    has stored x.have = 0): the frame, the saved registers, the caller's buffer, the bytes below [Bo]. *)
Lemma pg_decomp_ret0 : forall st st' m m' g Bo n,
  pg_inv st m g -> frame c st st' m m' (wz (bv_unsigned sp + -80)) [(Bo, Bo + n)] ->
  Bf <= Bo -> Bo + n <= Bf + len0 -> 0 <= n ->
  frame c sE st' mE m' sp [(Bf, Bf + len0)] /\ grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6
  /\ client c st' sp Bf len0 /\ (forall x : word, Bf <= bv_unsigned x < Bo -> m' x = m x).
Proof.
  intros st st' m m' g Bo n (Henv & Hfr & [j FR] & _ & _ & _ & _ & Hcl) Hfr' HB1 HB2 Hn.
  laws.
  assert (Fr0 : frame c st st' m m' sp [(Bo, Bo + n)])
    by (eapply Lmono; [exact Hfr'| rewrite pg_sp'; lia| intros x H; exact H]).
  split; [|split; [|split]].
  - refine (Ltrans _ _ _ _ _ _ _ _ _ Hfr _).
    eapply Lmono; [exact Hfr'| rewrite pg_sp'; lia|]. intros x [Hx _]. cbn [outside]. split; [lia| exact I].
  - exists j. apply (pa_rw_cells_eq usegs m m' _ _ FR). intros x Hx. cbn in Hx.
    eapply Labove; [exact Hfr'| rewrite pg_sp'; lia|]. cbn [outside]. split; [| exact I].
    destruct HBfs as [HB3|HB3]; lia.
  - exact (pg_client_frame c st st' m m' sp _ Bf len0 Fr0 Hcl).
  - intros x Hx; apply (pg_client_keep c st st' m m' sp [(Bo, Bo + n)] Bf len0 x Fr0 Hcl); [lia|].
    cbn [outside]. split; [lia| exact I].
Qed.

(** A write inside the caller's buffer: [env] and the client framed. *)
Lemma pg_cpy_env : forall st m m' g E n, pg_inv st m g -> munch [(E, E + n)] m m' -> wmono usegs m m' ->
  mem_inv usegs m' -> Bf <= E -> E + n <= Bf + len0 ->
  env c st m' (own (Some g)) (wz (bv_unsigned sp + -80)) tp lo /\ frame c sE st mE m' sp [(Bf, Bf + len0)].
Proof.
  intros st m m' g E n Hinv MU WM MI H1 H2. pose proof (pg_env_sp st m g Hinv) as Hsp.
  destruct Hinv as (_ & Hfr & _ & _ & _ & _ & _ & Hcl). laws.
  assert (MU' : munch [(Bf, Bf + len0)] m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [lia| exact I]. }
  destruct (Lcw c st m m' _ sp tp lo Bf len0 Hsp Hcl MU' WM MI) as [Henv1 Hfr1].
  split.
  - eapply Lpush; [exact Henv1| rewrite pg_sp'; lia| apply munch_refl| apply wmono_refl| exact MI].
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1).
Qed.

Lemma pg_munch_head : forall m m' g, A = addr (g_self g) -> munch [(A, A + 184)] m m' ->
  forall o, munch ((lo, o) :: fp_of addr (own (Some g))) m m'.
Proof.
  intros m m' g Hfile MU o. eapply munch_weaken; [|exact MU]. intros x Hx.
  cbn [outside fp_of map owned gz_allocs fst snd] in Hx |- *. destruct Hx as [_ [Hx _]]. rewrite <- Hfile in Hx.
  split; [unfold GZ_STATE_SIZE in Hx; lia| exact I].
Qed.

(** A head write between calls: the invariant for the new handle. *)
Lemma pg_inv_head : forall st m m' g g', pg_inv st m g -> munch [(A, A + 184)] m m' -> wmono usegs m m' ->
  mem_inv usegs m' -> grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 ->
  gzh st m' A (Some g') -> gz_erG (Some g') -> g_mode g' = GZ_READ -> rd_okG rd_file (Some g') st ->
  own (Some g') = own (Some g) -> pg_inv st m' g'.
Proof.
  intros st m m' g g' (Henv & Hfr & _ & Hgf & _ & _ & _ & Hcl) MU WM MI FR Hgf' Her' Hm' Hrok' Eo. laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ _ tp lo Henv (pg_munch_head m m' g Hfile MU _) WM MI) as [Henv1 Hfr1].
  refine (conj _ (conj _ (conj FR (conj Hgf' (conj Her' (conj Hm' (conj Hrok' Hcl))))))).
  - rewrite Eo. exact Henv1.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp (wz (bv_unsigned sp + -80)) [] [(Bf, Bf + len0)] Hfr1
                                            ltac:(rewrite pg_sp'; lia) (fun x _ => I))).
Qed.

(** [pg_inv_head] after [pg_decomp_ret0] (no handle before the write): the invariant for the handle it leaves. *)
Lemma pg_inv_after0 : forall st m m' g g',
  env c st m (own (Some g)) (wz (bv_unsigned sp + -80)) tp lo -> frame c sE st mE m sp [(Bf, Bf + len0)] ->
  client c st sp Bf len0 -> A = addr (g_self g) ->
  munch [(A, A + 184)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 ->
  gzh st m' A (Some g') -> gz_erG (Some g') -> g_mode g' = GZ_READ -> rd_okG rd_file (Some g') st ->
  own (Some g') = own (Some g) -> pg_inv st m' g'.
Proof.
  intros st m m' g g' Henv Hfr Hcl Hfile MU WM MI FR Hgf' Her' Hm' Hrok' Eo. laws.
  destruct (Lown c st m m' _ _ tp lo Henv (pg_munch_head m m' g Hfile MU _) WM MI) as [Henv1 Hfr1].
  refine (conj _ (conj _ (conj FR (conj Hgf' (conj Her' (conj Hm' (conj Hrok' Hcl))))))).
  - rewrite Eo. exact Henv1.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp (wz (bv_unsigned sp + -80)) [] [(Bf, Bf + len0)] Hfr1
                                            ltac:(rewrite pg_sp'; lia) (fun x _ => I))).
Qed.

Lemma pg_munch_hz : forall m m' g, A = addr (g_self g) -> munch [(A, A + GZ_OFF_STRM + ZSTREAM_PUB)] m m' ->
  forall o, munch ((lo, o) :: fp_of addr (own (Some g))) m m'.
Proof.
  intros m m' g Hfile MU o. eapply munch_weaken; [|exact MU]. intros x Hx.
  cbn [outside fp_of map owned gz_allocs fst snd] in Hx |- *. destruct Hx as [_ [Hx _]]. rewrite <- Hfile in Hx.
  split; [unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB in *; lia| exact I].
Qed.

(** [pg_inv_head] for writes in the head and the z_stream's public part. *)
Lemma pg_inv_hz : forall st m m' g g', pg_inv st m g -> munch [(A, A + GZ_OFF_STRM + ZSTREAM_PUB)] m m' ->
  wmono usegs m m' -> mem_inv usegs m' -> grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 ->
  gzh st m' A (Some g') -> gz_erG (Some g') -> g_mode g' = GZ_READ -> rd_okG rd_file (Some g') st ->
  own (Some g') = own (Some g) -> pg_inv st m' g'.
Proof.
  intros st m m' g g' (Henv & Hfr & _ & Hgf & _ & _ & _ & Hcl) MU WM MI FR Hgf' Her' Hm' Hrok' Eo. laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ _ tp lo Henv (pg_munch_hz m m' g Hfile MU _) WM MI) as [Henv1 Hfr1].
  refine (conj _ (conj _ (conj FR (conj Hgf' (conj Her' (conj Hm' (conj Hrok' Hcl))))))).
  - rewrite Eo. exact Henv1.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp (wz (bv_unsigned sp + -80)) [] [(Bf, Bf + len0)] Hfr1
                                            ltac:(rewrite pg_sp'; lia) (fun x _ => I))).
Qed.

(** gz_read's return (after a head write or none): the contract's post. *)
Lemma pg_exit : forall st m m' g g' got (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pg_inv st m g -> munch [(A, A + 184)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  gzh st m' A (Some g') -> gz_erG (Some g') -> rd_okG rd_file (Some g') st -> own (Some g') = own (Some g) ->
  bytes_at usegs m' Bf (gz_bytes got) -> g_mode g' = GZ_READ -> gz_used g' <= gz_used g0 + len0 ->
  zlen got <= len0 -> rd_arrG usegs m' Bf len0 -> g_fd g' = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g') -> frm0 fc ->
  Q (g', got) st (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (zlen got)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)).
Proof.
  intros st m m' g g' got t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hinv MU WM MI Hgf' Her' Hrok' Eo Hb Hm' Hused
    Hgl Hall Hfd' Hp' Hfc.
  pose proof (pg_env_sp st m g Hinv) as Hsp. destruct Hinv as (_ & Hfr & _ & Hgf & _). laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ sp tp lo Hsp (pg_munch_head m m' g Hfile MU _) WM MI) as [Henv1 Hfr1].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [cbn [fst]; rewrite Eo; exact Henv1|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] [(Bf, Bf + len0)] Hfr1 ltac:(lia)
                                                  (fun x _ => I)))|].
  split; [apply keeps_nil|].
  cbn [fst snd]. split; [reflexivity|].
  split; [|split; [exact Hb| split; [exact Hm'| split; [exact Hused| split; [exact Hgl| split; [exact Hall| split; [exact Hfd'| exact Hp']]]]]]].
  unfold rd_afterG. exact (conj Hgf' (conj Her' Hrok')).
Qed.

(** The caller's buffer misses the state block. *)
Lemma pg_sepA : forall st m g, pg_inv st m g -> Bf + len0 <= A \/ A + GZ_STATE_SIZE <= Bf.
Proof.
  intros st m g Hinv. pose proof (pg_sep st m g Hinv) as Hsep. destruct Hinv as (_ & _ & _ & [[Hfile _] _] & _).
  rewrite Forall_forall in Hsep. pose proof (Hsep _ (in_gzfp_self addr dblocks iblocks g)) as D. cbn [fst snd] in D.
  rewrite <- Hfile in D. exact D.
Qed.

(** MU: writes in gz_read's [n] cell (sp - 68, above the frame's sp) and in the state's head or z_stream head, between
    calls: the invariant for the handle they leave ([env] popped to the entry sp, [law_own_write] there, pushed
    again). *)
Lemma pg_inv_write : forall st m m' g g',
  pg_inv st m g -> munch [(bv_unsigned sp - 68, bv_unsigned sp - 64); (A, A + 176)] m m' -> wmono usegs m m' ->
  mem_inv usegs m' -> grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 ->
  gzh st m' A (Some g') -> gz_erG (Some g') -> g_mode g' = GZ_READ -> rd_okG rd_file (Some g') st ->
  own (Some g') = own (Some g) -> pg_inv st m' g'.
Proof.
  intros st m m' g g' Hinv MU WM MI FR Hgf' Her' Hm' Hrok' Eo.
  pose proof (pg_env_sp st m g Hinv) as Hsp.
  destruct Hinv as (_ & Hfr & _ & Hgf & _ & _ & _ & Hcl). laws.
  destruct Hgf as [[Hfile _] _].
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx.
    cbn [outside fp_of map owned gz_allocs fst snd] in Hx |- *. destruct Hx as [Hx1 [Hx2 _]]. rewrite <- Hfile in Hx2.
    unfold GZ_STATE_SIZE in Hx2. split; [lia| split; [lia| exact I]]. }
  destruct (Lown c st m m' _ sp tp lo Hsp MU' WM MI) as [Henv1 Hfr1].
  refine (conj _ (conj _ (conj FR (conj Hgf' (conj Her' (conj Hm' (conj Hrok' Hcl))))))).
  - rewrite Eo. eapply Lpush; [exact Henv1| rewrite pg_sp'; lia| apply munch_refl| apply wmono_refl| exact MI].
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] [(Bf, Bf + len0)] Hfr1 ltac:(lia) (fun x _ => I))).
Qed.

(** MU: the [n] store alone. *)
Lemma pg_inv_fstore : forall st m m' g,
  pg_inv st m g -> munch [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 -> pg_inv st m' g.
Proof.
  intros st m m' g Hinv MU WM MI FR.
  pose proof (pg_env_sp st m g Hinv) as Hsp.
  pose proof Hinv as (_ & _ & _ & Hgf & Her & Hm & Hrok & _).
  pose proof (law_below _ _ _ _ _ _ _ Hsp) as Hbl.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbl.
  eapply pg_inv_write; [exact Hinv| | exact WM| exact MI| exact FR| | exact Her| exact Hm| exact Hrok| reflexivity].
  - eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I].
  - eapply pg_gzf_away; [exact Hgf| exact (pg_src g Her Hm)| exact MU| exact WM|].
    eapply Forall_impl; [|exact Hbl]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I].
Qed.

(** Bytes in [out]: [n] then [k = min(len, have)] stored, memcpy copies [k] of them to the caller's buffer. *)
Lemma pg_cpy : forall (P : machine_state -> Prop) (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pg_inv st m g -> x_have (g_x g) <> 0 -> zlen acc < len0 ->
  u8arr usegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc ->
  u8arr usegs m (Bf + zlen acc) rest ->
  (forall (m1 : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
     pg_inv st m1 g ->
     grd_framek m1 sp ra s0 s1 s2 s3 s4 s5 s6 (Z.min (len0 - zlen acc) (x_have (g_x g))) ->
     u8arr usegs m1 Bf
       (gz_bytes (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (len0 - zlen acc) (x_have (g_x g))))) ->
     u8arr usegs m1 (Bf + zlen acc + Z.min (len0 - zlen acc) (x_have (g_x g)))
       (skipn (Z.to_nat (Z.min (len0 - zlen acc) (x_have (g_x g)))) rest) ->
     P (MS (mkR (wz PC_GRD_MCPY) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (zlen acc))
                (wz (Bf + zlen acc)) a1 a2 a3 a4 a5 a6 a7 (wz (len0 - zlen acc)) (wz (Bf + zlen acc))
                (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (wz PC_GRD_MCPY) fc None m1 (seg_rom usegs))) ->
  evt usegs P
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (len0 - zlen acc)) (wz (Bf + zlen acc)) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs)).
Proof.
  intros P g st m acc rest ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hinv Hh Hacc Hb Hrl Hu K.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  pose proof (pg_sep st m g Hinv) as Hsep.
  pose proof (law_below _ _ _ _ _ _ _ (pg_env_sp st m g Hinv)) as Hbl.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbl.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & _ & _ & _ & Hhv & _). pose proof (pg_src g Her Hm) as Hsrc.
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & _ & _ & Ok6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                      Ok23 & _).
  specialize (Hhv Hh).
  assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
  pose proof Hfields as (_ & Fout & Fnxt & _).
  destruct (Fout Hol) as (po & Eout & Eoutp).
  pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
  pose proof Hmem as (_ & Hmout & _).
  pose proof (Hmout Hol) as Hob.
  pose proof (Ok23 Hol) as Hlo_out. rewrite Hm, Z.eqb_refl in Hlo_out.
  assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { change (In (addr po, addr po + zlen (b_data (g_out g)))
               ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
    right. apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Eout]. }
  rewrite Forall_forall in Hsep, Hrng, Hbl.
  pose proof (Hsep _ Hpo) as Dpo. pose proof (Hrng _ Hpo) as Rpo. pose proof (Hbl _ Hpo) as Lpo.
  cbn [fst snd] in Dpo, Rpo, Lpo.
  set (k := Z.min (len0 - zlen acc) (x_have (g_x g))) in *.
  assert (Ek : k = Z.min (len0 - zlen acc) (x_have (g_x g))) by reflexivity.
  destruct (pg_u8arr_split m (Bf + zlen acc) rest k Hu ltac:(lia)) as [Hdst Hrest].
  assert (Hsrcb : bytes_at usegs m nxt (gz_bytes (lsub (b_data (g_out g)) (x_next (g_x g)) k))).
  { rewrite Enxt. unfold lsub, gz_bytes. rewrite <- firstn_map, <- skipn_map.
    apply pg_bytes_sub; [exact (proj1 Hob)| lia| lia|]. rewrite length_map. unfold zlen in Hlo_out. lia. }
  assert (Hsl : length (gz_bytes (lsub (b_data (g_out g)) (x_next (g_x g)) k)) = Z.to_nat k).
  { unfold gz_bytes, lsub. rewrite length_map, length_firstn, length_skipn. unfold zlen in Hlo_out. lia. }
  (* n, then k, stored at sp + 12: to memcpy *)
  eapply evt_cut.
  { eapply grm_to_memcpy with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (got := zlen acc)
      (len := len0 - zlen acc) (buf := Bf + zlen acc);
      first [exact HAlo | exact (ex_intro _ j FR) | exact Hhead | exact MI | lia]. }
  intros ms1 (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m0 & -> & FRK0 & MU0 & WM0 & MI0).
  fold k in FRK0 |- *.
  pose proof (pg_inv_fstore st m m0 g Hinv MU0 WM0 MI0 (grd_framek_frame _ _ _ _ _ _ _ _ _ _ _ FRK0)) as Hinv0.
  assert (Hsrcb0 : bytes_at usegs m0 nxt (gz_bytes (lsub (b_data (g_out g)) (x_next (g_x g)) k))).
  { eapply bytes_at_transport; [exact Hsrcb| exact MU0|]. cbn [disjoint_from]. split; [|exact I].
    rewrite Hsl. lia. }
  assert (Hdst0 : rw_cells usegs m0 (Bf + zlen acc) [CB (Z.to_nat k) (firstn (Z.to_nat k) rest)]).
  { eapply rw_cells_transport; [exact Hdst| exact MU0| exact WM0|]. cbn [disjoint_from cells_size csize Nat.add].
    split; [|exact I]. lia. }
  assert (Hrest0 : u8arr usegs m0 (Bf + zlen acc + k) (skipn (Z.to_nat k) rest)).
  { eapply u8arr_transport; [exact Hrest| exact MU0| exact WM0|]. cbn [disjoint_from]. split; [|exact I].
    rewrite length_skipn. lia. }
  assert (Hb0 : u8arr usegs m0 Bf (gz_bytes acc)).
  { eapply u8arr_transport; [exact Hb| exact MU0| exact WM0|]. cbn [disjoint_from]. split; [|exact I].
    unfold gz_bytes. rewrite length_map. unfold zlen in *. lia. }
  clear Hsrcb Hdst Hrest Hb Hu.
  (* memcpy(buf, next, k) *)
  unfold GI_MEMCPY.
  eapply evt_cut.
  { eapply memcpy_spec with (src := gz_bytes (lsub (b_data (g_out g)) (x_next (g_x g)) k))
      (junk := firstn (Z.to_nat k) rest).
    - rewrite unsigned_lit by lia. exact Hsrcb0.
    - rewrite unsigned_lit by lia. exact Hsl.
    - rewrite !unsigned_lit by lia. exact Hdst0.
    - rewrite !unsigned_lit by lia. lia.
    - exact MI0. }
  intros ms2 (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m1 & -> & MU1 & WM1 & MI1 & Hc1 & _).
  rewrite ret_pc_even by (unfold PC_GRD_MCPY; lia).
  rewrite !unsigned_lit in MU1, Hc1 by lia.
  destruct (pg_cpy_env st m0 m1 g (Bf + zlen acc) k Hinv0 MU1 WM1 MI1 ltac:(lia) ltac:(lia)) as [Henv1 Hfr1].
  pose proof Hinv0 as (_ & _ & [j0 FR0] & Hgf00 & _).
  apply evt_done. apply K.
  - refine (conj Henv1 (conj Hfr1 (conj _ (conj _ (conj Her (conj Hm (conj Hrok Hcl))))))).
    + exists j0. eapply rw_cells_transport; [exact FR0| exact MU1| exact WM1|].
      cbn [disjoint_from cells_size csize Nat.add]. split; [destruct HBfs; lia| exact I].
    + eapply pg_gzf_away; [exact Hgf00| exact Hsrc| exact MU1| exact WM1|].
      apply Forall_forall. intros [x y] Hxy. pose proof (Hsep _ Hxy) as D. cbn [fst snd] in D |- *.
      cbn [disjoint_from]. split; [lia| exact I].
  - destruct FRK0 as [jk FRK0]. exists jk. eapply rw_cells_transport; [exact FRK0| exact MU1| exact WM1|].
    cbn [disjoint_from cells_size csize Nat.add]. split; [destruct HBfs; lia| exact I].
  - unfold gz_bytes. rewrite map_app. apply pg_u8arr_app.
    + eapply u8arr_transport; [exact Hb0| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [|exact I].
      unfold gz_bytes. rewrite length_map. unfold zlen in *. lia.
    + rewrite length_map. exact (u8arr_of_rw_cells usegs m1 _ _ _ Hc1).
  - eapply u8arr_transport; [exact Hrest0| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [lia| exact I].
Qed.

Lemma pg_zlen_app : forall (l1 l2 : list Z), zlen (l1 ++ l2) = zlen l1 + zlen l2.
Proof. intros l1 l2. unfold zlen. rewrite length_app. lia. Qed.

(** The copy loop's contract for fuel [n] ([pg_main]'s statement), which the direct arms continue with. *)
(** The MU kit's head rewrite at this file's parameters (the kit's section variables are explicit). *)
Local Notation pg_rel_hd :=
  (MgU.GzR.PReadGK.pr_rel_hd addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file zrd_frame zri_frame).

(** A write inside the state block is a write of the block (1.4: 184 bytes). *)
Lemma pg_munch_A : forall (m m' : mem) a b, A <= a -> b <= A + 184 -> munch [(a, b)] m m' -> munch [(A, A + 184)] m m'.
Proof.
  intros m m' a b Ha Hb MU. eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *.
  destruct Hx as [Hx _]. split; [lia| exact I].
Qed.

(** The handle's cells and relation inside the invariant (input may be pending in [in]); plain 1.4's pr_rel. *)
Lemma pg_rel : forall st m g, pg_inv st m g ->
  exists nxt inp outp skip ni no ti to rst ao pad0 pad1 p1 p2,
    rw_cells usegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                          (g_size g) (g_want g) inp outp (g_direct g) (g_how g) (g_start g) (g_eof g) (g_past g)
                          (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
                          (pad0_14 g pad0) pad1)
    /\ rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt (g_start g) skip ni no (g_how g) (g_eof g) (g_past g) rst ao
    /\ gz_mem usegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ A = addr (g_self g) /\ gz_ok g /\ 0 < A /\ A + GZ_STATE_SIZE < 2 ^ 63
    /\ (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) /\ skip = g_skip g.
Proof.
  intros st m g (_ & _ & _ & Hgz & Her & Hm & _).
  destruct Hgz as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as (Hgok & H0 & H1).
  destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & _ & _ & E7 & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _ & Hsk & _). destruct (Hfrd Hm) as (Est & Ehw & Eef & Eps).
  subst start how eof past.
  exists nxt, inp, outp, skip, ni, no, ti, to, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hf|]. split; [exact Hmem|]. split; [exact Hz|].
  split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|]. split; [exact Hgok|]. split; [exact H0|].
  split; [exact H1|].
  split; [intros N; destruct (E7 N) as (off & E & _); exists off; exact E|].
  exact Hsk.
Qed.

(** The exit with [lft] bytes left (1.4): past = 1 when bytes were still wanted at the end of the file, then the
    return with [got = zlen acc]. MU's register file: s1 = got, s2 = the length left, s3 = the next byte's place. *)
Lemma pg_exit_at : forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (lft : Z)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pg_inv st m g -> lft = len0 - zlen acc -> 0 <= lft ->
  u8arr usegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = lft -> u8arr usegs m (Bf + zlen acc) rest ->
  x_pos (g_x g) + lft <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) ->
  frm0 fc ->
  evt usegs (Q (pr_fin (g, acc, lft)) st)
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz lft) (wz (Bf + zlen acc)) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_EXIT) fc None m (seg_rom usegs)).
Proof.
  intros g st m acc rest lft ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    Hinv Elft Hl0 Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof (pg_sepA st m g Hinv) as DA.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0.
  destruct (pg_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA' & HA63 & Hsrc & Esk).
  pose proof (pg_src g Her Hm) as Hsok.
  pose proof Hgok as (_ & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & Ok11 & _).
  unfold in_int in Ok11.
  unfold pr_fin. cbn [fst snd].
  destruct (Z.eq_dec lft 0) as [L0|L0]; [|destruct (Z.eq_dec (g_eof g) 0) as [E0|E0]].
  - (* nothing left: no past *)
    replace (negb (lft =? 0) && negb (g_eof g =? 0)) with false by (rewrite L0; reflexivity). cbv iota.
    eapply evt_mono.
    { eapply grm_exit_nopast with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (len := lft)
        (got := zlen acc);
        first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & GH2).
    assert (MU2' : munch [(A, A + 184)] m m2) by (eapply munch_weaken; [|exact MU2]; intros x _; exact I).
    eapply (pg_exit st m m2 g g acc); [exact Hinv| exact MU2'| exact WM2| exact MI2| | exact Her| exact Hrok| reflexivity|
                                       | exact Hm| rewrite (pg_used0 g Hseek); lia| lia| | exact Hfd| exact Hp0| exact Hfc].
    + eapply pg_gzf_away; [exact Hgf0| exact Hsok| exact MU2| exact WM2|
                           apply Forall_forall; intros iv _; exact I].
    + eapply bytes_at_transport; [exact (proj1 Hb)| exact MU2| exact I].
    + exists (gz_bytes acc ++ rest).
      split; [unfold gz_bytes; rewrite length_app, length_map; unfold zlen in *; lia|].
      apply pg_u8arr_app.
      * eapply u8arr_transport; [exact Hb| exact MU2| exact WM2| exact I].
      * unfold gz_bytes. rewrite length_map. eapply u8arr_transport; [exact Hu| exact MU2| exact WM2| exact I].
  - (* not at the end: no past *)
    replace (negb (lft =? 0) && negb (g_eof g =? 0)) with false by (rewrite E0; destruct (lft =? 0); reflexivity).
    cbv iota.
    eapply evt_mono.
    { eapply grm_exit_nopast with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (len := lft)
        (got := zlen acc);
        first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & GH2).
    assert (MU2' : munch [(A, A + 184)] m m2) by (eapply munch_weaken; [|exact MU2]; intros x _; exact I).
    eapply (pg_exit st m m2 g g acc); [exact Hinv| exact MU2'| exact WM2| exact MI2| | exact Her| exact Hrok| reflexivity|
                                       | exact Hm| rewrite (pg_used0 g Hseek); lia| lia| | exact Hfd| exact Hp0| exact Hfc].
    + eapply pg_gzf_away; [exact Hgf0| exact Hsok| exact MU2| exact WM2|
                           apply Forall_forall; intros iv _; exact I].
    + eapply bytes_at_transport; [exact (proj1 Hb)| exact MU2| exact I].
    + exists (gz_bytes acc ++ rest).
      split; [unfold gz_bytes; rewrite length_app, length_map; unfold zlen in *; lia|].
      apply pg_u8arr_app.
      * eapply u8arr_transport; [exact Hb| exact MU2| exact WM2| exact I].
      * unfold gz_bytes. rewrite length_map. eapply u8arr_transport; [exact Hu| exact MU2| exact WM2| exact I].
  - (* bytes wanted at the end: past = 1 *)
    replace (negb (lft =? 0) && negb (g_eof g =? 0)) with true
      by (rewrite (proj2 (Z.eqb_neq _ _) L0), (proj2 (Z.eqb_neq _ _) E0); reflexivity).
    cbv iota.
    eapply evt_mono.
    { eapply grm_exit_past with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (len := lft)
        (got := zlen acc);
        first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & GH2).
    assert (MU2' : munch [(A, A + 184)] m m2) by (exact (pg_munch_A m m2 A (A + 136) ltac:(lia) ltac:(lia) MU2)).
    eapply (pg_exit st m m2 g (set_past 1 g) acc); [exact Hinv| exact MU2'| exact WM2| exact MI2| |
                                                   exact (pr_past_er g Her)|
                                                   exact (pg_rd_same g (set_past 1 g) st Hrok eq_refl eq_refl)| reflexivity|
                                                   | exact Hm| rewrite (pg_used0 (set_past 1 g) Hseek);
                                                   cbn [set_past g_x x_pos]; lia| lia| | exact Hfd| exact Hp0| exact Hfc].
    + refine (pg_rel_hd st m m2 g (set_past 1 g) A nxt nxt inp outp (g_start g) skip skip ni no no ti to (g_how g)
                (g_eof g) (g_eof g) (g_past g) 1 rst ao ao pad0 pad1 p1 p2 Hfile (pr_past_ok g Hgok) HA' HA63 Hfields
                Hmem Hz Hdisj Hrng Hsrc MU2' WM2 GH2 _
                (pr_past_fields addr g inp outp nxt (g_start g) skip ni no (g_how g) (g_eof g) (g_past g) rst ao
                   Hfields Hm)
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      change (s_ain (g_strm (set_past 1 g))) with (s_ain (g_strm g)).
      eapply rw_cells_transport; [exact Hzs| exact MU2| exact WM2|].
      cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia.
    + eapply bytes_at_transport; [exact (proj1 Hb)| exact MU2|]. cbn [disjoint_from]. split; [|exact I].
      unfold gz_bytes. rewrite length_map. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
    + exists (gz_bytes acc ++ rest).
      split; [unfold gz_bytes; rewrite length_app, length_map; unfold zlen in *; lia|].
      apply pg_u8arr_app.
      * eapply u8arr_transport; [exact Hb| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [|exact I].
        unfold gz_bytes. rewrite length_map. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
      * unfold gz_bytes. rewrite length_map. eapply u8arr_transport; [exact Hu| exact MU2| exact WM2|].
        cbn [disjoint_from]. split; [|exact I]. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
Qed.

(** The copy loop's statement at [n] steps of fuel ([pg_main] below proves it for every [n]); 1.4: the loop's result is
    the triple with the length left, the post is the kit's [pr_fin], and s1 / s2 hold got / the length left. *)
Definition pg_loopP (n : nat) : Prop :=
  forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pg_inv st m g -> zlen acc < len0 ->
  u8arr usegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr usegs m (Bf + zlen acc) rest ->
  x_pos (g_x g) + (len0 - zlen acc) <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 ->
  x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  implM usegs (gz_read_loop gops gfuel n g (len0 - zlen acc) acc) st (fun x s' ms' => evt usegs (Q (pr_fin x) s') ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (len0 - zlen acc)) (wz (Bf + zlen acc)) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs)).

(** The progress update (1.4: both direct arms end here): [zlen got] bytes delivered into the caller's buffer (a1) and
    a flag [r] in a0; x.pos += k, then the exit (all delivered, or the flag set) or the copy loop again. *)
Lemma pg_prog : forall n, pg_loopP n ->
  forall (gX : G) (st : St) (m : mem) (acc got : list Z) (rest : list byte) (r : Z)
    (ra' t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pg_inv st m gX -> (r = 0 \/ r = -1) -> zlen acc + zlen got <= len0 -> zlen acc < len0 ->
  u8arr usegs m Bf (gz_bytes (acc ++ got)) -> Z.of_nat (length rest) = len0 - zlen acc - zlen got ->
  u8arr usegs m (Bf + zlen acc + zlen got) rest ->
  x_pos (g_x gX) + (len0 - zlen acc) <= gz_used g0 + len0 -> g_seek gX = 0 -> g_fd gX = g_fd g0 ->
  x_pos (g_x g0) <= x_pos (g_x gX) -> frm0 fc ->
  (if (len0 - zlen acc - zlen got =? 0) || (r =? -1)
   then evt usegs (Q (pr_fin (set_pos (x_pos (g_x gX) + zlen got) gX, acc ++ got, len0 - zlen acc - zlen got)) st)
   else implM usegs (gz_read_loop gops gfuel n (set_pos (x_pos (g_x gX) + zlen got) gX) (len0 - zlen acc - zlen got)
                       (acc ++ got)) st (fun x s' ms' => evt usegs (Q (pr_fin x) s') ms'))
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (zlen acc)) (wz r) (wz (zlen got)) a2 a3 a4 a5
             a6 a7 (wz (len0 - zlen acc)) (wz (Bf + zlen acc)) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz PC_GRP) fc None m (seg_rom usegs)).
Proof.
  intros n KONT gX st m acc got rest r ra' t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    Hinv Hr Hk Hl Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia). assert (Hzg : 0 <= zlen got) by (unfold zlen; lia).
  pose proof (pg_sepA st m gX Hinv) as DA.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m gX Hinv) as [STK MI].
  destruct (pg_rel st m gX Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA' & HA63 & Hsrc & Esk).
  pose proof Hgok as (_ & _ & Ok3 & _). pose proof HB as HB'. unfold POS_MAX in Ok3, HB'.
  assert (Hgu : gz_used gX = x_pos (g_x gX)) by exact (pg_used0 gX Hseek).
  set (g' := set_pos (x_pos (g_x gX) + zlen got) gX).
  assert (Hgok' : gz_ok g') by (apply pr_pos_ok; [exact Hgok| unfold POS_MAX; lia]).
  assert (Hfin : forall m3, munch [(A, A + 136)] m m3 -> wmono usegs m m3 -> mem_inv usegs m3 ->
            grd_frame m3 sp ra s0 s1 s2 s3 s4 s5 s6 ->
            rw_cells usegs m3 A
              (gz_head (x_have (g_x gX)) nxt (x_pos (g_x gX) + zlen got) (g_mode gX) (g_fd gX) (addr (fst (g_path gX)))
                       (g_size gX) (g_want gX) inp outp (g_direct gX) (g_how gX) (g_start gX) (g_eof gX) (g_past gX)
                       (g_level gX) (g_strategy gX) rst skip (g_seek gX) (g_err gX) (msg_addr addr gX)
                       (pad0_14 gX pad0) pad1) ->
            pg_inv st m3 g' /\ u8arr usegs m3 Bf (gz_bytes (acc ++ got))
            /\ u8arr usegs m3 (Bf + zlen (acc ++ got)) rest).
  { intros m3 MU3 WM3 MI3 FR3 GH3.
    assert (MU3' : munch [(A, A + 184)] m m3) by (exact (pg_munch_A m m3 A (A + 136) ltac:(lia) ltac:(lia) MU3)).
    assert (Hgf3 : gzh st m3 A (Some g')).
    { refine (pg_rel_hd st m m3 gX g' A nxt nxt inp outp (g_start gX) skip skip ni no no ti to (g_how gX)
                (g_eof gX) (g_eof gX) (g_past gX) (g_past gX) rst ao ao pad0 pad1 p1 p2 Hfile
                Hgok' HA' HA63 Hfields Hmem Hz Hdisj Hrng Hsrc MU3' WM3 GH3 _
                (pr_pos_fields addr gX (x_pos (g_x gX) + zlen got) inp outp nxt (g_start gX) skip ni no (g_how gX)
                   (g_eof gX) (g_past gX) rst ao Hfields)
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      change (s_ain (g_strm g')) with (s_ain (g_strm gX)).
      eapply rw_cells_transport; [exact Hzs| exact MU3| exact WM3|].
      cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
    split; [exact (pg_inv_head st m m3 gX g' Hinv MU3' WM3 MI3 FR3 Hgf3 (pr_pos_er gX _ Her) Hm
                     (pg_rd_same gX g' st Hrok eq_refl eq_refl) eq_refl)|].
    split.
    - eapply u8arr_transport; [exact Hb| exact MU3| exact WM3|]. cbn [disjoint_from]. split; [|exact I].
      unfold gz_bytes. rewrite length_map, length_app. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
    - rewrite pg_zlen_app, Z.add_assoc. eapply u8arr_transport; [exact Hu| exact MU3| exact WM3|].
      cbn [disjoint_from]. split; [|exact I]. unfold GZ_STATE_SIZE in DA. lia. }
  (* the exit test after the update: [lft] left, [gt] delivered, the next byte's place [bf] *)
  assert (Hexit : forall lft gt bf m3 (ra3 y0 y1 y2 e0 e1 e2 e3 e4 e5 e6 e7 y3 y4 y5 y6 : word),
            lft = len0 - zlen acc - zlen got -> gt = zlen acc + zlen got -> bf = Bf + zlen acc + zlen got ->
            munch [(A, A + 136)] m m3 -> wmono usegs m m3 -> mem_inv usegs m3 ->
            grd_frame m3 sp ra s0 s1 s2 s3 s4 s5 s6 ->
            rw_cells usegs m3 A
              (gz_head (x_have (g_x gX)) nxt (x_pos (g_x gX) + zlen got) (g_mode gX) (g_fd gX) (addr (fst (g_path gX)))
                       (g_size gX) (g_want gX) inp outp (g_direct gX) (g_how gX) (g_start gX) (g_eof gX) (g_past gX)
                       (g_level gX) (g_strategy gX) rst skip (g_seek gX) (g_err gX) (msg_addr addr gX)
                       (pad0_14 gX pad0) pad1) ->
            evt usegs (Q (pr_fin (g', acc ++ got, len0 - zlen acc - zlen got)) st)
              (MS (mkR ra3 (wz (bv_unsigned sp + -80)) gp tp y0 y1 y2 (wz A) (wz gt) e0 e1 e2 e3 e4 e5 e6 e7
                       (wz lft) (wz bf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 y3 y4 y5 y6)
                  F (wz PC_GRD_EXIT) fc None m3 (seg_rom usegs))).
  { intros lft gt bf m3 ra3 y0 y1 y2 e0 e1 e2 e3 e4 e5 e6 e7 y3 y4 y5 y6 Elft Egt Ebf MU3 WM3 MI3 FR3 GH3.
    subst lft gt bf.
    destruct (Hfin m3 MU3 WM3 MI3 FR3 GH3) as (Hinv3 & Hb3 & Hu3).
    replace (Bf + zlen acc + zlen got) with (Bf + zlen (acc ++ got)) by (rewrite pg_zlen_app; lia).
    replace (zlen acc + zlen got) with (zlen (acc ++ got)) by (rewrite pg_zlen_app; lia).
    eapply (pg_exit_at g' st m3 (acc ++ got) rest (len0 - zlen acc - zlen got));
      [exact Hinv3| rewrite pg_zlen_app; lia| lia| exact Hb3| exact Hrl| exact Hu3| | exact Hseek| exact Hfd| |
       exact Hfc].
    - unfold g'. cbn [set_pos set_x g_x x_pos]. lia.
    - unfold g'. cbn [set_pos set_x g_x x_pos]. lia. }
  (* all delivered (any flag): to the exit test with nothing left *)
  assert (Hdone : len0 - zlen acc - zlen got = 0 -> forall a0 : word,
            evt usegs (Q (pr_fin (g', acc ++ got, len0 - zlen acc - zlen got)) st)
              (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (zlen acc)) a0 (wz (zlen got)) a2 a3
                       a4 a5 a6 a7 (wz (len0 - zlen acc)) (wz (Bf + zlen acc)) (wz (-1)) (wz 4294967295) (wz 1)
                       s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (wz PC_GRP) fc None m (seg_rom usegs))).
  { intros E0 a0.
    replace (wz (zlen got)) with (wz (len0 - zlen acc)) by (f_equal; lia).
    eapply evt_cut.
    { eapply grp_done with (A := A) (lo := lo) (have := x_have (g_x gX)) (nxt := nxt) (pos := x_pos (g_x gX))
        (len := len0 - zlen acc) (buf := Bf + zlen acc) (got := zlen acc);
        first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
    intros ms3 (ra3 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m3 &
                -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
    replace (x_pos (g_x gX) + (len0 - zlen acc)) with (x_pos (g_x gX) + zlen got) in GH3 by lia.
    eapply Hexit; [ | | | exact MU3| exact WM3| exact MI3| exact FR3| exact GH3]; lia. }
  destruct Hr as [-> | ->].
  - change (0 =? -1) with false. rewrite orb_false_r.
    destruct (Z.eqb_spec (len0 - zlen acc - zlen got) 0) as [E0|E0].
    + cbv beta iota. exact (Hdone E0 (wz 0)).
    + (* the copy loop again *)
      cbv beta iota.
      eapply implM_evt.
      { eapply grp_more with (A := A) (lo := lo) (have := x_have (g_x gX)) (nxt := nxt) (pos := x_pos (g_x gX))
          (len := len0 - zlen acc) (buf := Bf + zlen acc) (got := zlen acc) (k := zlen got);
          first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
      intros ms2 H2.
      destruct H2 as (ra2 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m2 &
                      -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
      destruct (Hfin m2 MU2 WM2 MI2 FR2 GH2) as (Hinv2 & Hb2 & Hu2).
      replace (len0 - zlen acc - zlen got) with (len0 - zlen (acc ++ got)) by (rewrite pg_zlen_app; lia).
      replace (Bf + zlen acc + zlen got) with (Bf + zlen (acc ++ got)) by (rewrite pg_zlen_app; lia).
      replace (zlen acc + zlen got) with (zlen (acc ++ got)) by (rewrite pg_zlen_app; lia).
      apply (KONT g' st m2 (acc ++ got) rest); [exact Hinv2| rewrite pg_zlen_app; lia| exact Hb2|
                                               rewrite pg_zlen_app; lia| exact Hu2| | exact Hseek| exact Hfd| |
                                               exact Hfc].
      * unfold g'. cbn [set_pos set_x g_x x_pos]. rewrite pg_zlen_app. lia.
      * unfold g'. cbn [set_pos set_x g_x x_pos]. lia.
  - change (-1 =? -1) with true. rewrite orb_true_r. cbv beta iota.
    destruct (Z.eq_dec (len0 - zlen acc - zlen got) 0) as [E0|E0].
    + exact (Hdone E0 (wz (-1))).
    + (* the flag set with bytes still wanted: to the exit test *)
      eapply evt_cut.
      { eapply grp_stop with (A := A) (lo := lo) (have := x_have (g_x gX)) (nxt := nxt) (pos := x_pos (g_x gX))
          (len := len0 - zlen acc) (buf := Bf + zlen acc) (got := zlen acc) (k := zlen got);
          first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
      intros ms3 (ra3 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m3 &
                  -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
      eapply Hexit; [ | | | exact MU3| exact WM3| exact MI3| exact FR3| exact GH3]; lia.
Qed.


(** The copy loop's arm with bytes in [out] (1.4): n and k stored, memcpy, have -= k and next += k, then the progress
    update with the flag (err = 0 ? 0 : -1): a deferred error stops the loop after this copy. *)
Lemma pg_arm_have : forall n, pg_loopP n ->
  forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pg_inv st m g -> zlen acc < len0 ->
  u8arr usegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr usegs m (Bf + zlen acc) rest ->
  x_pos (g_x g) + (len0 - zlen acc) <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 ->
  x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  x_have (g_x g) <> 0 ->
  implM usegs (gz_read_loop gops gfuel (S n) g (len0 - zlen acc) acc) st
    (fun x s' ms' => evt usegs (Q (pr_fin x) s') ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (len0 - zlen acc)) (wz (Bf + zlen acc)) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs)).
Proof.
  intros n KONT g st m acc rest ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    Hinv Hl Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc Hh.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  eapply pr_read_have; first [exact gret_mret | exact gbind_mbind | exact gunr_munr | idtac].
  1: lia.
  1: exact Hh.
  pose proof (pg_sepA st m g Hinv) as DA.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA' & HA63 & Hsrc & Esk).
  pose proof (pr_er_have g Her Hm Hh) as [Hn0 Hhv].
  pose proof Hgok as (Ok1 & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok18 & _ & _ & _ & _ &
                      Ok23 & _).
  unfold in_int in Ok18. unfold POS_MAX in Ok3.
  pose proof HB as HB'. unfold POS_MAX in HB'.
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
  pose proof (Ok23 Hol) as Hlo_out. rewrite Hm, Z.eqb_refl in Hlo_out.
  set (k := Z.min (len0 - zlen acc) (x_have (g_x g))) in *.
  assert (Ek : k = Z.min (len0 - zlen acc) (x_have (g_x g))) by reflexivity.
  assert (Hk1 : 0 < k <= x_have (g_x g)) by lia.
  assert (Hk2 : x_pos (g_x g) + k <= POS_MAX) by (unfold POS_MAX; lia).
  assert (Hlb : zlen (lsub (b_data (g_out g)) (x_next (g_x g)) k) = k) by (apply pg_lsub_len; lia).
  match goal with |- (if ?cc then evt usegs ?X ?ms0 else implM usegs ?Y ?s0 ?Z ?ms0) =>
    cut (evt usegs (fun ms' => if cc then X ms' else implM usegs Y s0 Z ms') ms0);
    [destruct cc; [exact (fun H => H)| intros H; apply pg_implM_of_evt; exact H]|] end.
  eapply pg_cpy; [exact Hinv| exact Hh| lia| exact Hb| exact Hrl| exact Hu|].
  intros m1 w0 w1 w2 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 Hinv1 FRK1 Hb1 Hu1. cbv beta.
  fold k in FRK1, Hb1, Hu1 |- *.
  pose proof Hinv1 as (Henv1 & Hfr1 & FR1 & Hgf1 & _).
  destruct (pg_stk st m1 g Hinv1) as [STK1 MI1].
  destruct (pg_rel st m1 g Hinv1) as (nxt1 & inp1 & outp1 & skip1 & ni1 & no1 & ti1 & to1 & rst1 & ao1 & q0 & q1 &
    r1 & r2 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1 & _).
  pose proof Hfields1 as (_ & Fout1 & Fnxt1 & _).
  destruct (Fout1 Hol) as (po1 & Eout1 & Eoutp1).
  pose proof (Fnxt1 Hol (fun _ => Hh)) as Enxt1.
  assert (Hpo1 : In (addr po1, addr po1 + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { change (In (addr po1, addr po1 + zlen (b_data (g_out g)))
               ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
    right. apply (in_fp addr _ (po1, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Eout1]. }
  pose proof Hrng1 as Hrng1'. rewrite Forall_forall in Hrng1'. pose proof (Hrng1' _ Hpo1) as Rpo1. cbn [fst snd] in Rpo1.
  (* the handle after the copy, once the head holds have - k, next + k and pos + k *)
  assert (Hgf2 : forall m2, munch [(A, A + 136)] m1 m2 -> wmono usegs m1 m2 ->
            rw_cells usegs m2 A
              (gz_head (x_have (g_x g) - k) (nxt1 + k) (x_pos (g_x g) + k) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                       (g_size g) (g_want g) inp1 outp1 (g_direct g) (g_how g) (g_start g) (g_eof g) (g_past g)
                       (g_level g) (g_strategy g) rst1 skip1 (g_seek g) (g_err g) (msg_addr addr g)
                       (pad0_14 g q0) q1) ->
            gzh st m2 A (Some (pr_upd g k))).
  { intros m2 MU2 WM2 GH2.
    assert (MU2' : munch [(A, A + 184)] m1 m2) by (exact (pg_munch_A m1 m2 A (A + 136) ltac:(lia) ltac:(lia) MU2)).
    refine (pg_rel_hd st m1 m2 g (pr_upd g k) A nxt1 (nxt1 + k) inp1 outp1 (g_start g) skip1 skip1 ni1 no1 no1 ti1 to1
              (g_how g) (g_eof g) (g_eof g) (g_past g) (g_past g) rst1 ao1 ao1 q0 q1 r1 r2 Hfile
              (pr_upd_ok g k Hgok Hhv Hk1 Hk2) HA' HA63 Hfields1 Hmem1 Hz1 Hdisj1 Hrng1 Hsrc MU2' WM2
              GH2 _ (pr_upd_fields addr g k inp1 outp1 nxt1 (g_start g) skip1 ni1 no1 (g_how g) (g_eof g) (g_past g) rst1
                       ao1 Hfields1 Hm Hk1)
              eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    change (s_ain (g_strm (pr_upd g k))) with (s_ain (g_strm g)).
    eapply rw_cells_transport; [exact Hzs1| exact MU2| exact WM2|].
    cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
  assert (Hfin : forall m3, munch [(A, A + 136)] m1 m3 -> wmono usegs m1 m3 -> mem_inv usegs m3 ->
            grd_frame m3 sp ra s0 s1 s2 s3 s4 s5 s6 ->
            rw_cells usegs m3 A
              (gz_head (x_have (g_x g) - k) (nxt1 + k) (x_pos (g_x g) + k) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                       (g_size g) (g_want g) inp1 outp1 (g_direct g) (g_how g) (g_start g) (g_eof g) (g_past g)
                       (g_level g) (g_strategy g) rst1 skip1 (g_seek g) (g_err g) (msg_addr addr g)
                       (pad0_14 g q0) q1) ->
            pg_inv st m3 (pr_upd g k)).
  { intros m3 MU3 WM3 MI3 FR3 GH3.
    exact (pg_inv_head st m1 m3 g (pr_upd g k) Hinv1 (pg_munch_A m1 m3 A (A + 136) ltac:(lia) ltac:(lia) MU3) WM3 MI3
             FR3 (Hgf2 m3 MU3 WM3 GH3) (pr_upd_er g k Her Hm Hk1) Hm
             (pg_rd_same g (pr_upd g k) st Hrok eq_refl eq_refl) eq_refl). }
  pose proof (pg_sepA st m1 g Hinv1) as DA1.
  assert (Hcond : forall m2, munch [(A, A + 136)] m1 m2 -> wmono usegs m1 m2 ->
            u8arr usegs m2 Bf (gz_bytes (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k))
            /\ u8arr usegs m2 (Bf + zlen (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k))
                 (skipn (Z.to_nat k) rest)).
  { intros m2 MU2 WM2. rewrite pg_zlen_app, Hlb. split.
    - eapply u8arr_transport; [exact Hb1| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [|exact I].
      unfold gz_bytes. rewrite length_map.
      pose proof (pg_zlen_app acc (lsub (b_data (g_out g)) (x_next (g_x g)) k)) as Ez.
      unfold zlen in Ez, Hlb, Hl, Hz0, Ek |- *. unfold GZ_STATE_SIZE in DA1. lia.
    - replace (Bf + (zlen acc + k)) with (Bf + zlen acc + k) by lia.
      eapply u8arr_transport; [exact Hu1| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [|exact I].
      rewrite length_skipn. unfold GZ_STATE_SIZE in DA1. lia. }
  (* the exit test after the update *)
  assert (Hexit : forall lft gt bf m3 (ra3 y0 y1 y2 e0 e1 e2 e3 e4 e5 e6 e7 y3 y4 y5 y6 : word),
            lft = len0 - zlen acc - k -> gt = zlen acc + k -> bf = Bf + zlen acc + k ->
            munch [(A, A + 136)] m1 m3 -> wmono usegs m1 m3 -> mem_inv usegs m3 ->
            grd_frame m3 sp ra s0 s1 s2 s3 s4 s5 s6 ->
            rw_cells usegs m3 A
              (gz_head (x_have (g_x g) - k) (nxt1 + k) (x_pos (g_x g) + k) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                       (g_size g) (g_want g) inp1 outp1 (g_direct g) (g_how g) (g_start g) (g_eof g) (g_past g)
                       (g_level g) (g_strategy g) rst1 skip1 (g_seek g) (g_err g) (msg_addr addr g)
                       (pad0_14 g q0) q1) ->
            evt usegs (Q (pr_fin (pr_upd g k, acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k,
                                  len0 - zlen acc - k)) st)
              (MS (mkR ra3 (wz (bv_unsigned sp + -80)) gp tp y0 y1 y2 (wz A) (wz gt) e0 e1 e2 e3 e4 e5 e6 e7
                       (wz lft) (wz bf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 y3 y4 y5 y6)
                  F (wz PC_GRD_EXIT) fc None m3 (seg_rom usegs))).
  { intros lft gt bf m3 ra3 y0 y1 y2 e0 e1 e2 e3 e4 e5 e6 e7 y3 y4 y5 y6 Elft Egt Ebf MU3 WM3 MI3 FR3 GH3.
    subst lft gt bf.
    pose proof (Hfin m3 MU3 WM3 MI3 FR3 GH3) as Hinv3.
    destruct (Hcond m3 MU3 WM3) as [Hb3 Hu3].
    assert (Eacc : zlen (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k) = zlen acc + k)
      by (rewrite pg_zlen_app, Hlb; reflexivity).
    replace (Bf + zlen acc + k) with (Bf + zlen (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k)) by lia.
    replace (zlen acc + k) with (zlen (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k)) by lia.
    eapply (pg_exit_at (pr_upd g k) st m3 (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k)
              (skipn (Z.to_nat k) rest) (len0 - zlen acc - k));
      [exact Hinv3| lia| lia| exact Hb3| rewrite length_skipn; lia| exact Hu3| | exact Hseek| exact Hfd| | exact Hfc].
    - unfold pr_upd. cbn [set_pos set_have set_xnext set_x g_x x_pos]. lia.
    - unfold pr_upd. cbn [set_pos set_have set_xnext set_x g_x x_pos]. lia. }
  destruct ((len0 - zlen acc - k =? 0) || negb (g_err g =? Z_OK)) eqn:Ec.
  - (* the last copy, or a deferred error: the exit *)
    assert (Hx : len0 - zlen acc - k = 0 \/ g_err g <> 0).
    { apply orb_true_iff in Ec. destruct Ec as [E|E]; [left; apply Z.eqb_eq; exact E|].
      right. apply negb_true_iff in E. apply Z.eqb_neq in E. exact E. }
    eapply evt_cut.
    { eapply grm_cpy with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt1) (len := len0 - zlen acc)
        (buf := Bf + zlen acc) (got := zlen acc) (k := k);
        first [exact HAlo | exact FRK1 | exact Hhead1 | exact MI1 | lia]. }
    intros ms2 (a2' & a3' & m2 & -> & FRK2 & GH2 & MU2 & WM2 & MI2).
    assert (STK2 : stk usegs m2 lo (bv_unsigned sp + -80)).
    { eapply stk_transport_disjoint; [exact STK1| exact MU2| exact WM2|].
      cbn [disjoint_from]. split; [lia| exact I]. }
    destruct (Z.eq_dec (len0 - zlen acc - k) 0) as [E0|E0].
    + replace (wz k) with (wz (len0 - zlen acc)) by (f_equal; lia).
      eapply evt_cut.
      { eapply grp_done with (A := A) (lo := lo) (have := x_have (g_x g) - k) (nxt := nxt1 + k)
          (pos := x_pos (g_x g)) (len := len0 - zlen acc) (buf := Bf + zlen acc) (got := zlen acc);
          first [exact HAlo | exact (grd_framek_frame _ _ _ _ _ _ _ _ _ _ _ FRK2) | exact STK2 | exact GH2 | exact MI2
                | lia]. }
      intros ms3 (ra3 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m3 &
                  -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
      replace (x_pos (g_x g) + (len0 - zlen acc)) with (x_pos (g_x g) + k) in GH3 by lia.
      eapply Hexit; [ | | | eapply munch_trans; [exact MU2| exact MU3] | eapply wmono_trans; [exact WM2| exact WM3]
                    | exact MI3| exact FR3| exact GH3]; lia.
    + replace (g_err g =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
      eapply evt_cut.
      { eapply grp_stop with (A := A) (lo := lo) (have := x_have (g_x g) - k) (nxt := nxt1 + k)
          (pos := x_pos (g_x g)) (len := len0 - zlen acc) (buf := Bf + zlen acc) (got := zlen acc) (k := k);
          first [exact HAlo | exact (grd_framek_frame _ _ _ _ _ _ _ _ _ _ _ FRK2) | exact STK2 | exact GH2 | exact MI2
                | lia]. }
      intros ms3 (ra3 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m3 &
                  -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
      eapply Hexit; [ | | | eapply munch_trans; [exact MU2| exact MU3] | eapply wmono_trans; [exact WM2| exact WM3]
                    | exact MI3| exact FR3| exact GH3]; lia.
  - (* a copy with bytes still wanted and no deferred error: the loop again *)
    apply orb_false_iff in Ec. destruct Ec as [Ec1 Ec2]. apply Z.eqb_neq in Ec1.
    apply negb_false_iff in Ec2. apply Z.eqb_eq in Ec2. unfold Z_OK in Ec2.
    eapply implM_evt.
    { eapply grm_cpy with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt1) (len := len0 - zlen acc)
        (buf := Bf + zlen acc) (got := zlen acc) (k := k);
        first [exact HAlo | exact FRK1 | exact Hhead1 | exact MI1 | lia]. }
    intros ms2 (a2' & a3' & m2 & -> & FRK2 & GH2 & MU2 & WM2 & MI2).
    assert (STK2 : stk usegs m2 lo (bv_unsigned sp + -80)).
    { eapply stk_transport_disjoint; [exact STK1| exact MU2| exact WM2|].
      cbn [disjoint_from]. split; [lia| exact I]. }
    replace (g_err g =? 0) with true by (symmetry; apply Z.eqb_eq; exact Ec2). cbv iota.
    eapply implM_evt.
    { eapply grp_more with (A := A) (lo := lo) (have := x_have (g_x g) - k) (nxt := nxt1 + k)
        (pos := x_pos (g_x g)) (len := len0 - zlen acc) (buf := Bf + zlen acc) (got := zlen acc) (k := k);
        first [exact HAlo | exact (grd_framek_frame _ _ _ _ _ _ _ _ _ _ _ FRK2) | exact STK2 | exact GH2 | exact MI2
              | lia]. }
    intros ms3 (ra3 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m3 &
                -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
    assert (MU13 : munch [(A, A + 136)] m1 m3) by (eapply munch_trans; [exact MU2| exact MU3]).
    assert (WM13 : wmono usegs m1 m3) by (eapply wmono_trans; [exact WM2| exact WM3]).
    pose proof (Hfin m3 MU13 WM13 MI3 FR3 GH3) as Hinv3.
    destruct (Hcond m3 MU13 WM13) as [Hb3 Hu3].
    assert (Eacc : zlen (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k) = zlen acc + k)
      by (rewrite pg_zlen_app, Hlb; reflexivity).
    replace (len0 - zlen acc - k) with (len0 - zlen (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k)) by lia.
    replace (Bf + zlen acc + k) with (Bf + zlen (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k)) by lia.
    replace (zlen acc + k) with (zlen (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k)) by lia.
    apply (KONT (pr_upd g k) st m3 (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k) (skipn (Z.to_nat k) rest));
      [exact Hinv3| lia| exact Hb3| rewrite length_skipn; lia| exact Hu3| | exact Hseek| exact Hfd| | exact Hfc].
    + unfold pr_upd. cbn [set_pos set_have set_xnext set_x g_x x_pos]. lia.
    + unfold pr_upd. cbn [set_pos set_have set_xnext set_x g_x x_pos]. lia.
Qed.

(** A call from gz_read's frame (sp - 96) that writes none of the caller's memory keeps its frame cells, the client
    and the caller's buffer bytes. *)
Lemma pg_call_frame : forall st st' m m',
  frame c st st' m m' (wz (bv_unsigned sp + -80)) [] ->
  (grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6)
  /\ frame c st st' m m' sp [(Bf, Bf + len0)]
  /\ (client c st sp Bf len0 -> client c st' sp Bf len0)
  /\ (client c st sp Bf len0 -> rd_arrG usegs m Bf len0 -> rd_arrG usegs m' Bf len0).
Proof.
  intros st st' m m' Hf. laws.
  assert (Hf0 : frame c st st' m m' sp []) by (eapply Lmono; [exact Hf| rewrite pg_sp'; lia| intros x H; exact H]).
  split; [|split; [|split]].
  - intros [j FR]. exists j. apply (pa_rw_cells_eq usegs m m' _ _ FR). intros x Hx.
    eapply Labove; [exact Hf| rewrite pg_sp'; cbn in Hx; lia| exact I].
  - eapply Lmono; [exact Hf| rewrite pg_sp'; lia| intros x _; exact I].
  - intros Hcl. exact (pg_client_frame c st st' m m' sp [] Bf len0 Hf0 Hcl).
  - intros Hcl (bs & Hl & U). exists bs. split; [exact Hl|]. apply (GzCall.u8arr_agree usegs m m' _ _ U).
    intros x Hx. exact (pg_client_keep c st st' m m' sp [] Bf len0 x Hf0 Hcl ltac:(lia) I).
Qed.

(* ------------------------------------------------------------------------- *)
(* MU, COPY: gz_load out of line, its frame under gz_read's                  *)
(* ------------------------------------------------------------------------- *)

(** gz_read's frame with [n] stored, split around the [n] cell and back. *)
Lemma grd_fk_split : forall m F j k (r6 r5 r4 r3 r2 r1 r0 rr : word),
  rw_cells usegs m F [CB 12 j; C4 k; C8 r6; C8 r5; C8 r4; C8 r3; C8 r2; C8 r1; C8 r0; C8 rr] ->
  rw_cells usegs m F [CB 12 j] /\ rw_cells usegs m (F + 12) [C4 k]
  /\ rw_cells usegs m (F + 16) [C8 r6; C8 r5; C8 r4; C8 r3; C8 r2; C8 r1; C8 r0; C8 rr].
Proof.
  intros m F j k r6 r5 r4 r3 r2 r1 r0 rr H.
  change [CB 12 j; C4 k; C8 r6; C8 r5; C8 r4; C8 r3; C8 r2; C8 r1; C8 r0; C8 rr]
    with ([CB 12 j] ++ [C4 k] ++ [C8 r6; C8 r5; C8 r4; C8 r3; C8 r2; C8 r1; C8 r0; C8 rr]) in H.
  apply gav_rw_cells_app_rs in H as [H1 H]. apply gav_rw_cells_app_rs in H as [H2 H3].
  change (Z.of_nat (cells_size [CB 12 j])) with 12 in H2, H3. change (Z.of_nat (cells_size [C4 k])) with 4 in H3.
  replace (F + 12 + 4) with (F + 16) in H3 by lia. split; [exact H1|]. split; [exact H2| exact H3].
Qed.

Lemma grd_fk_merge : forall m F j k (r6 r5 r4 r3 r2 r1 r0 rr : word),
  rw_cells usegs m F [CB 12 j] -> rw_cells usegs m (F + 12) [C4 k] ->
  rw_cells usegs m (F + 16) [C8 r6; C8 r5; C8 r4; C8 r3; C8 r2; C8 r1; C8 r0; C8 rr] ->
  rw_cells usegs m F [CB 12 j; C4 k; C8 r6; C8 r5; C8 r4; C8 r3; C8 r2; C8 r1; C8 r0; C8 rr].
Proof.
  intros m F j k r6 r5 r4 r3 r2 r1 r0 rr H1 H2 H3.
  change [CB 12 j; C4 k; C8 r6; C8 r5; C8 r4; C8 r3; C8 r2; C8 r1; C8 r0; C8 rr]
    with ([CB 12 j] ++ [C4 k] ++ [C8 r6; C8 r5; C8 r4; C8 r3; C8 r2; C8 r1; C8 r0; C8 rr]).
  apply (gav_rw_cells_app m F (F + 12)); [exact H1| | cbn; lia].
  apply (gav_rw_cells_app m (F + 12) (F + 16)); [exact H2| exact H3| cbn; lia].
Qed.

(** gz_error's handle on a read handle whose [in] it keeps: [MgU.GzR.PAvailG.gerr] with [in]'s own bytes and (1.4)
    [again] = 0, which a read handle has ([er_rd]'s last clause). *)
Lemma pg_gerr_id : forall (g : G) h e mg, g_again g = 0 ->
  gerr g 0 h e mg (b_data (g_in g)) = set_msg mg (set_err e (set_have h g)).
Proof.
  intros g h e mg Ha. unfold gerr. do 3 f_equal.
  destruct g. cbn in Ha |- *. subst.
  repeat match goal with |- context [b_data ?b] => is_var b; destruct b; cbn end.
  reflexivity.
Qed.

(** [MgU.GzR.PAvailG.gerr_rel] (1.4) with [eof] any value: the handle gz_error makes of a read handle, its [in]
    holding [D] and the rest kept. The proof is PAvailG's, word for word but for [eof] and this section's names of
    the keep laws ([Hzrd] / [Hzri]). *)
Lemma pg_gerr_rel : forall (m m' : mem) (g : G) ag h e mg D nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1
    p1 p2,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  rw_cells usegs m (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  g_mode g = GZ_READ -> g_size g <> 0 -> (h = 0 \/ h = x_have (g_x g)) ->
  (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  keeps usegs (kept_err g) m m' -> u8arr usegs m' inp (gz_bytes D) -> zlen D = zlen (b_data (g_in g)) ->
  rw_cells usegs m' (addr (g_self g)) (head_cells addr (gerr g ag h e mg D) nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall p bs, mg = Some (p, bs) ->
     u8arr usegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
               ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (own_err g))) ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) (gerr g ag h e mg D).
Proof.
  intros m m' g ag h e mg D nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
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
  exists nxt, (addr pi), (addr po), start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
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
      apply (Hzrd _ m m' _ d Hd). apply Hz_keep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      apply (Hzri m m' _ i Hi). apply Hz_keep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn. }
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

(** gz_load's frame under gz_read's (1.4: 64 bytes at sp - 144): 8 free bytes, then gz_read's s5 .. s1 (2^32 - 1, -1,
    buf, the length left, got), s0 = state and the return into gz_read. *)
Local Notation frlr jl acc := [CB 8 jl; C8 (wz 4294967295); C8 (wz (-1)); C8 (wz (Bf + zlen acc));
                                C8 (wz (len0 - zlen acc)); C8 (wz (zlen acc)); C8 (wz A); C8 (wz PC_GRC_RET)].
Local Notation grregs := [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma ld_sp' : bv_unsigned (wz (bv_unsigned sp + -144)) = bv_unsigned sp - 144.
Proof. rewrite unsigned_lit; lia. Qed.

Lemma ld_sp_mod : bv_unsigned (wz (bv_unsigned sp + -144)) mod 16 = 0.
Proof.
  rewrite ld_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 144) 9 16) by lia.
  replace (bv_unsigned sp - 144 + 9 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

(** gz_load's loop (MU, 1.4): its 64-byte frame under gz_read's, gz_read's [n] cell its [*have] = [h]. *)
Definition ldinv (acc : list Z) (h : Z) (st : St) (m : mem) (g : G) : Prop :=
  env c st m (own (Some g)) (wz (bv_unsigned sp + -144)) tp lo /\ frame c sE st mE m sp [(Bf, Bf + len0)]
  /\ (exists jl, rw_cells usegs m (bv_unsigned sp + -144) (frlr jl acc))
  /\ (exists j, rw_cells usegs m (bv_unsigned sp + -80) [CB 12 j])
  /\ rw_cells usegs m (bv_unsigned sp + -68) [C4 (wz h)]
  /\ rw_cells usegs m (bv_unsigned sp + -64) grregs
  /\ stk usegs m lo (bv_unsigned sp + -144)
  /\ gzh st m A (Some g) /\ gz_erG (Some g) /\ g_mode g = GZ_READ /\ rd_okG rd_file (Some g) st
  /\ client c st sp Bf len0.

(** The two frames are stack: [env] at gz_read's entry sp. *)
Lemma ld_env_sp : forall acc h st m g, ldinv acc h st m g -> env c st m (own (Some g)) sp tp lo.
Proof.
  intros acc h st m g (Henv & _ & [jl C1] & [j C2] & C3 & Q4 & ST & _). laws.
  pose proof (stk_release usegs m lo _ _ ST C1 ltac:(lia)) as ST1. cbn [cells_size csize Nat.add] in ST1.
  replace (bv_unsigned sp + -144 + Z.of_nat 64) with (bv_unsigned sp + -80) in ST1 by lia.
  pose proof (stk_release usegs m lo _ _ ST1 C2 ltac:(lia)) as ST2. cbn [cells_size csize Nat.add] in ST2.
  replace (bv_unsigned sp + -80 + Z.of_nat 12) with (bv_unsigned sp + -68) in ST2 by lia.
  pose proof (stk_release usegs m lo _ _ ST2 C3 ltac:(lia)) as ST3. cbn [cells_size csize Nat.add] in ST3.
  replace (bv_unsigned sp + -68 + Z.of_nat 4) with (bv_unsigned sp + -64) in ST3 by lia.
  pose proof (stk_release usegs m lo _ _ ST3 Q4 ltac:(lia)) as ST4. cbn [cells_size csize Nat.add] in ST4.
  replace (bv_unsigned sp + -64 + Z.of_nat 64) with (bv_unsigned sp) in ST4 by lia.
  eapply Lpop; [exact Henv| exact HenvE| rewrite ld_sp'; lia|]. rewrite ld_sp'. eapply pa_stk_sub; [exact ST4| lia].
Qed.

(** gz_load's [*have = got + r] (gz_read's [n] cell): [env] at the loop's sp and the rest kept. *)
Lemma ld_store_h : forall acc h h' st m m' g,
  ldinv acc h st m g -> munch [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m m' -> wmono usegs m m' ->
  mem_inv usegs m' -> rw_cells usegs m' (bv_unsigned sp + -68) [C4 (wz h')] -> ldinv acc h' st m' g.
Proof.
  intros acc h h' st m m' g Hld MU WM MI C3'.
  pose proof (ld_env_sp acc h st m g Hld) as Hsp.
  destruct Hld as (Henv & Hfr & [jl C1] & [j C2] & C3 & Q4 & ST & Hgf & Her & Hm & Hrok & Hcl). laws.
  pose proof (law_below _ _ _ _ _ _ _ Hsp) as Hbl.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbl.
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [lia| exact I]. }
  destruct (Lown c st m m' _ sp tp lo Hsp MU' WM MI) as [Henv1 Hfr1].
  refine (conj _ (conj _ (conj _ (conj _ (conj C3' (conj _ (conj _ (conj _ (conj Her (conj Hm (conj Hrok Hcl))))))))))).
  - eapply Lpush; [exact Henv1| rewrite ld_sp'; lia| apply munch_refl| apply wmono_refl| exact MI].
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] [(Bf, Bf + len0)] Hfr1 ltac:(lia) (fun x _ => I))).
  - exists jl. eapply rw_cells_transport; [exact C1| exact MU| exact WM|].
    cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I].
  - exists j. eapply rw_cells_transport; [exact C2| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add].
    split; [lia| exact I].
  - eapply rw_cells_transport; [exact Q4| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add].
    split; [lia| exact I].
  - eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. cbn. split; [lia| exact I].
  - eapply pg_gzf_away; [exact Hgf| exact (pg_src g Her Hm)| exact MU| exact WM|].
    eapply Forall_impl; [|exact Hbl]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I].
Qed.

(** gz_load returned (its frame popped), after writes in gz_read's [n] cell or the head: gz_read's invariant for the
    handle left, and its frame with [n = h']. *)
Lemma ld_ret : forall acc h h' st m m' g g',
  ldinv acc h st m g -> munch [(bv_unsigned sp - 68, bv_unsigned sp - 64); (A, A + 184)] m m' -> wmono usegs m m' ->
  mem_inv usegs m' -> rw_cells usegs m' (bv_unsigned sp + -68) [C4 (wz h')] ->
  gzh st m' A (Some g') -> gz_erG (Some g') -> g_mode g' = GZ_READ -> rd_okG rd_file (Some g') st ->
  own (Some g') = own (Some g) ->
  pg_inv st m' g' /\ grd_framek m' sp ra s0 s1 s2 s3 s4 s5 s6 h'.
Proof.
  intros acc h h' st m m' g g' Hld MU WM MI C3' Hgf' Her' Hm' Hrok' Eo.
  pose proof (ld_env_sp acc h st m g Hld) as Hsp.
  destruct Hld as (Henv & Hfr & [jl C1] & [j C2] & C3 & Q4 & ST & Hgf & Her & Hm & Hrok & Hcl). laws.
  destruct Hgf as [[Hfile _] _].
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx.
    cbn [outside fp_of map owned gz_allocs fst snd] in Hx |- *. destruct Hx as [Hx1 [Hx2 _]]. rewrite <- Hfile in Hx2.
    unfold GZ_STATE_SIZE in Hx2. split; [lia| split; [lia| exact I]]. }
  destruct (Lown c st m m' _ sp tp lo Hsp MU' WM MI) as [Henv1 Hfr1].
  assert (C2' : rw_cells usegs m' (bv_unsigned sp + -80) [CB 12 j]).
  { eapply rw_cells_transport; [exact C2| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add].
    unfold GZ_STATE_SIZE in HAlo. split; [lia| split; [lia| exact I]]. }
  assert (C4' : rw_cells usegs m' (bv_unsigned sp + -64) grregs).
  { eapply rw_cells_transport; [exact Q4| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add].
    unfold GZ_STATE_SIZE in HAlo. split; [lia| split; [lia| exact I]]. }
  assert (FRK : grd_framek m' sp ra s0 s1 s2 s3 s4 s5 s6 h').
  { exists j. apply grd_fk_merge; [exact C2'| |].
    - replace (bv_unsigned sp + -80 + 12) with (bv_unsigned sp + -68) by lia. exact C3'.
    - replace (bv_unsigned sp + -80 + 16) with (bv_unsigned sp + -64) by lia. exact C4'. }
  split; [|exact FRK].
  refine (conj _ (conj _ (conj (grd_framek_frame _ _ _ _ _ _ _ _ _ _ _ FRK)
                               (conj Hgf' (conj Her' (conj Hm' (conj Hrok' Hcl))))))).
  - rewrite Eo. eapply Lpush; [exact Henv1| rewrite pg_sp'; lia| apply munch_refl| apply wmono_refl| exact MI].
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] [(Bf, Bf + len0)] Hfr1 ltac:(lia) (fun x _ => I))).
Qed.

(** gz_load's entry from gz_read's COPY arm (1.4: [n] stored, gz_load's frame pushed, [again] := 0 in the head, errno
    := 0, [*have] := 0): its loop's invariant, by errno's write law, and the caller's buffer as it was. *)
Lemma ld_entry : forall acc st m m2 g jl,
  pg_inv st m g -> grd_framek m sp ra s0 s1 s2 s3 s4 s5 s6 (len0 - zlen acc) ->
  rw_cells usegs m2 (bv_unsigned sp + -144) (frlr jl acc) -> stk usegs m2 lo (bv_unsigned sp + -144) ->
  rw_cells usegs m2 (bv_unsigned sp + -68) [C4 (wz 0)] ->
  (exists e : word, rw_cells usegs m2 (bv_unsigned tp + -164) [C4 e]) ->
  gzh st m2 A (Some g) ->
  munch [(bv_unsigned sp - 144, bv_unsigned sp - 80); (bv_unsigned sp - 68, bv_unsigned sp - 64);
         (bv_unsigned tp + -164, bv_unsigned tp + -160); (A, A + 136)] m m2 ->
  wmono usegs m m2 -> mem_inv usegs m2 ->
  ldinv acc 0 st m2 g
  /\ (forall a l, Bf <= a -> a + Z.of_nat (length l) <= Bf + len0 -> u8arr usegs m a l -> u8arr usegs m2 a l).
Proof.
  intros acc st m m2 g jl Hinv [j FRK] C1 ST C3 ER Hgf2 MU WM MI.
  pose proof (pg_env_sp st m g Hinv) as Hsp.
  destruct Hinv as (_ & Hfr & _ & Hgf & Her & Hm & Hrok & Hcl). laws.
  destruct (law_errno_cell _ _ _ _ _ _ _ Hsp) as (_ & TP1 & TP2 & _).
  destruct Hgf as [[Hfile _] _].
  destruct (grd_fk_split _ _ _ _ _ _ _ _ _ _ _ _ FRK) as (C2 & _ & Q4).
  replace (bv_unsigned sp + -80 + 16) with (bv_unsigned sp + -64) in Q4 by lia.
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (MU' : munch ((lo, bv_unsigned sp) :: (bv_unsigned tp + -164, bv_unsigned tp + -160)
                       :: fp_of addr (own (Some g))) m m2).
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (Hx1 & Hx2 & Hx3).
    change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hx3.
    pose proof (outside_in _ _ _ _ Hx3 (in_gzfp_self addr dblocks iblocks g)) as HnA. rewrite <- Hfile in HnA.
    unfold GZ_STATE_SIZE in HnA. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia| exact I]. }
  destruct (law_errno c st m m2 (own (Some g)) sp (wz (bv_unsigned sp + -144)) tp lo Hsp ltac:(rewrite ld_sp'; lia)
              MU' WM MI ER) as [Henv1 Fr1].
  split.
  - refine (conj Henv1 (conj _ (conj (ex_intro _ jl C1) (conj _ (conj C3 (conj _ (conj ST (conj Hgf2 (conj Her
              (conj Hm (conj Hrok Hcl))))))))))).
    + exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m2 sp sp [] [(Bf, Bf + len0)] Fr1 ltac:(lia) (fun x _ => I))).
    + exists j. eapply rw_cells_transport; [exact C2| exact MU| exact WM|].
      cbn [disjoint_from cells_size csize Nat.add]. split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]].
    + eapply rw_cells_transport; [exact Q4| exact MU| exact WM|].
      cbn [disjoint_from cells_size csize Nat.add]. split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]].
  - intros a l H1 H2 U. apply (GzCall.u8arr_agree usegs m m2 _ _ U). intros x Hx.
    exact (pg_client_keep c st st m m2 sp [] Bf len0 x Fr1 Hcl ltac:(lia) I).
Qed.

(** What follows gz_load in the copy loop's COPY arm: the kit's [pr_read_copy] continuation at
    [len = len0 - zlen acc] (1.4: the bytes read count on a failure too; the exit when all is delivered or the flag
    is -1). *)
Definition pg_kc (n : nat) (acc : list Z) : G * list Z * Z -> St -> machine_state -> Prop :=
  fun r s' ms' =>
    if (len0 - zlen acc - zlen (snd (fst r)) =? 0) || (snd r =? -1)
    then evt usegs ((fun x s'' ms'' => evt usegs (Q (pr_fin x) s'') ms'')
                      (set_pos (x_pos (g_x (fst (fst r))) + zlen (snd (fst r))) (fst (fst r)), acc ++ snd (fst r),
                       len0 - zlen acc - zlen (snd (fst r)))
                      s') ms'
    else implM usegs (gz_read_loop gops gfuel n (set_pos (x_pos (g_x (fst (fst r))) + zlen (snd (fst r))) (fst (fst r)))
                        (len0 - zlen acc - zlen (snd (fst r))) (acc ++ snd (fst r))) s'
                     (fun x s'' ms'' => evt usegs (Q (pr_fin x) s'') ms'') ms'.

(** [pg_kc] at a result is what [pg_prog] gives at the progress update. *)
Lemma pg_kc_of_prog : forall n acc (g : G) (got : list Z) r s' ms,
  (if (len0 - zlen acc - zlen got =? 0) || (r =? -1)
   then evt usegs (Q (pr_fin (set_pos (x_pos (g_x g) + zlen got) g, acc ++ got, len0 - zlen acc - zlen got)) s')
   else implM usegs (gz_read_loop gops gfuel n (set_pos (x_pos (g_x g) + zlen got) g) (len0 - zlen acc - zlen got)
                       (acc ++ got)) s' (fun x s'' ms'' => evt usegs (Q (pr_fin x) s'') ms'')) ms ->
  pg_kc n acc (g, got, r) s' ms.
Proof.
  intros n acc g got r s' ms H. unfold pg_kc. cbn [fst snd].
  destruct ((len0 - zlen acc - zlen got =? 0) || (r =? -1)); [apply evt_done; exact H| exact H].
Qed.

(** 1.4's gz_load clears [again] first; on a read handle it is 0 already ([er_rd]'s last clause). *)
Lemma pg_again0 : forall g : G, gz_erG (Some g) -> g_mode g = GZ_READ -> set_again 0 g = g.
Proof.
  intros g Her Hm.
  destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E).
  destruct g. cbn in E. subst. reflexivity.
Qed.

(** read failed ([e] its errno, not EAGAIN) in gz_load's loop with [accL] read so far (1.4: errno is read back through
    its cell, s2): strerror(e), gz_error(state, Z_ERRNO, text), gz_load returns -1, then gz_read's progress update
    with the flag -1 and the bytes read so far (MU: the calls from gz_load's frame). *)
Lemma pg_copy_err : forall n, pg_loopP n ->
  forall (g : G) (acc accL : list Z) (st : St) (m : mem) (e : Z) (restL : list byte)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  ldinv acc (zlen accL) st m g -> errno_at st m e -> 0 < e < 4096 -> e <> 11 -> g_size g <> 0 ->
  zlen acc < len0 -> zlen accL < len0 - zlen acc ->
  u8arr usegs m Bf (gz_bytes (acc ++ accL)) -> Z.of_nat (length restL) = len0 - zlen acc - zlen accL ->
  u8arr usegs m (Bf + zlen acc + zlen accL) restL ->
  x_pos (g_x g) + (len0 - zlen acc) <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 ->
  x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  implM usegs (gbind gops (gz_error gops g Z_ERRNO (Some (gstrerror gops e))) (fun g' => gret gops (g', accL, -1)))
    st (pg_kc n acc)
    (MS (mkR (wz PC_GZL_READ_RET) (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 (wz A) (wz (bv_unsigned sp + -68))
             (wz (-1)) a1 a2 a3 a4 a5 a6 a7 (wz (bv_unsigned tp + -164)) (wz (len0 - zlen acc)) (wz (Bf + zlen acc))
             (wz 1) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZL_READ_RET) fc None m (seg_rom usegs)).
Proof.
  intros n KONT g acc accL st m e restL t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    Hld Herrno He He11 Hsz Hl HlL Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc.
  laws.
  pose proof Hld as (Henv & Hfr & [jl C1] & [j C2] & C3 & Q4 & ST & Hgf & Her & Hm & Hrok & Hcl).
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof (pg_src g Her Hm) as Hsrc.
  assert (Hsrcx : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off).
  { destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & _ & _ & E7 & _).
    intros N. destruct (E7 N) as (off & E & _). exists off. exact E. }
  assert (Hag0 : g_again g = 0).
  { destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E).
    exact E. }
  pose proof (MgU.GzR.PAvailG.own_err_perm dblocks iblocks g Hsz) as HOperm.
  pose proof (MgU.GzR.PAvailG.own_err_sep addr dblocks iblocks g Hsz Hdisj) as HOdisj.
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinterr & _ & _ & _ & _ & _ &
                      Hpc & Hplt).
  assert (Hplen : zlen (snd (g_path g)) < 32) by (first [exact Hplt | exact (proj1 Hplt)]).
  destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmsgok & _ & Hinr & _).
  assert (Hpath0 : cstr usegs m (addr (fst (g_path g))) (snd (g_path g))).
  { pose proof Hmem as (_ & _ & _ & Hp & _). split; [exact (proj1 Hp)| exact Hpc]. }
  assert (Hmsgr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs Em.
    pose proof (proj1 (Forall_forall _ _) Hrng (addr p, addr p + (zlen bs + 1))
                  (in_gzfp_owned addr dblocks iblocks g _
                     (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs Em))))
      as H.
    cbn [fst snd] in H. unfold zlen in H. lia. }
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia). assert (Hz1 : 0 <= zlen accL) by (unfold zlen; lia).
  set (Kall := fp_of addr (own (Some g))).
  assert (KA : In (A, A + GZ_STATE_SIZE) Kall).
  { unfold Kall. change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g). rewrite Hfile.
    apply in_gzfp_self. }
  assert (KT : forall pn, In pn (own_err g) -> In (addr (fst pn), addr (fst pn) + snd pn) Kall).
  { intros pn Hpn. unfold Kall. apply in_fp. apply (Permutation_in _ (Permutation_sym HOperm)).
    right. apply in_or_app. right. exact Hpn. }
  (* the frame cells and the caller's buffer survive each call (they lie above its sp / are the client's) *)
  assert (FRk : forall c' sa sb ma mb Fa cs, frame c' sa sb ma mb (wz (bv_unsigned sp + -144)) [] ->
            bv_unsigned sp - 144 <= Fa -> rw_cells usegs ma Fa cs -> rw_cells usegs mb Fa cs).
  { intros c' sa sb ma mb Fa cs Hf HF Hc. apply (pa_rw_cells_eq usegs ma mb _ _ Hc). intros x Hx.
    eapply Labove; [exact Hf| rewrite ld_sp'; lia| exact I]. }
  assert (FRm : forall sa sb ma mb, frame c sa sb ma mb (wz (bv_unsigned sp + -144)) [] -> frame c sa sb ma mb sp []).
  { intros sa sb ma mb Hf. eapply Lmono; [exact Hf| rewrite ld_sp'; lia| intros x H; exact H]. }
  assert (Keep : forall sa sb ma mb, frame c sa sb ma mb (wz (bv_unsigned sp + -144)) [] -> client c sa sp Bf len0 ->
            forall a l, Bf <= a -> a + Z.of_nat (length l) <= Bf + len0 -> u8arr usegs ma a l -> u8arr usegs mb a l).
  { intros sa sb ma mb Hf Hc a l H1 H2 U. apply (GzCall.u8arr_agree usegs ma mb _ _ U). intros x Hx.
    exact (pg_client_keep c sa sb ma mb sp [] Bf len0 x (FRm _ _ _ _ Hf) Hc ltac:(lia) I). }
  (* 1.4, MU: errno read back through its cell (s2); [e] is not EAGAIN, so nothing is stored; to strerror *)
  pose proof (law_errno_at _ _ _ _ _ _ _ _ Henv Herrno) as EC.
  destruct (law_errno_cell _ _ _ _ _ _ _ Henv) as (_ & Htp1 & Htp2 & _).
  destruct (law_errno_ptr _ _ _ _ _ _ _ Henv) as [Htp0 _].
  eapply implM_evt.
  { eapply gzl_err with (A := A) (B := Bf + zlen acc) (L := len0 - zlen acc) (H := bv_unsigned sp + -68)
      (P := bv_unsigned tp + -164) (e := e);
      first [exact EC | exact MI | exact He | exact He11 | (rewrite ld_sp' in *; lia) | lia]. }
  intros ms3 (a1' & ->).
  (* strerror(e) *)
  change (wz GZL_STRERROR) with (wz GZC_STRERROR).
  pose proof (STRERR (own (Some g)) Kall e He) as SE. unfold call_contract in SE.
  eapply implM_evt.
  { eapply pg_call_ret. eapply SE; [exact Henv| reflexivity| rewrite ld_sp'; lia| exact ld_sp_mod| exact Hfc]. }
  intros ms6 Hp6. unfold gz_post in Hp6.
  destruct Hp6 as (q0 & q1 & q2 & c0' & c1' & c2' & c3' & c4' & c5' & c6' & c7' & q3 & q4 & q5 & q6 & F6 & fc6 & m6 & -> &
                   Hfc6 & Henv6 & Hfr6 & Hk6 & (M & -> & HMc & HMro & HMl & HMs)).
  rewrite ret_pc_even by (unfold PC_GZL_STRERR_RET; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv6) as MI6.
  eapply implM_evt; [eapply gzl_err_strerr; exact MI6|]. intros ms7 ->.
  (* what strerror kept *)
  pose proof (pa_keeps_cells _ _ _ _ _ _ _ _ Hhead Hk6 KA) as GH6.
  rewrite gz_head_size in GH6. unfold GZ_STATE_SIZE in GH6. specialize (GH6 ltac:(lia) ltac:(lia)).
  assert (Hpath6 : cstr usegs m6 (addr (fst (g_path g))) (snd (g_path g))).
  { pose proof Hpath0 as [Hpb Hpc']. split; [|exact Hpc'].
    assert (LP : Z.of_nat (length (gz_bytes (snd (g_path g) ++ [0]))) = zlen (snd (g_path g)) + 1).
    { unfold gz_bytes. rewrite length_map, <- zlen_app1. reflexivity. }
    assert (KAp : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) Kall).
    { apply (KT (fst (g_path g), zlen (snd (g_path g)) + 1)). unfold MgU.GzR.PAvailG.own_err. apply in_or_app. right.
      apply in_or_app. right. left. reflexivity. }
    apply (GzCall.bytes_at_agree usegs m m6 _ _ Hpb).
    eapply keeps_agree_iv; [exact Hk6| exact KAp| lia| rewrite LP; lia]. }
  (* gz_error(state, Z_ERRNO, text) *)
  apply pg_implM_gbind'.
  assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (own_err g)).
  { unfold MgU.GzR.PAvailG.own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (GZERR g Z_ERRNO (Some (gstrerror gops e)) M (own_err g) nxt inp outp start skip how eof past
                rst pad0 pad1 ltac:(unfold in_int, Z_ERRNO; lia) Hinterr ltac:(lia) ltac:(lia) Hplen Hpin HOdisj Hmsgok
                Hmsgr) as GE.
  cbv zeta in GE. unfold call_contract in GE.
  change (wz GZL_GZERROR) with (wz (gzio_pc_u FGz_error)).
  assert (Henv6' : env c st m6 ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ own_err g)
                     (wz (bv_unsigned sp + -144)) tp lo).
  { eapply Lperm; [exact HOperm| exact Henv6]. }
  eapply implM_mono.
  { eapply GE; [exact Henv6' | | rewrite ld_sp'; lia | exact ld_sp_mod | exact Hfc6].
    cbv beta. split; [|split; [|split; [|split]]].
    - rewrite <- Hfile. exact GH6.
    - exact Hpath6.
    - rewrite Hfile. reflexivity.
    - rewrite pa_gzw_wz. reflexivity.
    - split; [exact HMc|]. split; [exact HMro|]. split; [exact HMl|]. split; [reflexivity|].
      intros _. exact HMs. }
  intros g' st8 ms8 Hp8. unfold gz_post in Hp8.
  destruct Hp8 as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F8 & fc8 & m8 & -> &
                   Hfc8 & Henv8 & Hfr8 & Hk8 & (Her8 & Hmok8 & Hhead8 & Hmsg8)).
  rewrite ret_pc_even by (unfold PC_GZL_GZERR_RET; lia).
  apply pg_implM_gret.
  destruct Her8 as (h' & e' & mg & Eg' & He' & Hh').
  rewrite <- (pg_gerr_id g h' e' mg Hag0) in Eg'. subst g'.
  assert (KTail : forall pn, In pn (buf_allocs (g_out g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
                                    :: z_allocs dblocks iblocks g) -> In pn (own_err g)).
  { intros pn Hpn. unfold MgU.GzR.PAvailG.own_err. apply in_or_app. right. exact Hpn. }
  assert (KE : keeps usegs (kept_err g) m m8).
  { eapply keeps_trans.
    - eapply pg_kept_err_sub; [| | exact Hk6].
      + exists (A, A + GZ_STATE_SIZE). split; [exact KA| cbn [fst snd]; rewrite <- Hfile; unfold GZ_OFF_STRM; lia].
      + intros pn Hpn. apply KT. apply KTail. exact Hpn.
    - eapply pg_kept_err_sub; [| | exact Hk8].
      + exists (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity| cbn [fst snd]; lia].
      + intros pn Hpn. right. apply in_fp. apply KTail. exact Hpn. }
  assert (U8 : u8arr usegs m8 inp (gz_bytes (b_data (g_in g)))).
  { pose proof Hfields as (Hfi & _). destruct (Hfi Hsz) as (pin & Epin & Einp).
    pose proof Hmem as (Hin0 & _). specialize (Hin0 Hsz).
    assert (LU : Z.of_nat (length (gz_bytes (b_data (g_in g)))) = zlen (b_data (g_in g)))
      by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
    assert (KIn : In (addr pin, addr pin + zlen (b_data (g_in g))) Kall).
    { unfold Kall. apply (in_fp addr _ (pin, zlen (b_data (g_in g)))). cbn [owned gz_allocs]. right.
      apply in_owned_in; [exact Hsz| exact Epin]. }
    apply (GzCall.u8arr_agree usegs m6 m8).
    - apply (GzCall.u8arr_agree usegs m m6 _ _ Hin0).
      eapply keeps_agree_iv; [exact Hk6| exact KIn| lia| rewrite LU; lia].
    - eapply keeps_agree_iv; [exact Hk8| right; exact (MgU.GzR.PAvailG.own_err_in addr dblocks iblocks g pin Epin)| lia|
                              rewrite LU; lia]. }
  set (g'' := gerr g 0 h' e' mg (b_data (g_in g))).
  assert (Hgf8 : gzh st8 m8 A (Some g'')).
  { split; [split; [exact Hfile|]|].
    - rewrite Hfile. rewrite Hfile in Hz, Hzs.
      apply (pg_gerr_rel m m8 g 0 h' e' mg (b_data (g_in g)) nxt inp outp start skip ni no ti to how eof past rst ao
               pad0 pad1 p1 p2); first [exact Hfields | exact Hmem | exact Hz | exact Hdisj | exact Hrng | exact Hzs
                                        | exact Hm | exact Hsz | exact Hh' | exact Hsrcx | exact KE | exact U8
                                        | reflexivity | exact Hhead8 | idtac].
      intros p bs Em. exact (Hmsg8 p bs Em).
    - intros g1 E. injection E as <-. split; [|split; [exact HA'| exact HA63]].
      apply MgU.GzR.PAvailG.gerr_ok; [exact Hgok| left; reflexivity| exact He'| exact Hh'| reflexivity]. }
  assert (Her8 : gz_erG (Some g'')).
  { intros g1 E. injection E as <-.
    apply MgU.GzR.PAvailG.gerr_er; [exact (Her g eq_refl)| exact Hm| exact He'| exact Hh'| exact Hmok8| exact Hinr|
                                    reflexivity]. }
  assert (Hrok8 : rd_okG rd_file (Some g'') st8).
  { intros g1 E Hm1. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr8 (Hrok g eq_refl Hm)). }
  assert (Hcl6 := pg_client_frame c _ _ _ _ sp [] Bf len0 (FRm _ _ _ _ Hfr6) Hcl).
  assert (Hcl8 := pg_client_frame c _ _ _ _ sp [] Bf len0 (FRm _ _ _ _ Hfr8) Hcl6).
  (* gz_load's invariant for gz_error's handle *)
  assert (Hld8 : ldinv acc (zlen accL) st8 m8 g'').
  { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hgf8 (conj Her8 (conj Hm (conj Hrok8 Hcl8))))))))))).
    - eapply Lperm; [| exact Henv8].
      exact (MgU.GzR.PAvailG.gerr_perm dblocks iblocks g 0 h' e' mg (b_data (g_in g)) Hsz eq_refl).
    - refine (Ltrans _ _ _ _ _ _ _ _ _ Hfr _).
      exact (Lmono c _ _ _ _ sp sp [] [(Bf, Bf + len0)]
               (Ltrans _ _ _ _ _ _ _ _ _ (FRm _ _ _ _ Hfr6) (FRm _ _ _ _ Hfr8)) ltac:(lia) (fun x _ => I)).
    - exists jl. apply (FRk _ _ _ _ _ _ _ Hfr8); [lia|]. apply (FRk _ _ _ _ _ _ _ Hfr6); [lia| exact C1].
    - exists j. apply (FRk _ _ _ _ _ _ _ Hfr8); [lia|]. apply (FRk _ _ _ _ _ _ _ Hfr6); [lia| exact C2].
    - apply (FRk _ _ _ _ _ _ _ Hfr8); [lia|]. apply (FRk _ _ _ _ _ _ _ Hfr6); [lia| exact C3].
    - apply (FRk _ _ _ _ _ _ _ Hfr8); [lia|]. apply (FRk _ _ _ _ _ _ _ Hfr6); [lia| exact Q4].
    - pose proof (Lstk _ _ _ _ _ _ _ Henv8) as S8. rewrite ld_sp' in S8.
      replace (bv_unsigned sp - 144) with (bv_unsigned sp + -144) in S8 by lia. exact S8. }
  pose proof Hld8 as (_ & _ & [jl8 C1_8] & _ & C3_8 & _ & ST8 & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv8) as MI8.
  (* the caller's buffer after the two calls *)
  assert (Lab : Z.of_nat (length (gz_bytes (acc ++ accL))) = zlen acc + zlen accL)
    by (unfold gz_bytes, zlen; rewrite length_map, length_app; lia).
  pose proof (Keep _ _ _ _ Hfr8 Hcl6 Bf _ ltac:(lia) ltac:(rewrite Lab; lia)
                (Keep _ _ _ _ Hfr6 Hcl Bf _ ltac:(lia) ltac:(rewrite Lab; lia) Hb)) as Hb8.
  pose proof (Keep _ _ _ _ Hfr8 Hcl6 (Bf + zlen acc + zlen accL) _ ltac:(lia) ltac:(rewrite Hrl; lia)
                (Keep _ _ _ _ Hfr6 Hcl (Bf + zlen acc + zlen accL) _ ltac:(lia) ltac:(rewrite Hrl; lia) Hu)) as Hu8.
  (* gz_load returns -1 *)
  assert (C1' : rw_cells usegs m8 (bv_unsigned (wz (bv_unsigned sp + -80)) + -64) (frlr jl8 acc))
    by (rewrite pg_sp'; replace (bv_unsigned sp - 80 + -64) with (bv_unsigned sp + -144) by lia; exact C1_8).
  assert (ST' : stk usegs m8 lo (bv_unsigned (wz (bv_unsigned sp + -80)) + -64))
    by (rewrite pg_sp'; replace (bv_unsigned sp - 80 + -64) with (bv_unsigned sp + -144) by lia; exact ST8).
  replace (wz (bv_unsigned sp + -144)) with (wz (bv_unsigned (wz (bv_unsigned sp + -80)) + -64))
    by (rewrite pg_sp'; f_equal; lia).
  eapply evt_cut.
  { first [eapply gzl_err_ret with (A := A) (lo := lo) | eapply gzl_err_ret with (lo := lo)];
      first [exact HAlo | exact HAal | exact C1' | exact ST' | exact MI8 | (rewrite pg_sp'; lia) | lia]. }
  intros ms9 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & -> & STK9).
  rewrite ret_pc_even by (unfold PC_GRC_RET; lia).
  destruct (ld_ret acc (zlen accL) (zlen accL) st8 m8 m8 g'' g'' Hld8 (munch_refl _ _) (wmono_refl usegs m8) MI8 C3_8
              Hgf8 Her8 Hm Hrok8 eq_refl) as [Hinv8 FRK8].
  (* gz_read's progress update with the flag -1 and the bytes read so far *)
  eapply evt_cut.
  { eapply grc_ret with (A := A) (lo := lo) (len := len0 - zlen acc) (buf := Bf + zlen acc) (got := zlen acc)
      (k := zlen accL) (r := -1);
      first [exact HAlo | exact FRK8 | exact MI8 | lia]. }
  intros ms10 ->. apply evt_done. apply pg_kc_of_prog.
  eapply (pg_prog n KONT g'' st8 m8 acc accL restL (-1));
    [exact Hinv8| right; reflexivity| lia| exact Hl| exact Hb8| exact Hrl| exact Hu8| exact Hpos| exact Hseek| exact Hfd|
     exact Hp0| exact Hfc8].
Qed.

(** read's [r] bytes at [B] over the [get] bytes [restL] held: [bs] there, the rest of [restL] after them. *)
Lemma pg_read_bytes : forall (m : mem) B (restL : list byte) get (bs : list Z),
  0 <= get <= Z.of_nat (length restL) -> zlen bs <= get ->
  u8arr usegs m B (gz_bytes (lput (map (fun b : byte => bv_unsigned b) (firstn (Z.to_nat get) restL)) 0 bs)) ->
  u8arr usegs m (B + get) (skipn (Z.to_nat get) restL) ->
  u8arr usegs m B (gz_bytes bs) /\ u8arr usegs m (B + zlen bs) (skipn (length bs) restL).
Proof.
  intros m B restL get bs Hg Hb U1 U2.
  rewrite pg_lput0, GzComp.gzbytes_app in U1. apply GzCompU.u8arr_app in U1 as [Ua Ub].
  assert (Lb : Z.of_nat (length (gz_bytes bs)) = zlen bs) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  rewrite Lb in Ub. split; [exact Ua|].
  rewrite skipn_map, pg_gzb_un in Ub.
  assert (Lm : length (firstn (Z.to_nat get) restL) = Z.to_nat get) by (rewrite length_firstn; lia).
  rewrite <- (firstn_skipn (Z.to_nat get) restL).
  rewrite skipn_app, Lm. replace (length bs - Z.to_nat get)%nat with O by (unfold zlen in Hb; lia). cbn [skipn].
  apply GzCompU.u8arr_app. split; [exact Ub|].
  rewrite length_skipn, Lm. replace (B + zlen bs + Z.of_nat (Z.to_nat get - length bs)) with (B + get)
    by (unfold zlen in *; lia). exact U2.
Qed.

(** gz_load's loop (MU, 1.4: out of line, its 64-byte frame under gz_read's) from its head at 0x212a4, [accL] read
    into the buffer so far (COPY). s0 = state, s1 = &n, s2 = errno's cell, s3 = the length, s4 = the buffer, s5 = 1. *)
Lemma pg_copy_loop : forall n, pg_loopP n ->
  forall (g : G) (acc : list Z) (kk : nat) (accL : list Z) (st : St) (m : mem) (restL : list byte)
    (ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  ldinv acc (zlen accL) st m g -> g_size g <> 0 -> zlen acc < len0 -> zlen accL < len0 - zlen acc ->
  u8arr usegs m Bf (gz_bytes (acc ++ accL)) -> Z.of_nat (length restL) = len0 - zlen acc - zlen accL ->
  u8arr usegs m (Bf + zlen acc + zlen accL) restL ->
  x_pos (g_x g) + (len0 - zlen acc) <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 ->
  x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  implM usegs (gz_load_loop gops kk g (len0 - zlen acc) accL) st (pg_kc n acc)
    (MS (mkR ra' (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 (wz A) (wz (bv_unsigned sp + -68)) (wz (zlen accL))
             a1 a2 a3 a4 a5 a6 a7 (wz (bv_unsigned tp + -164)) (wz (len0 - zlen acc)) (wz (Bf + zlen acc)) (wz 1)
             (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZL_LOOP) fc None m (seg_rom usegs)).
Proof.
  intros n KONT g acc kk. induction kk as [|kk IH];
    intros accL st m restL ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
      Hld Hsz Hl HlL Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc.
  { cbn [gz_load_loop]. apply pg_implM_gunr. }
  laws.
  pose proof (ld_env_sp acc (zlen accL) st m g Hld) as HenvS.
  pose proof Hld as (Henv & Hfr & [jl C1] & [j C2] & C3 & Q4 & ST & Hgf & Her & Hm & Hrok & Hcl).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof (Lcsep _ _ _ _ _ _ _ _ _ HenvS Hcl) as Hsep.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hsep.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  pose proof (proj1 (Forall_forall _ _) Hsep _ (in_gzfp_self addr dblocks iblocks g)) as DA.
  cbn [fst snd] in DA. rewrite <- Hfile in DA.
  pose proof Hrel as Hrel0.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof (pg_src g Her Hm) as Hsrc.
  assert (Hsrcx : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off).
  { destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & _ & _ & E7 & _).
    intros N. destruct (E7 N) as (off & E & _). exists off. exact E. }
  destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfd0 & _).
  pose proof Hgok as (_ & _ & _ & _ & Hfd31 & _). unfold in_int in Hfd31.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia). assert (Hz1 : 0 <= zlen accL) by (unfold zlen; lia).
  set (L := len0 - zlen acc) in *.
  set (get := Z.min (L - zlen accL) GZ_MAXPUT).
  assert (Hget : 0 < get <= L - zlen accL /\ get <= 2 ^ 30) by (unfold get, GZ_MAXPUT; lia).
  (* the machine to read's entry *)
  eapply implM_evt.
  { eapply gzl_loop_read with (A := A) (B := Bf + zlen acc) (L := L) (got := zlen accL) (H := bv_unsigned sp + -68);
      first [exact HAlo | exact Hhead | exact MI | lia]. }
  intros ms1 (t0' & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->).
  cbn [gz_load_loop]. cbv zeta. fold get.
  apply pg_implM_gbind'. unfold c_read. apply pg_implM_gbind'.
  set (B' := Bf + zlen acc + zlen accL) in *.
  set (w := map (fun b : byte => bv_unsigned b) (firstn (Z.to_nat get) restL)).
  assert (Hwl : zlen w = get) by (unfold w, zlen; rewrite length_map, length_firstn; lia).
  set (O := own (Some g)).
  set (Kx := fp_of addr O).
  assert (Hdst : dst_ok addr O [(B', B' + zlen w)] B' (zlen w)) by (right; reflexivity).
  assert (Hdisj2 : disj_all [(B', B' + zlen w)] Kx).
  { unfold disj_all, Kx, O. change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g).
    eapply Forall_impl; [|exact Hsep]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [unfold B'; lia| exact I]. }
  pose proof (READ O [(B', B' + zlen w)] Kx (g_fd g) B' w ltac:(lia) ltac:(lia) Hdst Hdisj2) as RD.
  unfold call_contract in RD.
  replace (gsys_read gops (g_fd g) get) with (gsys_read gops (g_fd g) (zlen w)) by (rewrite Hwl; reflexivity).
  assert (Usp : u8arr usegs m B' (firstn (Z.to_nat get) restL) /\ u8arr usegs m (B' + get) (skipn (Z.to_nat get) restL)).
  { rewrite <- (firstn_skipn (Z.to_nat get) restL) in Hu. apply GzCompU.u8arr_app in Hu as [U1 U2].
    split; [exact U1|]. rewrite length_firstn in U2.
    replace (B' + get) with (Bf + zlen acc + zlen accL + Z.of_nat (Nat.min (Z.to_nat get) (length restL)))
      by (unfold B'; lia). exact U2. }
  destruct Usp as [Usl Urest].
  assert (Usl' : u8arr usegs m B' (gz_bytes w)) by (unfold w; rewrite pg_gzb_un; exact Usl).
  assert (Hcl144 : client c st (wz (bv_unsigned sp + -144)) Bf len0)
    by (eapply CLSP; [exact Hcl| rewrite ld_sp'; lia]).
  eapply implM_mono.
  { change (wz GZL_READ) with (wz GZC_READ). eapply RD; [exact Henv | | | | exact Hfc].
    - cbv beta. split; [exact (Hrok g eq_refl Hm)|]. split; [exact Usl'|]. split; [reflexivity|]. split; [reflexivity|].
      split; [rewrite Hwl; unfold get, GZ_MAXPUT; f_equal; lia|]. split.
      + unfold kx_off, Kx. apply Forall_forall. intros [x y] Hxy. left. constructor; [|constructor].
        exists x, y. split; [exact Hxy| cbn; lia].
      + right. apply (CLSUB c st _ Bf len0); [exact Hcl144| unfold B'; lia| lia| unfold B'; lia].
    - rewrite ld_sp'. lia.
    - exact ld_sp_mod. }
  intros [r bs] s' ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Ec0 & Hrd2 & Hrr & Hpos2 & Hneg2).
  cbn [fst snd] in *. subst c0.
  rewrite ret_pc_even by (unfold PC_GZL_READ_RET; lia).
  (* what the read kept: the handle, the frames, the caller's buffer outside the bytes read *)
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  assert (Hfr2s : frame c st s' m m2 sp [(B', B' + zlen w)])
    by (eapply Lmono; [exact Hfr2| rewrite ld_sp'; lia| intros x H; exact H]).
  assert (Hrel2 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 A g).
  { rewrite Hfile. apply (gz_rel_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m2 g);
      [rewrite <- Hfile; exact Hrel0| exact Hsrc| exact Hk2]. }
  assert (Hgf2 : gzh s' m2 A (Some g)) by (split; [split; [exact Hfile| exact Hrel2]| exact Hok]).
  assert (KF : forall a cs, bv_unsigned sp - 144 <= a -> a + Z.of_nat (cells_size cs) <= bv_unsigned sp ->
            rw_cells usegs m a cs -> rw_cells usegs m2 a cs).
  { intros a cs H1 H2 Hc. apply (pa_rw_cells_eq usegs m m2 _ _ Hc). intros x Hx.
    eapply Labove; [exact Hfr2| rewrite ld_sp'; lia|]. cbn [outside]. split; [| exact I].
    unfold B'. destruct HBfs as [HB1|HB1]; lia. }
  assert (Hcl2 : client c s' sp Bf len0) by exact (pg_client_frame c st s' m m2 sp _ Bf len0 Hfr2s Hcl).
  assert (Hrd2' : rd_okG rd_file (Some g) s') by (intros g1 E Hm1; injection E as <-; exact Hrd2).
  assert (Hld2 : ldinv acc (zlen accL) s' m2 g).
  { refine (conj Henv2 (conj (Ltrans _ _ _ _ _ _ _ _ _ Hfr _) (conj _ (conj _ (conj _ (conj _ (conj _
              (conj Hgf2 (conj Her (conj Hm (conj Hrd2' Hcl2))))))))))).
    - eapply Lmono; [exact Hfr2| rewrite ld_sp'; lia|]. intros x [Hx _]. cbn [outside]. split; [unfold B'; lia| exact I].
    - exists jl. apply KF; [lia| cbn [cells_size csize Nat.add]; lia| exact C1].
    - exists j. apply KF; [lia| cbn [cells_size csize Nat.add]; lia| exact C2].
    - apply KF; [lia| cbn [cells_size csize Nat.add]; lia| exact C3].
    - apply KF; [lia| cbn [cells_size csize Nat.add]; lia| exact Q4].
    - pose proof (Lstk _ _ _ _ _ _ _ Henv2) as S2. rewrite ld_sp' in S2.
      replace (bv_unsigned sp - 144) with (bv_unsigned sp + -144) in S2 by lia. exact S2. }
  pose proof Hld2 as (_ & _ & [jl2 C1_2] & _ & C3_2 & _ & ST2 & _).
  assert (Hkeep : forall a l, Bf <= a -> a + Z.of_nat (length l) <= Bf + len0 ->
            (a + Z.of_nat (length l) <= B' \/ B' + zlen w <= a) -> u8arr usegs m a l -> u8arr usegs m2 a l).
  { intros a l H1 H2 H3 U. apply (GzCall.u8arr_agree usegs m m2 _ _ U). intros x Hx.
    apply (pg_client_keep c st s' m m2 sp [(B', B' + zlen w)] Bf len0 x Hfr2s Hcl); [lia|].
    cbn [outside]. split; [lia| exact I]. }
  assert (Lab : Z.of_nat (length (gz_bytes (acc ++ accL))) = zlen acc + zlen accL)
    by (unfold gz_bytes, zlen; rewrite length_map, length_app; lia).
  pose proof (Hkeep Bf (gz_bytes (acc ++ accL)) ltac:(lia) ltac:(rewrite Lab; lia)
                ltac:(left; rewrite Lab; unfold B'; lia) Hb) as Hb2.
  pose proof (Hkeep (B' + get) (skipn (Z.to_nat get) restL) ltac:(unfold B'; lia)
                ltac:(rewrite length_skipn; unfold B' in *; lia) ltac:(right; rewrite Hwl; lia) Urest) as Urest2.
  (* gz_load's frame as RLoad states it (at its entry sp, gz_read's sp - 80) *)
  assert (C1' : rw_cells usegs m2 (bv_unsigned (wz (bv_unsigned sp + -80)) + -64) (frlr jl2 acc))
    by (rewrite pg_sp'; replace (bv_unsigned sp - 80 + -64) with (bv_unsigned sp + -144) by lia; exact C1_2).
  assert (ST' : stk usegs m2 lo (bv_unsigned (wz (bv_unsigned sp + -80)) + -64))
    by (rewrite pg_sp'; replace (bv_unsigned sp - 80 + -64) with (bv_unsigned sp + -144) by lia; exact ST2).
  (* writes in gz_read's [n] cell leave the caller's buffer *)
  assert (Hpar : forall m3, munch [(bv_unsigned sp + -68, bv_unsigned sp + -68 + 4)] m2 m3 -> wmono usegs m2 m3 ->
            forall a l, Bf <= a -> a + Z.of_nat (length l) <= Bf + len0 -> u8arr usegs m2 a l -> u8arr usegs m3 a l).
  { intros m3 MU3 WM3 a l H1 H2 U. eapply u8arr_transport; [exact U| exact MU3| exact WM3|]. cbn [disjoint_from].
    split; [destruct HBfs; lia| exact I]. }
  destruct (Z_lt_le_dec r 0) as [Rneg|Rnn].
  { (* read failed (1.4: never EAGAIN): strerror, gz_error, gz_load returns -1, the progress update with the flag *)
    destruct (Hneg2 Rneg) as (Herrno & Uw & Hnag).
    assert (Ef : (r <? 0) = true) by (apply Z.ltb_lt; exact Rneg). rewrite Ef in *.
    rewrite pa_gzw_wz in *.
    replace (sys_failed r) with true
      by (unfold sys_failed; symmetry; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
    apply pg_implM_gret. apply evt_done. cbv beta iota zeta.
    unfold blocked, EAGAIN.
    assert (N11 : - r <> 11) by (unfold EAGAIN in Hnag; lia).
    replace (- r =? 11) with false by (symmetry; apply Z.eqb_neq; exact N11).
    cbn [andb]. cbv iota.
    eapply (pg_copy_err n KONT g acc accL s' m2 (- r) restL);
      [exact Hld2| exact Herrno| lia| exact N11| exact Hsz| exact Hl| exact HlL| exact Hb2| exact Hrl| | exact Hpos|
       exact Hseek| exact Hfd| exact Hp0| exact Hfc2].
    (* the rest of the buffer is as before the read *)
    rewrite <- (firstn_skipn (Z.to_nat get) restL). apply pg_u8arr_app.
    - assert (Ew : gz_bytes w = firstn (Z.to_nat get) restL) by (unfold w; apply pg_gzb_un). rewrite <- Ew. exact Uw.
    - rewrite length_firstn.
      replace (Bf + zlen acc + zlen accL + Z.of_nat (Nat.min (Z.to_nat get) (length restL))) with (B' + get)
        by (unfold B'; lia).
      exact Urest2. }
  destruct (Hpos2 Rnn) as (Erl & Erw & Umid & Hbr).
  assert (Ef : (r <? 0) = false) by (apply Z.ltb_ge; exact Rnn). rewrite Ef in *.
  rewrite pa_gzw_wz in *.
  replace (sys_failed r) with false by (unfold sys_failed; symmetry; apply andb_false_intro2; apply Z.ltb_ge; lia).
  apply pg_implM_gret. apply evt_done. cbv beta iota.
  assert (Hzb : zlen bs = r) by (symmetry; exact Erl).
  destruct (pg_read_bytes m2 B' restL get bs ltac:(lia) ltac:(lia) Umid Urest2) as [Ubs Utail].
  assert (Hb3 : u8arr usegs m2 Bf (gz_bytes (acc ++ accL ++ bs))).
  { rewrite app_assoc, GzComp.gzbytes_app. apply pg_u8arr_app; [exact Hb2|]. rewrite Lab.
    replace (Bf + (zlen acc + zlen accL)) with B' by (unfold B'; lia). exact Ubs. }
  destruct (Z.eq_dec r 0) as [R0|RP].
  - (* end of file: eof = 1, gz_load returns 0, n = what it read, the progress update *)
    assert (Ebs : bs = []) by (destruct bs as [|b0 bs']; [reflexivity| unfold zlen in Hzb; cbn [length] in Hzb; lia]).
    subst bs. rewrite R0 in *. cbv iota. apply pg_implM_gret.
    destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2 &
                       q0 & q1 & r1 & r2 & Hhead2 & Hzs2 & Hfields2 & Hmem2 & Hz2 & Hdisj2' & Hrng2).
    replace (wz (bv_unsigned sp + -144)) with (wz (bv_unsigned (wz (bv_unsigned sp + -80)) + -64))
      by (rewrite pg_sp'; f_equal; lia).
    eapply evt_cut.
    { eapply gzl_eof with (A := A) (lo := lo) (B := Bf + zlen acc) (L := L) (H := bv_unsigned sp + -68);
        first [exact HAlo | exact C1' | exact ST' | exact Hhead2 | exact MI2 | (rewrite pg_sp'; lia) | lia]. }
    intros ms3 (y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m3 &
                -> & GH3 & MU3 & WM3 & MI3 & STK3).
    rewrite ret_pc_even by (unfold PC_GRC_RET; lia).
    assert (MU3h : munch [(A, A + 184)] m2 m3) by (exact (pg_munch_A m2 m3 A (A + 136) ltac:(lia) ltac:(lia) MU3)).
    assert (Hgf3 : gzh s' m3 A (Some (set_eof 1 g))).
    { refine (pg_rel_hd s' m2 m3 g (set_eof 1 g) A nxt2 nxt2 inp2 outp2 start2 skip2 skip2 ni2 no2 no2 ti2 to2 how2
                eof2 1 past2 past2 rst2 ao2 ao2 q0 q1 r1 r2 Hfile (pr_eof_ok g Hgok) HA' HA63 Hfields2 Hmem2 Hz2
                Hdisj2' Hrng2 Hsrcx MU3h WM3 GH3 _
                (pr_eof_fields addr g inp2 outp2 nxt2 start2 skip2 ni2 no2 how2 eof2 past2 rst2 ao2 Hfields2 Hm)
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      change (s_ain (g_strm (set_eof 1 g))) with (s_ain (g_strm g)).
      eapply rw_cells_transport; [exact Hzs2| exact MU3| exact WM3|].
      cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
    assert (C3_3 : rw_cells usegs m3 (bv_unsigned sp + -68) [C4 (wz (zlen accL))]).
    { eapply rw_cells_transport; [exact C3_2| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize Nat.add].
      unfold GZ_STATE_SIZE in HAlo. split; [lia| exact I]. }
    assert (MU3' : munch [(bv_unsigned sp - 68, bv_unsigned sp - 64); (A, A + 184)] m2 m3).
    { eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ [Hx _]].
      split; [lia| exact I]. }
    destruct (ld_ret acc (zlen accL) (zlen accL) s' m2 m3 g (set_eof 1 g) Hld2 MU3' WM3 MI3 C3_3 Hgf3 (pr_eof_er g Her)
                Hm (pg_rd_same g (set_eof 1 g) s' Hrd2' eq_refl eq_refl) eq_refl) as [Hinv3 FRK3].
    eapply evt_cut.
    { eapply grc_ret with (A := A) (lo := lo) (len := L) (buf := Bf + zlen acc) (got := zlen acc) (k := zlen accL)
        (r := 0);
        first [exact HAlo | exact FRK3 | exact MI3 | lia]. }
    intros ms4 ->. apply evt_done. apply pg_kc_of_prog.
    assert (Away : forall a l, (a + Z.of_nat (length l) <= A \/ A + GZ_STATE_SIZE <= a) ->
              u8arr usegs m2 a l -> u8arr usegs m3 a l).
    { intros a l H U. eapply u8arr_transport; [exact U| exact MU3| exact WM3|]. cbn [disjoint_from].
      split; [|exact I]. unfold GZ_STATE_SIZE in H. lia. }
    assert (Uall : u8arr usegs m2 B' restL).
    { rewrite <- (firstn_skipn (Z.to_nat get) restL). apply pg_u8arr_app.
      - assert (Ew : gz_bytes w = firstn (Z.to_nat get) restL) by (unfold w; apply pg_gzb_un).
        rewrite pg_lput0 in Umid. cbn [app length skipn] in Umid. change (skipn 0 w) with w in Umid.
        rewrite Ew in Umid. exact Umid.
      - rewrite length_firstn. replace (B' + Z.of_nat (Nat.min (Z.to_nat get) (length restL))) with (B' + get) by lia.
        exact Urest2. }
    eapply (pg_prog n KONT (set_eof 1 g) s' m3 acc accL restL 0);
      [exact Hinv3| left; reflexivity| lia| exact Hl| | exact Hrl| | exact Hpos| exact Hseek| exact Hfd| exact Hp0|
       exact Hfc2].
    + apply Away; [rewrite Lab; unfold L, GZ_STATE_SIZE in *; destruct DA; lia| exact Hb2].
    + apply Away; [rewrite Hrl; unfold L, B', GZ_STATE_SIZE in *; destruct DA; lia| exact Uall].
  - (* bytes came in *)
    assert (Rp : 0 < r) by lia.
    assert (Ezl : zlen (accL ++ bs) = zlen accL + r) by (unfold zlen in *; rewrite length_app; lia).
    assert (Hlb : length bs = Z.to_nat r) by (unfold zlen in Hzb; lia).
    assert (Hrest' : Z.of_nat (length (skipn (length bs) restL)) = len0 - zlen acc - zlen (accL ++ bs))
      by (rewrite length_skipn, Ezl; unfold L in *; lia).
    assert (Utail' : u8arr usegs m2 (Bf + zlen acc + zlen (accL ++ bs)) (skipn (length bs) restL)).
    { replace (Bf + zlen acc + zlen (accL ++ bs)) with (B' + zlen bs) by (rewrite Ezl; unfold B'; lia). exact Utail. }
    assert (Lab3 : Z.of_nat (length (gz_bytes (acc ++ accL ++ bs))) = zlen acc + zlen (accL ++ bs))
      by (unfold gz_bytes; rewrite length_map; exact (pg_zlen_app acc (accL ++ bs))).
    destruct r as [|p|p]; [lia| |lia].
    cbv beta iota zeta.
    rewrite (firstn_all2 bs) by lia.
    destruct (zlen (accL ++ bs) <? L) eqn:Elt.
    + (* more to read: [*have = got + r], the loop again *)
      apply Z.ltb_lt in Elt.
      eapply implM_evt.
      { eapply gzl_more with (A := A) (B := Bf + zlen acc) (L := L) (got := zlen accL) (r := Zpos p)
          (H := bv_unsigned sp + -68); first [exact C3_2 | exact MI2 | lia]. }
      intros ms3 (y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m3 & -> & C3_3 & MU3 & WM3 & MI3).
      rewrite <- Ezl in C3_3 |- *.
      assert (MU3' : munch [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m2 m3)
        by (eapply munch_weaken; [|exact MU3]; intros x Hx; cbn [outside] in Hx |- *; destruct Hx as [Hx _];
            split; [lia| exact I]).
      pose proof (ld_store_h acc (zlen accL) (zlen (accL ++ bs)) s' m2 m3 g Hld2 MU3' WM3 MI3 C3_3) as Hld3.
      apply (IH (accL ++ bs) s' m3 (skipn (length bs) restL));
        [exact Hld3| exact Hsz| exact Hl| exact Elt| | exact Hrest'| | exact Hpos| exact Hseek| exact Hfd| exact Hp0|
         exact Hfc2].
      * apply (Hpar m3 MU3 WM3); [lia| rewrite Lab3; unfold L in *; lia| exact Hb3].
      * apply (Hpar m3 MU3 WM3); [lia| rewrite Hrest'; lia| exact Utail'].
    + (* the last chunk: [*have = got + r], gz_load returns 0, n = what it read, the progress update *)
      apply Z.ltb_ge in Elt. apply pg_implM_gret.
      replace (wz (bv_unsigned sp + -144)) with (wz (bv_unsigned (wz (bv_unsigned sp + -80)) + -64))
        by (rewrite pg_sp'; f_equal; lia).
      eapply evt_cut.
      { eapply gzl_full with (A := A) (lo := lo) (B := Bf + zlen acc) (L := L) (got := zlen accL) (r := Zpos p)
          (H := bv_unsigned sp + -68);
          first [exact C1' | exact ST' | exact C3_2 | exact MI2 | (rewrite pg_sp'; lia) | (unfold L in *; lia)]. }
      intros ms3 (y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m3 &
                  -> & C3_3 & MU3 & WM3 & MI3 & STK3).
      rewrite ret_pc_even by (unfold PC_GRC_RET; lia).
      rewrite <- Ezl in C3_3.
      assert (MU3' : munch [(bv_unsigned sp - 68, bv_unsigned sp - 64); (A, A + 184)] m2 m3).
      { eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
        split; [lia| exact I]. }
      assert (Hgf3 : gzh s' m3 A (Some g)).
      { eapply pg_gzf_away; [exact Hgf2| exact Hsrc| exact MU3| exact WM3|].
        pose proof (law_below _ _ _ _ _ _ _ (ld_env_sp acc (zlen accL) s' m2 g Hld2)) as Hbl.
        change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbl.
        eapply Forall_impl; [|exact Hbl]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
        split; [lia| exact I]. }
      destruct (ld_ret acc (zlen accL) (zlen (accL ++ bs)) s' m2 m3 g g Hld2 MU3' WM3 MI3 C3_3 Hgf3 Her Hm Hrd2'
                  eq_refl) as [Hinv3 FRK3].
      eapply evt_cut.
      { eapply grc_ret with (A := A) (lo := lo) (len := L) (buf := Bf + zlen acc) (got := zlen acc)
          (k := zlen (accL ++ bs)) (r := 0);
          first [exact HAlo | exact FRK3 | exact MI3 | (unfold L in *; lia)]. }
      intros ms4 ->. apply evt_done. apply pg_kc_of_prog.
      eapply (pg_prog n KONT g s' m3 acc (accL ++ bs) (skipn (length bs) restL) 0);
        [exact Hinv3| left; reflexivity| unfold L in *; lia| exact Hl| | exact Hrest'| | exact Hpos| exact Hseek|
         exact Hfd| exact Hp0| exact Hfc2].
      * apply (Hpar m3 MU3 WM3); [lia| rewrite Lab3; unfold L in *; lia| exact Hb3].
      * apply (Hpar m3 MU3 WM3); [lia| rewrite Hrest'; lia| exact Utail'].
Qed.

(** The copy loop's COPY arm ([how = COPY], [n >= 2 * size], [out] empty, not at the end): n stored, gz_load into the
    caller's buffer (MU: out of line, [have = &n]; 1.4: its entry clears [again] and errno), then the progress
    update. *)
Lemma pg_arm_copy : forall n, pg_loopP n ->
  forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pg_inv st m g -> zlen acc < len0 ->
  u8arr usegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr usegs m (Bf + zlen acc) rest ->
  x_pos (g_x g) + (len0 - zlen acc) <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 ->
  x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  x_have (g_x g) = 0 -> (g_eof g = 0 \/ s_ain (g_strm g) <> 0) -> g_how g = COPY -> g_size g * 2 <= len0 - zlen acc ->
  implM usegs (gz_read_loop gops gfuel (S n) g (len0 - zlen acc) acc) st
    (fun x s' ms' => evt usegs (Q (pr_fin x) s') ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (len0 - zlen acc)) (wz (Bf + zlen acc)) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs)).
Proof.
  intros n KONT g st m acc rest ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    Hinv Hl Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc Hh0 Hne Hw Hbig.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  eapply pr_read_copy; first [exact gret_mret | exact gbind_mbind | exact gunr_munr | idtac].
  1: lia. 1: exact Hh0. 1: exact Hne. 1: exact Hw. 1: exact Hbig.
  laws.
  pose proof Hinv as (_ & _ & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  destruct (pg_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA' & HA63 & Hsrcx & Esk).
  destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & Heof01 & Hsz0 & Hain & _ & Hszw & Hwant & _).
  pose proof Hgok as (_ & _ & _ & _ & _ & Hsz31 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hain32 & _).
  assert (Hsz : g_size g <> 0).
  { intros E. destruct (Hsz0 E) as [_ EL]. rewrite Hw in EL. discriminate EL. }
  assert (Hain' : 0 <= s_ain (g_strm g) < 2 ^ 30).
  { destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E]; [lia|].
    destruct (Hain E) as (off & _ & Hoff & Hoff2). destruct Hszw as [Sz|Sz]; lia. }
  pose proof (pg_again0 g Her Hm) as Eag.
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof Hhead as GH0. rewrite Hh0, Hw in GH0.
  (* n stored, to gz_load *)
  eapply implM_evt.
  { eapply grmg_to_copy with (A := A) (lo := lo) (eof := g_eof g) (ain := s_ain (g_strm g));
      first [exact HAlo | exact (ex_intro _ j FR) | exact GH0 | exact Hzs | exact MI | exact Hne | reflexivity | lia
            | (unfold COPY in Hw; lia)]. }
  intros ms1 (u0 & u1 & u2 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m0 & -> & FRK0 & MU0 & WM0 & MI0).
  pose proof (pg_inv_fstore st m m0 g Hinv MU0 WM0 MI0 (grd_framek_frame _ _ _ _ _ _ _ _ _ _ _ FRK0)) as Hinv0.
  destruct (pg_stk st m0 g Hinv0) as [STK0 _].
  pose proof (pg_env_sp st m0 g Hinv0) as Hsp0.
  pose proof (law_below _ _ _ _ _ _ _ Hsp0) as Hbl.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbl.
  pose proof FRK0 as [jk FRk]. destruct (grd_fk_split _ _ _ _ _ _ _ _ _ _ _ _ FRk) as (_ & C3_0 & _).
  replace (bv_unsigned sp + -80 + 12) with (bv_unsigned sp + -68) in C3_0 by lia.
  assert (STK0' : stk usegs m0 lo (bv_unsigned (wz (bv_unsigned sp + -80)))).
  { rewrite pg_sp'. replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia. exact STK0. }
  (* errno's cell: apart from the stack and from what the handle owns; its address nonnull and 4-aligned *)
  destruct (law_errno_cell _ _ _ _ _ _ _ Hsp0) as ((ev & ER0) & TP1 & TP2 & TPd).
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in TPd.
  destruct (law_errno_ptr _ _ _ _ _ _ _ Hsp0) as [TP0 TPal].
  assert (TP3 : bv_unsigned tp + -160 <= A \/ A + 184 <= bv_unsigned tp + -164).
  { pose proof (proj1 (Forall_forall _ _) TPd _ (in_gzfp_self addr dblocks iblocks g)) as D. cbn [fst snd] in D.
    rewrite <- Hfile in D. unfold GZ_STATE_SIZE in D. lia. }
  assert (HP4 : (bv_unsigned tp + -164) mod 4 = 0).
  { rewrite <- (Z.mod_add (bv_unsigned tp + -164) 41 4) by lia.
    replace (bv_unsigned tp + -164 + 41 * 4) with (bv_unsigned tp) by lia. exact TPal. }
  assert (HH4 : (bv_unsigned sp + -68) mod 4 = 0).
  { pose proof (Z.div_mod (bv_unsigned sp) 16 ltac:(lia)) as E. rewrite HspE in E.
    replace (bv_unsigned sp + -68) with ((4 * (bv_unsigned sp / 16) - 17) * 4) by lia. apply Z.mod_mul. lia. }
  (* gz_load's entry, first half: its frame pushed (stack only) *)
  unfold gz_load. rewrite Eag.
  eapply implM_evt.
  { eapply gzl_entry_a with (A := A) (lo := lo) (B := Bf + zlen acc) (L := len0 - zlen acc)
      (H := bv_unsigned sp + -68);
      first [exact HAlo | exact STK0' | exact MI0 | exact HAal | (rewrite pg_sp'; lia) | lia]. }
  intros ms2 (a0' & m1 & jl & -> & C1 & ST1 & MU1 & WM1 & MI1).
  rewrite !pg_sp' in C1, ST1, MU1.
  replace (bv_unsigned sp - 80 + -64) with (bv_unsigned sp + -144) in C1, ST1 by lia.
  replace (bv_unsigned sp - 80 - 64) with (bv_unsigned sp - 144) in MU1 by lia.
  assert (Hgf1 : gzh st m1 A (Some g)).
  { eapply pg_gzf_away; [exact (proj1 (proj2 (proj2 (proj2 Hinv0))))| exact (pg_src g Her Hm)| exact MU1| exact WM1|].
    eapply Forall_impl; [|exact Hbl]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I]. }
  destruct Hgf1 as [[_ Hrel1] Hok1].
  destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1 &
                     q0 & q1 & r1 & r2 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  assert (L16 : (16 <= length q0)%nat) by (eapply head_cells_pad0_len; exact Hhead1).
  (* second half: [again] := 0 (it is 0 already: the head as it was), to __errno_location *)
  eapply implM_evt.
  { eapply gzl_entry_b with (A := A) (B := Bf + zlen acc) (L := len0 - zlen acc) (H := bv_unsigned sp + -68);
      first [exact HAlo | exact Hhead1 | exact MI1 | exact HAal | lia]. }
  intros ms3 (m2 & -> & GH2 & MU2 & WM2 & MI2).
  rewrite (pad0_ag_14 g q0 0 L16), Eag in GH2.
  assert (MU2h : munch [(A, A + 184)] m1 m2) by (exact (pg_munch_A m1 m2 A (A + 136) ltac:(lia) ltac:(lia) MU2)).
  assert (Hgf2 : gzh st m2 A (Some g)).
  { refine (pg_rel_hd st m1 m2 g g A nxt1 nxt1 inp1 outp1 start1 skip1 skip1 ni1 no1 no1 ti1 to1 how1 eof1 eof1 past1
              past1 rst1 ao1 ao1 q0 q1 r1 r2 Hfile Hgok HA' HA63 Hfields1 Hmem1 Hz1 Hdisj1 Hrng1 Hsrcx MU2h WM2 GH2 _
              Hfields1
              eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    eapply rw_cells_transport; [exact Hzs1| exact MU2| exact WM2|].
    cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
  (* __errno_location (three instructions: a0 = tp - 164), then errno := 0 and [*have] := 0 *)
  eapply implM_evt; [eapply gzl_errno_loc; exact MI2|].
  intros ms3b ->.
  rewrite ret_pc_even by (unfold PC_GZL_ERRNO_RET; lia).
  assert (C3_2 : rw_cells usegs m2 (bv_unsigned sp + -68) [C4 (wz (len0 - zlen acc))]).
  { eapply rw_cells_transport; [| exact MU2| exact WM2|].
    - eapply rw_cells_transport; [exact C3_0| exact MU1| exact WM1|].
      cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I].
    - cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I]. }
  assert (ER2 : rw_cells usegs m2 (bv_unsigned tp + -164) [C4 ev]).
  { eapply rw_cells_transport; [| exact MU2| exact WM2|].
    - eapply rw_cells_transport; [exact ER0| exact MU1| exact WM1|].
      cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I].
    - cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I]. }
  eapply implM_evt.
  { eapply gzl_errno0 with (A := A) (B := Bf + zlen acc) (L := len0 - zlen acc) (H := bv_unsigned sp + -68)
      (P := bv_unsigned tp + -164) (ev := ev);
      first [exact HAlo | exact C3_2 | exact ER2 | exact MI2 | exact HH4 | exact HP4 | exact HAal | lia]. }
  intros ms4 (m3 & -> & C3_3 & ER3 & MU3 & WM3 & MI3).
  (* what the two halves left, carried over the errno / [*have] stores *)
  assert (C1_3 : rw_cells usegs m3 (bv_unsigned sp + -144) (frlr jl acc)).
  { eapply rw_cells_transport; [| exact MU3| exact WM3|].
    - eapply rw_cells_transport; [exact C1| exact MU2| exact WM2|].
      cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I].
    - cbn [disjoint_from cells_size csize Nat.add]. split; [lia| split; [lia| exact I]]. }
  assert (ST3 : stk usegs m3 lo (bv_unsigned sp + -144)).
  { eapply stk_transport_disjoint; [| exact MU3| exact WM3|].
    - eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [lia| exact I].
    - cbn [disjoint_from]. split; [lia| split; [lia| exact I]]. }
  assert (Hgf3 : gzh st m3 A (Some g)).
  { eapply pg_gzf_away; [exact Hgf2| exact (pg_src g Her Hm)| exact MU3| exact WM3|].
    apply Forall_forall. intros [x y] Hxy.
    pose proof (proj1 (Forall_forall _ _) Hbl _ Hxy) as B1. pose proof (proj1 (Forall_forall _ _) TPd _ Hxy) as B2.
    cbn [fst snd] in B1, B2 |- *. cbn [disjoint_from]. split; [lia| split; [lia| exact I]]. }
  assert (MU03 : munch [(bv_unsigned sp - 144, bv_unsigned sp - 80); (bv_unsigned sp - 68, bv_unsigned sp - 64);
                        (bv_unsigned tp + -164, bv_unsigned tp + -160); (A, A + 136)] m0 m3).
  { eapply munch_trans; [eapply munch_trans|].
    - eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *.
      destruct Hx as (X1 & X2 & X3 & X4 & _). split; [lia| exact I].
    - eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *.
      destruct Hx as (X1 & X2 & X3 & X4 & _). split; [lia| exact I].
    - eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *.
      destruct Hx as (X1 & X2 & X3 & X4 & _). split; [lia| split; [lia| exact I]]. }
  assert (WM03 : wmono usegs m0 m3).
  { eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3]. }
  destruct (ld_entry acc st m0 m3 g jl Hinv0 FRK0 C1_3 ST3 C3_3 (ex_intro _ (wz 0) ER3) Hgf3 MU03 WM03 MI3)
    as [Hld3 Hfar3].
  assert (Hfar : forall a l, Bf <= a -> a + Z.of_nat (length l) <= Bf + len0 -> u8arr usegs m a l -> u8arr usegs m3 a l).
  { intros a l H1 H2 U. apply Hfar3; [exact H1| exact H2|].
    eapply u8arr_transport; [exact U| exact MU0| exact WM0|]. cbn [disjoint_from]. split; [destruct HBfs; lia| exact I]. }
  replace (wz (bv_unsigned (wz (bv_unsigned sp + -80)) + -64)) with (wz (bv_unsigned sp + -144))
    by (rewrite pg_sp'; f_equal; lia).
  pose proof (pg_copy_loop n KONT g acc gfuel [] st m3 rest) as LP.
  rewrite app_nil_r in LP. replace (Bf + zlen acc + zlen (@nil Z)) with (Bf + zlen acc) in LP by (unfold zlen; cbn; lia).
  apply LP; [exact Hld3| exact Hsz| exact Hl| change (zlen (@nil Z)) with 0; lia| | change (zlen (@nil Z)) with 0; lia|
             | exact Hpos| exact Hseek| exact Hfd| exact Hp0| exact Hfc].
  - apply Hfar; [lia| unfold gz_bytes; rewrite length_map; unfold zlen in *; lia| exact Hb].
  - apply Hfar; [lia| lia| exact Hu].
Qed.

(** A conditional of two machine predicates at a state, read branch by branch ([pg_prog]'s conclusion is the left
    form). *)
Lemma pg_if_app : forall (b : bool) (P1 P2 : machine_state -> Prop) (ms : machine_state),
  (if b then P1 else P2) ms -> if b then P1 ms else P2 ms.
Proof. intros b P1 P2 ms H. destruct b; exact H. Qed.

(** [how = GZIP], [n >= 2 * size]: n stored, next_out = buf, avail_out = n, gz_decomp(state) into the caller's buffer;
    on -1 gz_read returns 0, on 0 the progress update with n = x.have, x.have = 0 (n stored again). *)
Lemma pg_arm_gzip : forall n, pg_loopP n ->
  forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pg_inv st m g -> zlen acc < len0 ->
  u8arr usegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr usegs m (Bf + zlen acc) rest ->
  x_pos (g_x g) + (len0 - zlen acc) <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 ->
  x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  x_have (g_x g) = 0 -> (g_eof g = 0 \/ s_ain (g_strm g) <> 0) -> g_how g <> LOOK -> g_how g <> COPY ->
  g_size g * 2 <= len0 - zlen acc ->
  implM usegs (gz_read_loop gops gfuel (S n) g (len0 - zlen acc) acc) st
    (fun x s' ms' => evt usegs (Q (pr_fin x) s') ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (len0 - zlen acc)) (wz (Bf + zlen acc)) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs)).
Proof.
  intros n KONT g st m acc rest ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    Hinv Hl Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc Hh0 Hne HwL HwC Hbig.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  eapply pr_read_gzip; first [exact gret_mret | exact gbind_mbind | exact gunr_munr | idtac].
  1: lia. 1: exact Hh0. 1: exact Hne. 1: exact HwL. 1: exact HwC. 1: exact Hbig.
  laws.
  pose proof (pg_sepA st m g Hinv) as DA. unfold GZ_STATE_SIZE in DA.
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  (* n stored: to the GZIP arm *)
  pose proof Hinv as (_ & _ & [j0 FR0] & _ & Her0 & Hm0 & _).
  destruct (pg_stk st m g Hinv) as [STK0 MI0'].
  destruct (pg_rel st m g Hinv) as (nxt0 & inp0 & outp0 & skip0 & ni0 & no0 & ti0 & to0 & rst0 & ao0 & pad00 & pad10 &
    p10 & p20 & Hhead0 & Hzs0 & _ & _ & _ & _ & _ & _ & Hgok0 & _).
  destruct (Her0 g eq_refl Hm0) as (Hhow3 & _ & _ & _ & Heof01 & Hsz0 & Hain & _ & Hszw & Hwant & _).
  pose proof Hgok0 as (_ & _ & _ & _ & _ & Hsz31 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hain32 & _).
  assert (Ehow : g_how g = GZIP) by (unfold LOOK, COPY, GZIP in *; lia).
  assert (Hsz : g_size g <> 0).
  { intros E. destruct (Hsz0 E) as [_ EL]. rewrite Ehow in EL. unfold GZIP, LOOK in EL. lia. }
  assert (Hain' : 0 <= s_ain (g_strm g) < 2 ^ 30).
  { destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E]; [lia|].
    destruct (Hain E) as (off & _ & Hoff & Hoff2). destruct Hszw as [Sz|Sz]; lia. }
  assert (Hsz2 : 0 < g_size g /\ 2 * g_size g < 2 ^ 31) by (destruct Hszw as [Sz|Sz]; lia).
  pose proof Hhead0 as GH00. rewrite Hh0 in GH00.
  eapply implM_evt.
  { eapply grmg_to_gzip_a with (A := A) (lo := lo) (eof := g_eof g) (ain := s_ain (g_strm g));
      first [exact HAlo | exact (ex_intro _ j0 FR0) | exact GH00 | exact Hzs0 | exact MI0' | exact Hne | exact HwL
            | exact HwC | lia | (rewrite Ehow; unfold GZIP; lia)]. }
  intros ms0 (b1' & b2' & b3' & m0 & -> & FRK0 & MU0 & WM0 & MI0).
  pose proof (pg_inv_fstore st m m0 g Hinv MU0 WM0 MI0 (grd_framek_frame _ _ _ _ _ _ _ _ _ _ _ FRK0)) as Hinv0.
  assert (Hb0 : u8arr usegs m0 Bf (gz_bytes acc)).
  { eapply u8arr_transport; [exact Hb| exact MU0| exact WM0|]. cbn [disjoint_from]. split; [|exact I].
    unfold gz_bytes. rewrite length_map. unfold zlen in *. destruct HBfs; lia. }
  assert (Hu0 : u8arr usegs m0 (Bf + zlen acc) rest).
  { eapply u8arr_transport; [exact Hu| exact MU0| exact WM0|]. cbn [disjoint_from]. split; [|exact I].
    destruct HBfs; lia. }
  clear Hinv Hb Hu Hhead0 GH00 Hzs0 FR0 STK0 MI0'.
  (* the GZIP arm, at m0 *)
  pose proof Hinv0 as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m0 g Hinv0) as [STK MI].
  destruct (pg_rel st m0 g Hinv0) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA' & HA63 & Hsrcx & Esk).
  set (L := len0 - zlen acc) in *.
  set (Bo := Bf + zlen acc) in *.
  assert (EL : L = len0 - zlen acc) by reflexivity. assert (EB : Bo = Bf + zlen acc) by reflexivity.
  (* next_out = buf, avail_out = n, to gz_decomp *)
  eapply implM_evt.
  { eapply grmg_to_gzip_b with (A := A) (len := L) (buf := Bo) (got := zlen acc) (ain := s_ain (g_strm g));
      first [exact HAlo | exact Hhead | exact Hzs | exact MI | lia | (unfold Bo, L; lia)]. }
  intros ms1 (m1 & -> & GH1 & ZP1 & MU1 & WM1 & MI1).
  assert (MU1h : munch [(A, A + 184)] m0 m1)
    by (exact (pg_munch_A m0 m1 (A + 136) (A + 184) ltac:(lia) ltac:(lia) MU1)).
  (* the handle with avail_out = n at m1 *)
  set (ga := set_aout L g).
  assert (Hk32 : 0 <= L < 2 ^ 32) by (unfold L; lia).
  assert (Hgf2 : gzh st m1 A (Some ga)).
  { refine (pg_rel_hd st m0 m1 g ga A nxt nxt inp outp (g_start g) skip skip ni no Bo ti to (g_how g)
              (g_eof g) (g_eof g) (g_past g) (g_past g) rst ao L pad0 pad1 p1 p2 Hfile
              (pr_aout_ok g L Hgok Hm Hk32) HA' HA63 Hfields Hmem Hz Hdisj Hrng Hsrcx MU1h WM1 _ _
              (pr_aout_fields addr g L inp outp nxt (g_start g) skip ni no (g_how g) (g_eof g) (g_past g) rst ao Bo L
                 Hfields Hm)
              eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    - exact GH1.
    - exact ZP1. }
  assert (Hera : gz_erG (Some ga)) by (exact (pr_aout_er g L Her)).
  assert (Hrok2 : rd_okG rd_file (Some ga) st) by exact (pg_rd_same g ga st Hrok eq_refl eq_refl).
  assert (FR1 : grd_frame m1 sp ra s0 s1 s2 s3 s4 s5 s6).
  { exists j. apply (pa_rw_cells_eq usegs m0 m1 _ _ FR). intros x Hx. apply MU1. cbn in Hx. cbn [outside].
    split; [lia| exact I]. }
  pose proof (pg_inv_head st m0 m1 g ga Hinv0 MU1h WM1 MI1 FR1 Hgf2 Hera Hm Hrok2 eq_refl) as Hinv1.
  pose proof Hinv1 as (Henv1 & _).
  (* gz_read's frame with its n cell, carried along (the n store after gz_decomp goes over it) *)
  destruct FRK0 as [jk FRk0].
  pose proof FRk0 as FRk1.
  eapply rw_cells_transport in FRk1;
    [| exact MU1| exact WM1| cbn [disjoint_from cells_size csize Nat.add]; split; [lia| exact I]].
  assert (Hcl80 : client c st (wz (bv_unsigned sp + -80)) Bf len0) by (eapply CLSP; [exact Hcl| rewrite pg_sp'; lia]).
  assert (Hu1 : u8arr usegs m1 Bo rest).
  { eapply u8arr_transport; [exact Hu0| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [|exact I].
    unfold Bo, L in *. lia. }
  (* gz_decomp(state), into [Bo, Bo + n) *)
  assert (Eao : s_aout (g_strm ga) = L) by reflexivity.
  assert (Ehow2 : g_how ga = GZIP) by exact Ehow.
  assert (Haout2 : 0 < s_aout (g_strm ga) < 2 ^ 31) by (rewrite Eao; unfold L; lia).
  assert (Hoff2 : true = true -> buf_offimg ga Bo).
  { intros _. unfold buf_offimg. rewrite Eao. unfold rd_offimgN in HBimg. unfold Bo, L. lia. }
  pose proof (DECOMPC ga A Bo Ehow2 Haout2 Hoff2) as DC. unfold gz_contract, call_contract in DC.
  eapply implM_mono.
  { change (wz GZ_DECOMP_G) with (wz (gzio_pc_u FGz_decomp)).
    eapply DC; [exact Henv1| | rewrite pg_sp'; lia| exact pg_sp_mod| exact Hfc].
    cbv beta. split; [unfold rd_liveG; exact (conj (conj Hgf2 eq_refl) (conj Hm (conj Hera Hrok2)))|].
    split; [|split; [intros C; discriminate C|]].
    - rewrite Eao. exact (pr_zs_out m1 _ _ _ _ _ _ _ _ _ ZP1).
    - intros _. unfold rd_bufG. rewrite Eao. split; [unfold Bo; lia|]. split; [unfold Bo, L; lia|].
      split; [apply (CLSUB c st _ Bf len0); [exact Hcl80| unfold Bo; lia| unfold L; lia| unfold Bo, L; lia]|].
      exists rest. split; [exact Hrl| exact Hu1]. }
  intros [[gb accb] rb] s' ms' Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & _ & Hres).
  destruct Hres as (Ec0 & Hr & Hmb & _ & Hwd & Hposb & Hbb & _ & Hhv).
  cbn [fst snd] in Ec0, Hr, Hmb, Hwd, Hposb, Hbb, Hhv, Henv2, Hfr2.
  rewrite ret_pc_even by (unfold PC_GRZ_RET; lia).
  subst c0. rewrite pa_gzw_wz. cbv beta. cbn [fst snd].
  destruct (Hwd eq_refl) as [Hw4 Hclz].
  destruct (Hbb eq_refl) as [Hbytes Harr0].
  destruct (Hhv eq_refl) as [Ehv Hkl0].
  assert (Hkl : zlen accb <= L) by exact Hkl0.
  assert (Harr : rd_arrG usegs m2 Bo L) by exact Harr0.
  destruct Harr as (bsb & Hbsl & Ubs).
  assert (Hposb' : same_posG g gb) by exact Hposb.
  destruct Hposb' as (Ep & Es & Ek & Ef).
  assert (Hzk : 0 <= zlen accb) by (unfold zlen; lia).
  assert (Hfr2' : frame c st s' m1 m2 (wz (bv_unsigned sp + -80)) [(Bo, Bo + L)]) by exact Hfr2.
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  rewrite Ehv. rewrite Ehv in Hw4.
  (* the frame, the saved registers, the caller's buffer; the handle only once x.have = 0 is stored *)
  destruct (pg_decomp_ret0 st s' m1 m2 ga Bo L Hinv1 Hfr2' ltac:(unfold Bo; lia) ltac:(unfold Bo, L; lia)
              ltac:(unfold L; lia)) as (Hfr2E & FR2 & Hcl2 & Hkeep).
  assert (FRK2 : grd_framek m2 sp ra s0 s1 s2 s3 s4 s5 s6 L).
  { exists jk. apply (pa_rw_cells_eq usegs m1 m2 _ _ FRk1). intros x Hx. cbn in Hx.
    eapply Labove; [exact Hfr2'| rewrite pg_sp'; lia|]. cbn [outside]. split; [| exact I].
    unfold Bo, L. destruct HBfs as [HB1|HB1]; lia. }
  (* the caller's bytes before [Bo] *)
  assert (Hb2 : u8arr usegs m2 Bf (gz_bytes acc)).
  { assert (Hb1 : u8arr usegs m1 Bf (gz_bytes acc)).
    { eapply u8arr_transport; [exact Hb0| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [|exact I].
      unfold gz_bytes. rewrite length_map. unfold zlen in *. lia. }
    apply (GzCall.u8arr_agree usegs m1 m2 _ _ Hb1). intros x Hx. apply Hkeep.
    unfold gz_bytes in Hx. rewrite length_map in Hx. unfold Bo, zlen in *. lia. }
  (* the buffer: [acc ++ accb], then the rest of the bytes gz_decomp left *)
  assert (Hsp1 : 0 <= zlen accb <= Z.of_nat (length bsb)) by lia.
  destruct (pg_u8arr_split m2 Bo bsb (zlen accb) Ubs Hsp1) as [_ Urest].
  assert (Udel : u8arr usegs m2 Bo (gz_bytes accb)).
  { split; [exact Hbytes|]. destruct Ubs as [_ Wbs]. rewrite Hbsl in Wbs.
    assert (Hsp2 : 0 <= zlen accb <= L) by lia.
    destruct (pg_wr_at_split m2 Bo L (zlen accb) Wbs Hsp2) as [W1 _].
    unfold gz_bytes. rewrite length_map. unfold zlen in W1. exact W1. }
  assert (Hb3 : u8arr usegs m2 Bf (gz_bytes (acc ++ accb))).
  { rewrite GzComp.gzbytes_app. apply pg_u8arr_app; [exact Hb2|].
    replace (Bf + Z.of_nat (length (gz_bytes acc))) with Bo by (unfold Bo, gz_bytes, zlen; rewrite length_map; lia).
    exact Udel. }
  set (gX := set_have 0 gb).
  (* after x.have = 0 and n are stored: the handle [gX] (gz_decomp's clause for that store), the invariant, the
     buffer *)
  assert (AFT : forall m3 m4, munch [(A, A + 4)] m2 m3 -> wmono usegs m2 m3 -> mem_inv usegs m3 ->
            rw_cells usegs m3 A [C4 (wz 0)] ->
            munch [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m3 m4 -> wmono usegs m3 m4 -> mem_inv usegs m4 ->
            grd_frame m4 sp ra s0 s1 s2 s3 s4 s5 s6 ->
            pg_inv s' m4 gX /\ u8arr usegs m4 Bf (gz_bytes (acc ++ accb))
            /\ u8arr usegs m4 (Bf + zlen acc + zlen accb) (skipn (Z.to_nat (zlen accb)) bsb)).
  { intros m3 m4 MU3 WM3 MI3 GH3 MU4 WM4 MI4 FR4.
    assert (B3 : bytes_at usegs m3 A (le4 (wz 0))).
    { destruct GH3 as [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. }
    destruct (Hclz m3 ltac:(intros a Ha; apply MU3; cbn [outside]; split; [lia| exact I]) B3)
      as (Hgf3 & Her3 & Hrok3).
    assert (MU3' : munch [(A, A + 184)] m2 m3).
    { eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [lia| exact I]. }
    assert (FR3 : grd_frame m3 sp ra s0 s1 s2 s3 s4 s5 s6).
    { destruct FR2 as [j2 FR2']. exists j2. apply (pa_rw_cells_eq usegs m2 m3 _ _ FR2'). intros x Hx. apply MU3.
      cbn in Hx. cbn [outside]. split; [lia| exact I]. }
    pose proof Hgf3 as [[Hfile3 _] _].
    pose proof (pg_inv_after0 s' m2 m3 gb gX Henv2 Hfr2E Hcl2 Hfile3 MU3' WM3 MI3 FR3 Hgf3 Her3 Hmb Hrok3 eq_refl)
      as Hinv3.
    split; [exact (pg_inv_fstore s' m3 m4 gX Hinv3 MU4 WM4 MI4 FR4)|].
    split.
    - eapply u8arr_transport; [| exact MU4| exact WM4|].
      + eapply u8arr_transport; [exact Hb3| exact MU3| exact WM3|]. cbn [disjoint_from]. split; [|exact I].
        unfold gz_bytes. rewrite length_map, length_app. unfold zlen in *. lia.
      + cbn [disjoint_from]. split; [|exact I]. unfold gz_bytes. rewrite length_map, length_app. unfold zlen in *.
        destruct HBfs; lia.
    - replace (Bf + zlen acc + zlen accb) with (Bo + zlen accb) by (unfold Bo; lia).
      eapply u8arr_transport; [| exact MU4| exact WM4|].
      + eapply u8arr_transport; [exact Urest| exact MU3| exact WM3|]. cbn [disjoint_from]. split; [|exact I].
        rewrite length_skipn. unfold Bo, L in *. lia.
      + cbn [disjoint_from]. split; [|exact I]. rewrite length_skipn. destruct HBfs; unfold Bo, L in *; lia. }
  assert (Ep' : x_pos (g_x gX) = x_pos (g_x g)) by exact Ep.
  (* x.have read and cleared, n stored, the progress update with gz_decomp's result as the flag *)
  match goal with |- (if ?cc then evt usegs ?X ?ms0 else implM usegs ?Y ?s0 ?Z ?ms0) =>
    cut (evt usegs (fun ms' => if cc then X ms' else implM usegs Y s0 Z ms') ms0);
    [destruct cc; [exact (fun H => H)| intros H; apply pg_implM_of_evt; exact H]|] end.
  eapply evt_cut.
  { eapply grz_ret_aW with (A := A) (len := L) (buf := Bo) (got := zlen acc) (r := rb) (have := zlen accb);
      first [exact HAlo | exact Hw4 | exact MI2 | lia | (unfold L in *; lia)]. }
  intros ms3 (m3 & -> & GH3 & MU3 & WM3 & MI3).
  assert (FRK3 : grd_framek m3 sp ra s0 s1 s2 s3 s4 s5 s6 L).
  { destruct FRK2 as [jk2 FRk2]. exists jk2. eapply rw_cells_transport; [exact FRk2| exact MU3| exact WM3|].
    cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I]. }
  eapply evt_cut.
  { eapply grz_ret_b with (A := A) (lo := lo) (len := L) (buf := Bo) (got := zlen acc) (r := rb) (k := zlen accb)
      (k0 := L);
      first [exact HAlo | exact FRK3 | exact MI3 | lia | (unfold L in *; lia)]. }
  intros ms4 (m4 & -> & FRK4 & MU4 & WM4 & MI4).
  destruct (AFT m3 m4 MU3 WM3 MI3 GH3 MU4 WM4 MI4 (grd_framek_frame _ _ _ _ _ _ _ _ _ _ _ FRK4))
    as (Hinv4 & Hb4 & Hu4).
  apply evt_done. cbv beta. apply pg_if_app.
  eapply (pg_prog n KONT gX s' m4 acc accb (skipn (Z.to_nat (zlen accb)) bsb) rb);
    [exact Hinv4| exact Hr| unfold L in *; lia| exact Hl| exact Hb4| rewrite length_skipn; unfold L in *; lia| exact Hu4|
     rewrite Ep'; exact Hpos| exact (eq_trans Es Hseek)| exact (eq_trans Ef Hfd)| rewrite Ep'; exact Hp0| exact Hfc2].
Qed.
(** gz_error(state, Z_BUF_ERROR, "unexpected end of file") at the end of the input (eof = 1, nothing pending in [in],
    [out] empty, how = GZIP), returning to [R0] inside gz_read's frame: the invariant for the handle gz_error leaves,
    at [g]'s position, [out] still empty, the caller's buffer untouched. *)
Lemma pg_err : forall (R0 : Z) (g : G) (st : St) (m : mem)
    (s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (K : G -> St -> machine_state -> Prop),
  pg_inv st m g -> g_how g = GZIP -> g_eof g = 1 -> s_ain (g_strm g) = 0 -> x_have (g_x g) = 0 -> frm0 fc ->
  0 <= R0 < 2 ^ 64 -> R0 mod 2 = 0 ->
  (forall (g' : G) (st1 : St) (m1 : mem)
          (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F1 : bvmap 5 word) (fc1 : bv 32),
     pg_inv st1 m1 g' -> frm0 fc1 -> x_have (g_x g') = 0 -> same_posG g g' -> g_eof g' = g_eof g ->
     (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m1 x = m x) ->
     K g' st1
       (MS (mkR (wz R0) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7
                s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F1 (wz R0) fc1 None m1 (seg_rom usegs))) ->
  implM usegs (gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)) st K
    (MS (mkR (wz R0) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) s1v (wz A) (wz (-5)) (wz GRD_MSG_EOF)
             a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F (wz GZ_ERROR_FN) fc None m
        (seg_rom usegs)).
Proof. laws.
  intros R0 g st m s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc K
    INV Ehow Heof1 Eain Hhv0 Hfc HR64 HR KK.
  pose proof INV as (Henv & Hfr & [j FR] & Hgz & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g INV) as [STK MI].
  pose proof pg_sp' as Hspi. pose proof pg_sp_mod as Hsp80.
  destruct (pg_rel st m g INV) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA' & HA63 & Hsrc & Esk).
  pose proof (Her g eq_refl) as Her0.
  destruct (Her0 Hm) as (_ & _ & _ & _ & _ & Hsz0 & _ & _ & _ & _ & _ & _ & _ & _ & Hmok & Hout & _).
  assert (Hsz : g_size g <> 0).
  { intros E. destruct (Hsz0 E) as [_ EL]. rewrite Ehow in EL. unfold GZIP, LOOK in EL. lia. }
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinterr & _ & _ & _ & _ & _ &
                      Hpc & Hplen & _).
  pose proof (MgU.GzR.PAvailG.own_err_perm dblocks iblocks g Hsz) as HOperm.
  assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (own_err g)).
  { unfold MgU.GzR.PAvailG.own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (MgU.GzR.PAvailG.own_err_sep addr dblocks iblocks g Hsz Hdisj) as HOdisj.
  assert (Hmsgr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs Em.
    pose proof (proj1 (Forall_forall _ _) Hrng (addr p, addr p + (zlen bs + 1))
                  (in_gzfp_owned addr dblocks iblocks g _
                     (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs Em))))
      as H.
    cbn [fst snd] in H. unfold zlen in H. lia. }
  assert (Hpath : cstr usegs m (addr (fst (g_path g))) (snd (g_path g))).
  { pose proof Hmem as (_ & _ & _ & Hp & _). split; [exact (proj1 Hp)| exact Hpc]. }
  assert (Hine : in_int Z_BUF_ERROR) by (unfold in_int, Z_BUF_ERROR; lia).
  assert (HAg : 0 < addr (g_self g)) by (rewrite <- Hfile; exact HA0).
  assert (HAg63 : addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63) by (rewrite <- Hfile; exact HA63).
  pose proof (GZERR g Z_BUF_ERROR (Some msg_unexpected_eof) GRD_MSG_EOF (own_err g) nxt inp outp
                (g_start g) skip (g_how g) (g_eof g) (g_past g) rst pad0 pad1 Hine Hinterr HAg HAg63 Hplen Hpin HOdisj
                Hmok Hmsgr) as GE.
  cbv zeta in GE. unfold call_contract in GE.
  change (wz GZ_ERROR_FN) with (wz (gzio_pc_u FGz_error)).
  assert (Henv' : env c st m ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ own_err g)
                    (wz (bv_unsigned sp + -80)) tp lo).
  { eapply Lperm; [exact HOperm| exact Henv]. }
  destruct (MgU.GzR.PDecompGS.pfd_lit_eof m MI) as (Lc & Lro & Lsl).
  eapply implM_mono.
  { eapply GE; [exact Henv' | | rewrite Hspi; lia | exact Hsp80 | exact Hfc].
    cbv beta. split; [|split; [|split; [|split]]].
    - rewrite <- Hfile. exact Hhead.
    - exact Hpath.
    - rewrite <- Hfile. reflexivity.
    - rewrite pa_gzw_wz. reflexivity.
    - split; [exact Lc|]. split; [exact Lro|]. split; [vm_compute; discriminate|].
      split; [reflexivity| intros _; exact Lsl]. }
  intros g' s' ms' Hp. unfold gz_post in Hp.
  destruct Hp as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F' & fc' & m' & -> &
                  Hfc' & Henv2 & Hfr2 & Hk2 & (Her2 & Hmok2 & Hhead2 & Hmsg2)).
  rewrite (ret_pc_even R0 HR64 HR).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  destruct Her2 as (h & e' & mg & Eg' & He' & Hh'). subst g'.
  assert (Eh0 : h = 0) by (destruct Hh' as [E|E]; [exact E| rewrite E; exact Hhv0]).
  assert (KA : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE)
                  ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE)
                   :: fp_of addr (own_err g)))
    by (left; rewrite Hfile; reflexivity).
  assert (KPe : keeps usegs (MgU.GzR.PFetchGR.kept_erro addr dblocks iblocks g) m m').
  { eapply keeps_sub; [exact Hk2|]. apply not_outside_sub. constructor.
    + exists (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
      cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). right. apply in_fp.
      unfold MgU.GzR.PAvailG.own_err. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
      apply in_or_app. right. apply in_or_app. right. exact Hpn. }
  pose proof Hfields as (_ & Hfo & _). destruct (Hfo (conj Hsz (or_introl Hm))) as (po' & Epo' & Eoutp).
  assert (Hout_e : In (po', zlen (b_data (g_out g))) (own_err g)).
  { unfold own_err, buf_allocs. rewrite Epo'. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
  pose proof (in_fp addr _ _ Hout_e) as Hoi. cbn [fst snd] in Hoi.
  assert (U2 : u8arr usegs m' outp (gz_bytes (b_data (g_out g)))).
  { pose proof Hmem as (_ & Hou & _). specialize (Hou (conj Hsz (or_introl Hm))).
    apply (GzCall.u8arr_agree usegs m m' _ _ Hou).
    eapply keeps_agree_iv; [exact Hk2| right; exact Hoi| lia|].
    unfold gz_bytes, zlen. rewrite length_map. lia. }
  assert (ZP2 : rw_cells usegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { eapply pa_keeps_cells; [exact Hzs| exact Hk2| exact KA| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  assert (Henv3 : env c s' m' (own (Some (set_msg mg (set_err e' (set_have h g))))) (wz (bv_unsigned sp + -80)) tp lo).
  { rewrite MgU.GzR.PDecompGS.gerro_same in Henv2 |- *.
    eapply Lperm; [exact (MgU.GzR.PFetchGR.gerro_perm dblocks iblocks g h e' mg _ Hsz eq_refl)| exact Henv2]. }
  assert (Hgf3 : gzh s' m' A (Some (set_msg mg (set_err e' (set_have h g))))).
  { split.
    - split; [exact Hfile|]. rewrite Hfile in ZP2, Hz |- *. rewrite MgU.GzR.PDecompGS.gerro_same in Hhead2 |- *.
      apply (MgU.GzR.PFetchGR.gerro_rel_h usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m' g h e' mg
               (b_data (g_out g)) nxt inp outp (g_start g) skip ni no ti to (g_how g) (g_eof g) (g_past g) rst ao pad0
               pad1 p1 p2);
        first [exact Hh' | exact Hfields | exact Hmem | exact Hz | exact Hdisj | exact Hrng | exact ZP2 | exact Hm
               | exact Hsz | exact Hsrc | exact KPe | exact U2 | reflexivity | exact Hhead2 | idtac].
      intros p bs Em. exact (Hmsg2 p bs Em).
    - intros g1 E. injection E as <-. split; [| split; assumption].
      apply MgU.GzR.PDecompGS.pfd_ok_err; [exact Hgok| exact Hh'|].
      destruct He' as [-> | ->]; unfold in_int, Z_BUF_ERROR, Z_MEM_ERROR; lia. }
  assert (Her3 : gz_erG (Some (set_msg mg (set_err e' (set_have h g))))).
  { intros g1 E. injection E as <-. rewrite MgU.GzR.PDecompGS.gerro_same.
    apply MgU.GzR.PFetchGR.gerro_er_h; [exact Her0| exact Hm| | | exact Hh'| | exact Hout].
    + destruct He' as [-> | ->]; [left| right; left]; reflexivity.
    + intros _. exact (conj Heof1 (conj Eain Ehow)).
    + rewrite <- MgU.GzR.PDecompGS.gerro_same. exact Hmok2. }
  assert (Hrok3 : rd_okG rd_file (Some (set_msg mg (set_err e' (set_have h g)))) s').
  { intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)). }
  destruct (pg_fetch_ret st s' m m' g (set_msg mg (set_err e' (set_have h g))) INV Hfr2 Henv3 Hgf3 Her3 Hm Hrok3)
    as [T2 Hagree].
  eapply KK; [exact T2| exact Hfc'| exact Eh0| | reflexivity| exact Hagree].
  split; [reflexivity| split; [reflexivity| split; reflexivity]].
Qed.


(** The exit after the end-of-input arm (1.4: bytes still wanted and eof set are known there): past = 1, then the
    return with [got = zlen acc]. *)
Lemma pg_exit2_at : forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (lft : Z)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pg_inv st m g -> lft = len0 - zlen acc -> 0 < lft -> g_eof g <> 0 ->
  u8arr usegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = lft -> u8arr usegs m (Bf + zlen acc) rest ->
  x_pos (g_x g) + lft <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) ->
  frm0 fc ->
  evt usegs (Q (pr_fin (g, acc, lft)) st)
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz lft) (wz (Bf + zlen acc)) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_EXIT2) fc None m (seg_rom usegs)).
Proof.
  intros g st m acc rest lft ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    Hinv Elft Hl0 E0 Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  assert (L0 : lft <> 0) by lia.
  pose proof (pg_sepA st m g Hinv) as DA.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  destruct (pg_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA' & HA63 & Hsrc & Esk).
  pose proof Hgok as (_ & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & Ok11 & _).
  unfold in_int in Ok11.
  unfold pr_fin. cbn [fst snd].
  replace (negb (lft =? 0) && negb (g_eof g =? 0)) with true
    by (rewrite (proj2 (Z.eqb_neq _ _) L0), (proj2 (Z.eqb_neq _ _) E0); reflexivity).
  cbv iota.
  eapply evt_mono.
  { eapply grm_exit2_past with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (len := lft)
      (got := zlen acc);
      first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | exact E0 | lia]. }
  intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & GH2).
  assert (MU2' : munch [(A, A + 184)] m m2) by (exact (pg_munch_A m m2 A (A + 136) ltac:(lia) ltac:(lia) MU2)).
  eapply (pg_exit st m m2 g (set_past 1 g) acc); [exact Hinv| exact MU2'| exact WM2| exact MI2| |
                                                 exact (pr_past_er g Her)|
                                                 exact (pg_rd_same g (set_past 1 g) st Hrok eq_refl eq_refl)| reflexivity|
                                                 | exact Hm| rewrite (pg_used0 (set_past 1 g) Hseek);
                                                 cbn [set_past g_x x_pos]; lia| lia| | exact Hfd| exact Hp0| exact Hfc].
  + refine (pg_rel_hd st m m2 g (set_past 1 g) A nxt nxt inp outp (g_start g) skip skip ni no no ti to (g_how g)
              (g_eof g) (g_eof g) (g_past g) 1 rst ao ao pad0 pad1 p1 p2 Hfile (pr_past_ok g Hgok) HA' HA63 Hfields
              Hmem Hz Hdisj Hrng Hsrc MU2' WM2 GH2 _
              (pr_past_fields addr g inp outp nxt (g_start g) skip ni no (g_how g) (g_eof g) (g_past g) rst ao
                 Hfields Hm)
              eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    change (s_ain (g_strm (set_past 1 g))) with (s_ain (g_strm g)).
    eapply rw_cells_transport; [exact Hzs| exact MU2| exact WM2|].
    cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia.
  + eapply bytes_at_transport; [exact (proj1 Hb)| exact MU2|]. cbn [disjoint_from]. split; [|exact I].
    unfold gz_bytes. rewrite length_map. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
  + exists (gz_bytes acc ++ rest).
    split; [unfold gz_bytes; rewrite length_app, length_map; unfold zlen in *; lia|].
    apply pg_u8arr_app.
    * eapply u8arr_transport; [exact Hb| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [|exact I].
      unfold gz_bytes. rewrite length_map. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
    * unfold gz_bytes. rewrite length_map. eapply u8arr_transport; [exact Hu| exact MU2| exact WM2|].
      cbn [disjoint_from]. split; [|exact I]. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
Qed.

(** [out] empty, not at the end, how LOOK or a small len: n stored, gz_fetch, then the copy loop again (0, or -1 with
    bytes left in [out]) or the exit (-1 with [out] empty). *)
Lemma pg_arm_fetch : forall n, pg_loopP n ->
  forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pg_inv st m g -> zlen acc < len0 ->
  u8arr usegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr usegs m (Bf + zlen acc) rest ->
  x_pos (g_x g) + (len0 - zlen acc) <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 ->
  x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  x_have (g_x g) = 0 -> (g_eof g = 0 \/ s_ain (g_strm g) <> 0) ->
  (g_how g = LOOK \/ len0 - zlen acc < g_size g * 2) ->
  implM usegs (gz_read_loop gops gfuel (S n) g (len0 - zlen acc) acc) st
    (fun x s' ms' => evt usegs (Q (pr_fin x) s') ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (len0 - zlen acc)) (wz (Bf + zlen acc)) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs)).
Proof.
  intros n KONT g st m acc rest ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    Hinv Hl Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc Hh0 Hne Hw.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  eapply pr_read_fetch; first [exact gret_mret | exact gbind_mbind | exact gunr_munr | idtac].
  1: lia. 1: exact Hh0. 1: exact Hne. 1: exact Hw.
  laws.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  destruct (pg_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA' & HA63 & Hsrcx & Esk).
  destruct (Her g eq_refl Hm) as (Hhow3 & _ & _ & _ & Heof01 & _ & Hain & _ & Hszw & Hwant & _).
  pose proof Hgok as (_ & _ & _ & _ & _ & Hsz31 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hain32 & _).
  assert (Hain' : 0 <= s_ain (g_strm g) < 2 ^ 30).
  { destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E]; [lia|].
    destruct (Hain E) as (off & _ & Hoff & Hoff2). destruct Hszw as [Sz|Sz]; lia. }
  assert (Hsz2 : 0 <= g_size g /\ 2 * g_size g < 2 ^ 31) by (destruct Hszw as [Sz|Sz]; lia).
  unfold LOOK, COPY, GZIP in Hhow3.
  (* the n store leaves the caller's buffer *)
  assert (Hcf : forall m1, munch [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m m1 -> wmono usegs m m1 ->
            forall a l, Bf <= a -> a + Z.of_nat (length l) <= Bf + len0 -> u8arr usegs m a l -> u8arr usegs m1 a l).
  { intros m1 MU1 WM1 a l H1 H2 U. eapply u8arr_transport; [exact U| exact MU1| exact WM1|]. cbn [disjoint_from].
    split; [destruct HBfs; lia| exact I]. }
  assert (Lb : Z.of_nat (length (gz_bytes acc)) = zlen acc) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  pose proof Hhead as GH0. rewrite Hh0 in GH0.
  (* n stored, gz_fetch *)
  eapply implM_evt.
  { eapply grm_to_fetch with (A := A) (lo := lo) (eof := g_eof g) (ain := s_ain (g_strm g));
      first [exact HAlo | exact (ex_intro _ j FR) | exact GH0 | exact Hzs | exact MI | exact Hne | lia
            | (unfold LOOK in Hw; lia)]. }
  intros ms1 (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & FRK1 & MU1 & WM1 & MI1).
  pose proof (pg_inv_fstore st m m1 g Hinv MU1 WM1 MI1 (grd_framek_frame _ _ _ _ _ _ _ _ _ _ _ FRK1)) as Hinv1.
  pose proof (Hcf m1 MU1 WM1 Bf (gz_bytes acc) ltac:(lia) ltac:(lia) Hb) as Hb1.
  pose proof (Hcf m1 MU1 WM1 (Bf + zlen acc) rest ltac:(lia) ltac:(lia) Hu) as Hu1.
  pose proof Hinv1 as (Henv1 & _ & _ & Hgf1' & _).
  pose proof (FETCHC g A Hh0) as FC. unfold gz_contract, call_contract in FC.
  eapply implM_mono.
  { change (wz GZ_FETCH) with (wz (gzio_pc_u FGz_fetch)).
    eapply FC; [exact Henv1| cbv beta; unfold rd_liveG; exact (conj (conj Hgf1' eq_refl) (conj Hm (conj Her Hrok)))|
                rewrite pg_sp'; lia| exact pg_sp_mod| exact Hfc]. }
  intros [g1 r1] st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
  destruct Hres as [(Ec0 & Hr & Hm1 & Hgf1 & Her1 & Hrok1) [Hpos1 _]].
  cbn [fst snd] in Ec0, Hr, Hm1, Hgf1, Her1, Hrok1, Hpos1.
  rewrite ret_pc_even by (unfold PC_GRD_MFETCH; lia).
  destruct (pg_fetch_ret st st2 m1 m2 g g1 Hinv1 Hfr2 Henv2 Hgf1 Her1 Hm1 Hrok1) as [Hinv2 Hagree].
  assert (Hb2 : u8arr usegs m2 Bf (gz_bytes acc)).
  { eapply (GzCall.u8arr_agree usegs); [exact Hb1|]. intros x Hx. apply Hagree.
    unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
  assert (Hu2 : u8arr usegs m2 (Bf + zlen acc) rest).
  { eapply (GzCall.u8arr_agree usegs); [exact Hu1|]. intros x Hx. apply Hagree. lia. }
  subst c0. rewrite pa_gzw_wz. cbv beta. cbn [fst snd].
  destruct Hr as [Er|Er]; subst r1.
  - (* gz_fetch returned 0: the copy loop again *)
    change (0 =? -1) with false. cbn [andb]. cbv iota.
    eapply implM_evt; [eapply grm_fetch_ok; first [exact HAlo | exact HAal | lia]|]. intros ms3 ->.
    apply (KONT g1 st2 m2 acc rest); [exact Hinv2| exact Hl| exact Hb2| exact Hrl| exact Hu2|
                rewrite (proj1 Hpos1); exact Hpos| rewrite (proj1 (proj2 Hpos1)); exact Hseek|
                rewrite (pg_same_fd g g1 Hpos1); exact Hfd| rewrite (proj1 Hpos1); exact Hp0| exact Hfc2].
  - (* gz_fetch failed *)
    change (-1 =? -1) with true. cbn [andb].
    destruct (pg_stk st2 m2 g1 Hinv2) as [STK2 MI2].
    destruct (pg_rel st2 m2 g1 Hinv2) as (nxt2 & inp2 & outp2 & skip2 & ni2 & no2 & ti2 & to2 & rst2 & ao2 & q0 & q1 &
      r1 & r2 & Hhead2 & _ & _ & _ & _ & _ & _ & _ & Hgok2 & _).
    pose proof Hgok2 as (Ok1 & _).
    destruct (Z.eqb_spec (x_have (g_x g1)) 0) as [E0|E0].
    + (* and left no output: the exit test (the bytes still wanted stay wanted) *)
      cbv iota.
      pose proof Hhead2 as GH2. rewrite E0 in GH2.
      eapply evt_mono.
      { eapply grm_fetch_m1_none with (A := A) (nxt := nxt2);
          first [exact HAlo | exact HAal | exact GH2 | exact MI2 | lia]. }
      intros ms3 (a0' & ->). cbv beta.
      eapply (pg_exit_at g1 st2 m2 acc rest (len0 - zlen acc));
        [exact Hinv2| reflexivity| lia| exact Hb2| exact Hrl| exact Hu2|
         rewrite (proj1 Hpos1); exact Hpos| rewrite (proj1 (proj2 Hpos1)); exact Hseek|
         rewrite (pg_same_fd g g1 Hpos1); exact Hfd| rewrite (proj1 Hpos1); exact Hp0| exact Hfc2].
    + (* but left output (1.4: it is delivered first): the copy loop again *)
      cbv iota.
      eapply implM_evt.
      { eapply grm_fetch_m1_have with (A := A) (have := x_have (g_x g1)) (nxt := nxt2);
          first [exact HAlo | exact HAal | exact Hhead2 | exact MI2 | lia]. }
      intros ms3 (a0' & ->).
      apply (KONT g1 st2 m2 acc rest); [exact Hinv2| exact Hl| exact Hb2| exact Hrl| exact Hu2|
                  rewrite (proj1 Hpos1); exact Hpos| rewrite (proj1 (proj2 Hpos1)); exact Hseek|
                  rewrite (pg_same_fd g g1 Hpos1); exact Hfd| rewrite (proj1 Hpos1); exact Hp0| exact Hfc2].
Qed.

(** [out] empty at the end of the input (1.4): Z_BUF_ERROR ("unexpected end of file") inside a gzip member with no
    error yet, then the exit after the arm (past = 1, the bytes so far). *)
Lemma pg_arm_end : forall n (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pg_inv st m g -> zlen acc < len0 ->
  u8arr usegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr usegs m (Bf + zlen acc) rest ->
  x_pos (g_x g) + (len0 - zlen acc) <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 ->
  x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  x_have (g_x g) = 0 -> g_eof g <> 0 -> s_ain (g_strm g) = 0 ->
  implM usegs (gz_read_loop gops gfuel (S n) g (len0 - zlen acc) acc) st
    (fun x s' ms' => evt usegs (Q (pr_fin x) s') ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (len0 - zlen acc)) (wz (Bf + zlen acc)) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs)).
Proof.
  intros n g st m acc rest ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    Hinv Hl Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc Hh0 He Eain.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  eapply pr_read_end; first [exact gret_mret | exact gbind_mbind | exact gunr_munr | idtac].
  1: exact Hh0. 1: exact He. 1: exact Eain.
  laws.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  destruct (pg_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & _ & _ & _ & _ & _ & _ & Hgok & _).
  destruct (Her g eq_refl Hm) as (Hhow3 & _ & _ & _ & Heof01 & _).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinterr & _).
  unfold in_int in Hinterr. unfold LOOK, COPY, GZIP in Hhow3.
  assert (Hcf : forall m1, munch [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m m1 -> wmono usegs m m1 ->
            forall a l, Bf <= a -> a + Z.of_nat (length l) <= Bf + len0 -> u8arr usegs m a l -> u8arr usegs m1 a l).
  { intros m1 MU1 WM1 a l H1 H2 U. eapply u8arr_transport; [exact U| exact MU1| exact WM1|]. cbn [disjoint_from].
    split; [destruct HBfs; lia| exact I]. }
  assert (Lb : Z.of_nat (length (gz_bytes acc)) = zlen acc) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  pose proof Hhead as GH0. rewrite Hh0 in GH0.
  pose proof Hzs as ZS0. rewrite Eain in ZS0.
  destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)) eqn:Ege; cbv iota.
  - (* GZIP with no error yet: n stored, gz_error(state, Z_BUF_ERROR, "unexpected end of file") *)
    apply andb_true_iff in Ege. destruct Ege as [Ege1 Ege2]. apply Z.eqb_eq in Ege1. apply Z.eqb_eq in Ege2.
    assert (Heof1 : g_eof g = 1) by lia.
    pose proof GH0 as GHe. rewrite Ege2 in GHe.
    eapply implM_evt.
    { eapply grm_eof_err with (A := A) (lo := lo) (len := len0 - zlen acc) (buf := Bf + zlen acc) (got := zlen acc);
        first [exact HAlo | exact (ex_intro _ j FR) | exact GHe | exact ZS0 | exact He | exact Ege1 | exact MI | lia]. }
    intros ms1 (m1 & -> & FRK1 & GH1 & MU1 & WM1 & MI1).
    pose proof (pg_inv_fstore st m m1 g Hinv MU1 WM1 MI1 (grd_framek_frame _ _ _ _ _ _ _ _ _ _ _ FRK1)) as Hinv1.
    pose proof (Hcf m1 MU1 WM1 Bf (gz_bytes acc) ltac:(lia) ltac:(lia) Hb) as Hb1.
    pose proof (Hcf m1 MU1 WM1 (Bf + zlen acc) rest ltac:(lia) ltac:(lia) Hu) as Hu1.
    eapply (pg_err PC_GRD_EOFERR g st m1); [exact Hinv1| exact Ege1| exact Heof1| exact Eain| exact Hh0| exact Hfc|
                                         unfold PC_GRD_EOFERR; lia| unfold PC_GRD_EOFERR; reflexivity|].
    intros g' st1 m2 v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F1 fc1 Hinv2 Hfc1 Hh1 Hpos1 Heof' Hagree.
    cbv beta.
    eapply evt_mono.
    { eapply grm_eoferr_ret. }
    intros ms3 ->. cbv beta.
    destruct Hpos1 as (P1 & P2 & P3 & P5).
    assert (Hb2 : u8arr usegs m2 Bf (gz_bytes acc)).
    { eapply (GzCall.u8arr_agree usegs); [exact Hb1|]. intros x Hx. apply Hagree.
      unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
    assert (Hu2 : u8arr usegs m2 (Bf + zlen acc) rest).
    { eapply (GzCall.u8arr_agree usegs); [exact Hu1|]. intros x Hx. apply Hagree. lia. }
    eapply (pg_exit2_at g' st1 m2 acc rest (len0 - zlen acc));
      [exact Hinv2| reflexivity| lia| rewrite Heof'; exact He| exact Hb2| exact Hrl| exact Hu2|
       rewrite P1; exact Hpos| exact (eq_trans P2 Hseek)| exact (eq_trans P5 Hfd)| rewrite P1; exact Hp0| exact Hfc1].
  - (* not (GZIP with no error yet): n stored, to the exit after the arm *)
    apply pg_implM_gret. apply evt_done.
    assert (Hnz : g_how g <> 2 \/ g_err g <> 0).
    { apply andb_false_iff in Ege. destruct Ege as [E|E]; apply Z.eqb_neq in E; [left| right]; exact E. }
    eapply evt_mono.
    { eapply grm_eof_skip with (A := A) (lo := lo) (len := len0 - zlen acc) (buf := Bf + zlen acc) (got := zlen acc);
        first [exact HAlo | exact (ex_intro _ j FR) | exact GH0 | exact ZS0 | exact Hnz | exact He | exact MI | lia]. }
    intros ms1 (a0' & a1' & m1 & -> & FRK1 & GH1 & MU1 & WM1 & MI1). cbv beta.
    pose proof (pg_inv_fstore st m m1 g Hinv MU1 WM1 MI1 (grd_framek_frame _ _ _ _ _ _ _ _ _ _ _ FRK1)) as Hinv1.
    pose proof (Hcf m1 MU1 WM1 Bf (gz_bytes acc) ltac:(lia) ltac:(lia) Hb) as Hb1.
    pose proof (Hcf m1 MU1 WM1 (Bf + zlen acc) rest ltac:(lia) ltac:(lia) Hu) as Hu1.
    eapply (pg_exit2_at g st m1 acc rest (len0 - zlen acc));
      [exact Hinv1| reflexivity| lia| exact He| exact Hb1| exact Hrl| exact Hu1| exact Hpos| exact Hseek| exact Hfd|
       exact Hp0| exact Hfc].
Qed.

(** The copy loop (1.4): a dispatcher over its five arms. *)
Lemma pg_main : forall n (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (len buf got : Z)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  len = len0 - zlen acc -> buf = Bf + zlen acc -> got = zlen acc ->
  pg_inv st m g -> 0 < len ->
  u8arr usegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len -> u8arr usegs m buf rest ->
  x_pos (g_x g) + len <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  implM usegs (gz_read_loop gops gfuel n g len acc) st (fun x s' ms' => evt usegs (Q (pr_fin x) s') ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) a0 a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs)).
Proof.
  induction n as [|n IH]; intros g st m acc rest len buf got ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    F fc Elen Ebuf Egot Hinv Hl Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc.
  { cbn [gz_read_loop]. apply pg_implM_gunr. }
  subst len buf got.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  assert (Hl' : zlen acc < len0) by lia.
  assert (KONT : pg_loopP n).
  { intros g' st' m' acc' rest' ra2 b0 b1 b2 c0 c1 c2 c3 c4 c5 c6 c7 b3 b4 b5 b6 F' fc'
      I1 I2 I3 I4 I5 I6 I7 I8 I9 I10.
    eapply IH; [reflexivity| reflexivity| reflexivity| exact I1| lia| exact I3| exact I4| exact I5| exact I6|
                exact I7| exact I8| exact I9| exact I10]. }
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh0|Hh].
  - assert (Hend : (g_eof g <> 0 /\ s_ain (g_strm g) = 0) \/ (g_eof g = 0 \/ s_ain (g_strm g) <> 0)) by lia.
    destruct Hend as [[He Ea0]|Hne].
    + (* at the end of the input *)
      eapply (pg_arm_end n g st m acc rest);
        [exact Hinv| exact Hl'| exact Hb| exact Hrl| exact Hu| exact Hpos| exact Hseek| exact Hfd| exact Hp0| exact Hfc|
         exact Hh0| exact He| exact Ea0].
    + assert (Hsel : (g_how g = LOOK \/ len0 - zlen acc < g_size g * 2)
                     \/ (g_how g <> LOOK /\ g_size g * 2 <= len0 - zlen acc)).
      { destruct (Z.eq_dec (g_how g) LOOK) as [E|E]; [left; left; exact E|].
        destruct (Z_lt_le_dec (len0 - zlen acc) (g_size g * 2)) as [L|L];
          [left; right; exact L| right; split; assumption]. }
      destruct Hsel as [Hsmall|[Hlk Hbg]].
      * (* how LOOK or a small len: gz_fetch *)
        eapply (pg_arm_fetch n KONT g st m acc rest);
          [exact Hinv| exact Hl'| exact Hb| exact Hrl| exact Hu| exact Hpos| exact Hseek| exact Hfd| exact Hp0| exact Hfc|
           exact Hh0| exact Hne| exact Hsmall].
      * destruct (Z.eq_dec (g_how g) COPY) as [Hc|Hc].
        -- (* how COPY, a large len: read into the caller's buffer *)
           eapply (pg_arm_copy n KONT g st m acc rest);
             [exact Hinv| exact Hl'| exact Hb| exact Hrl| exact Hu| exact Hpos| exact Hseek| exact Hfd| exact Hp0|
              exact Hfc| exact Hh0| exact Hne| exact Hc| exact Hbg].
        -- (* how GZIP, a large len: gz_decomp into the caller's buffer *)
           eapply (pg_arm_gzip n KONT g st m acc rest);
             [exact Hinv| exact Hl'| exact Hb| exact Hrl| exact Hu| exact Hpos| exact Hseek| exact Hfd| exact Hp0|
              exact Hfc| exact Hh0| exact Hne| exact Hlk| exact Hc| exact Hbg].
  - (* bytes in [out]: the copy from it *)
    eapply (pg_arm_have n KONT g st m acc rest);
      [exact Hinv| exact Hl'| exact Hb| exact Hrl| exact Hu| exact Hpos| exact Hseek| exact Hfd| exact Hp0| exact Hfc|
       exact Hh].
Qed.
(* ------------------------------------------------------------------------- *)
(* MU: gz_skip out of line, its 32-byte frame under gz_read's                *)
(* ------------------------------------------------------------------------- *)

Local Notation spk := (wz (bv_unsigned sp + -80)).
Local Notation spkl := (wz (bv_unsigned (wz (bv_unsigned sp + -80)) + -32)).

Lemma sk_sp' : bv_unsigned spkl = bv_unsigned sp - 112.
Proof. rewrite pg_sp'. rewrite unsigned_lit; lia. Qed.

Lemma sk_sp_mod : bv_unsigned spkl mod 16 = 0.
Proof.
  rewrite sk_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 112) 7 16) by lia.
  replace (bv_unsigned sp - 112 + 7 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

(** gz_skip's loop (MU): its frame (gz_read's s0 = state, s1 = len and the return into gz_read) under gz_read's. *)
Definition skinv (st : St) (m : mem) (g : G) : Prop :=
  env c st m (own (Some g)) spkl tp lo /\ frame c sE st mE m sp [(Bf, Bf + len0)]
  /\ grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 /\ gsk_frame m spk (wz PC_GRD_SKIPRET) (wz A) s1
  /\ stk usegs m lo (bv_unsigned spk + -32)
  /\ gzh st m A (Some g) /\ gz_erG (Some g) /\ g_mode g = GZ_READ /\ rd_okG rd_file (Some g) st
  /\ client c st sp Bf len0.

(** The two frames are stack: [env] at gz_read's entry sp. *)
Lemma sk_env_sp : forall st m g, skinv st m g -> env c st m (own (Some g)) sp tp lo.
Proof.
  intros st m g (Henv & _ & [j FR] & [jk FRK] & ST & _). laws.
  pose proof (stk_release usegs m lo _ _ ST FRK ltac:(rewrite pg_sp'; lia)) as ST1. cbn [cells_size csize Nat.add] in ST1.
  rewrite pg_sp' in ST1. replace (bv_unsigned sp - 80 + -32 + Z.of_nat 32) with (bv_unsigned sp + -80) in ST1 by lia.
  pose proof (stk_release usegs m lo _ _ ST1 FR ltac:(lia)) as ST2. cbn [cells_size csize Nat.add] in ST2.
  replace (bv_unsigned sp + -80 + Z.of_nat 80) with (bv_unsigned sp) in ST2 by lia.
  eapply Lpop; [exact Henv| exact HenvE| rewrite sk_sp'; lia|]. rewrite sk_sp'. eapply pa_stk_sub; [exact ST2| lia].
Qed.

(** gz_skip's head writes: the loop's invariant for the handle they leave. *)
Lemma sk_inv_head : forall st m m' g g', skinv st m g -> munch [(A, A + 184)] m m' -> wmono usegs m m' ->
  mem_inv usegs m' -> gzh st m' A (Some g') -> gz_erG (Some g') -> g_mode g' = GZ_READ -> rd_okG rd_file (Some g') st ->
  own (Some g') = own (Some g) -> skinv st m' g'.
Proof.
  intros st m m' g g' (Henv & Hfr & [j FR] & [jk FRK] & ST & Hgf & _ & _ & _ & Hcl) MU WM MI Hgf' Her' Hm' Hrok' Eo.
  laws. destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ _ tp lo Henv (pg_munch_head m m' g Hfile MU _) WM MI) as [Henv1 Hfr1].
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hgf' (conj Her' (conj Hm' (conj Hrok' Hcl))))))))).
  - rewrite Eo. exact Henv1.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp _ [] [(Bf, Bf + len0)] Hfr1 ltac:(rewrite sk_sp'; lia)
                                            (fun x _ => I))).
  - exists j. eapply rw_cells_transport; [exact FR| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add].
    unfold GZ_STATE_SIZE in HAlo. split; [lia| exact I].
  - exists jk. eapply rw_cells_transport; [exact FRK| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add].
    rewrite pg_sp'. unfold GZ_STATE_SIZE in HAlo. split; [lia| exact I].
  - eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. cbn. unfold GZ_STATE_SIZE in HAlo.
    split; [lia| exact I].
Qed.

(** gz_fetch returned (called from gz_skip's frame): the invariant for its handle, the caller's buffer untouched. *)
Lemma sk_fetch_ret : forall st st' m m' g g',
  skinv st m g -> frame c st st' m m' spkl [] -> env c st' m' (own (Some g')) spkl tp lo ->
  gzh st' m' A (Some g') -> gz_erG (Some g') -> g_mode g' = GZ_READ -> rd_okG rd_file (Some g') st' ->
  skinv st' m' g' /\ (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m' x = m x).
Proof.
  intros st st' m m' g g' (Henv & Hfr & [j FR] & [jk FRK] & ST & _ & _ & _ & _ & Hcl) Hfr' Henv' Hgf' Her' Hm' Hrok'.
  laws.
  pose proof (Lmono c st st' m m' sp spkl [] [] Hfr' ltac:(rewrite sk_sp'; lia) (fun x H => H)) as Fr0.
  split; [|intros x Hx; exact (pg_client_keep c st st' m m' sp [] Bf len0 x Fr0 Hcl Hx I)].
  refine (conj Henv' (conj _ (conj _ (conj _ (conj _ (conj Hgf' (conj Her' (conj Hm' (conj Hrok' _))))))))).
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st' m m' sp spkl [] [(Bf, Bf + len0)] Hfr'
                                            ltac:(rewrite sk_sp'; lia) (fun x _ => I))).
  - exists j. eapply pa_rw_cells_eq; [exact FR|]. intros x Hx. eapply Labove; [exact Hfr'| rewrite sk_sp'; lia| exact I].
  - exists jk. eapply pa_rw_cells_eq; [exact FRK|]. intros x Hx. cbn in Hx. rewrite pg_sp' in Hx.
    eapply Labove; [exact Hfr'| rewrite sk_sp'; lia| exact I].
  - pose proof (Lstk _ _ _ _ _ _ _ Henv') as S. rewrite sk_sp' in S. rewrite pg_sp'.
    replace (bv_unsigned sp - 80 + -32) with (bv_unsigned sp - 112) by lia. exact S.
  - exact (pg_client_frame c st st' m m' sp [] Bf len0 Fr0 Hcl).
Qed.

(** gz_skip returned (its frame popped), after head writes or none: gz_read's invariant for the handle left. *)
Lemma sk_ret : forall st m m' g g', skinv st m g -> munch [(A, A + 184)] m m' -> wmono usegs m m' ->
  mem_inv usegs m' -> gzh st m' A (Some g') -> gz_erG (Some g') -> g_mode g' = GZ_READ -> rd_okG rd_file (Some g') st ->
  own (Some g') = own (Some g) -> pg_inv st m' g'.
Proof.
  intros st m m' g g' Hsk MU WM MI Hgf' Her' Hm' Hrok' Eo.
  pose proof (sk_env_sp st m g Hsk) as Hsp.
  destruct Hsk as (_ & Hfr & [j FR] & _ & _ & Hgf & _ & _ & _ & Hcl). laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ sp tp lo Hsp (pg_munch_head m m' g Hfile MU _) WM MI) as [Henv1 Hfr1].
  refine (conj _ (conj _ (conj _ (conj Hgf' (conj Her' (conj Hm' (conj Hrok' Hcl))))))).
  - rewrite Eo. eapply Lpush; [exact Henv1| rewrite pg_sp'; lia| apply munch_refl| apply wmono_refl| exact MI].
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] [(Bf, Bf + len0)] Hfr1 ltac:(lia) (fun x _ => I))).
  - exists j. eapply rw_cells_transport; [exact FR| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add].
    unfold GZ_STATE_SIZE in HAlo. split; [lia| exact I].
Qed.

(** Stores in the free stack below gz_read's frame (gz_skip's frame push): gz_read's invariant kept. *)
Lemma pg_inv_below : forall st m m' g, pg_inv st m g -> munch [(lo, bv_unsigned spk)] m m' -> wmono usegs m m' ->
  mem_inv usegs m' -> pg_inv st m' g.
Proof.
  intros st m m' g (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl) MU WM MI. laws.
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbl.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbl.
  assert (MU' : munch ((lo, bv_unsigned spk) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  destruct (Lown c st m m' _ _ tp lo Henv MU' WM MI) as [Henv1 Hfr1].
  refine (conj Henv1 (conj _ (conj _ (conj _ (conj Her (conj Hm (conj Hrok Hcl))))))).
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp spk [] [(Bf, Bf + len0)] Hfr1 ltac:(rewrite pg_sp'; lia)
                                            (fun x _ => I))).
  - exists j. eapply rw_cells_transport; [exact FR| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add].
    rewrite pg_sp'. split; [lia| exact I].
  - eapply pg_gzf_away; [exact Hgf| exact (pg_src g Her Hm)| exact MU| exact WM|].
    eapply Forall_impl; [|exact Hbl]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I].
Qed.

(** gz_skip's entry ([len > 0]: its frame pushed): its loop's invariant. *)
Lemma sk_entry : forall st m m' g, pg_inv st m g -> munch [(lo, bv_unsigned spk)] m m' -> wmono usegs m m' ->
  mem_inv usegs m' -> gsk_frame m' spk (wz PC_GRD_SKIPRET) (wz A) s1 -> stk usegs m' lo (bv_unsigned spk + -32) ->
  skinv st m' g.
Proof.
  intros st m m' g Hinv MU WM MI FRK ST.
  pose proof (pg_inv_below st m m' g Hinv MU WM MI) as (Henv1 & Hfr1 & FR1 & Hgf1 & Her & Hm & Hrok & Hcl).
  pose proof (Henv1) as Henv0. destruct Hinv as (Henv & _). laws.
  assert (MU' : munch ((lo, bv_unsigned spk) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  refine (conj _ (conj Hfr1 (conj FR1 (conj FRK (conj ST (conj Hgf1 (conj Her (conj Hm (conj Hrok Hcl))))))))).
  eapply Lpush; [exact Henv| rewrite sk_sp', pg_sp'; lia| exact MU'| exact WM| exact MI].
Qed.

(** The handle's cells and relation inside gz_skip's invariant ([pg_rel]'s twin). *)
Lemma sk_rel : forall st m g, skinv st m g ->
  exists nxt inp outp skip ni no ti to rst ao pad0 pad1 p1 p2,
    rw_cells usegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                          (g_size g) (g_want g) inp outp (g_direct g) (g_how g) (g_start g) (g_eof g) (g_past g)
                          (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
                          (pad0_14 g pad0) pad1)
    /\ rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt (g_start g) skip ni no (g_how g) (g_eof g) (g_past g) rst ao
    /\ gz_mem usegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ A = addr (g_self g) /\ gz_ok g /\ 0 < A /\ A + GZ_STATE_SIZE < 2 ^ 63
    /\ (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) /\ skip = g_skip g.
Proof.
  intros st m g (_ & _ & _ & _ & _ & Hgz & Her & Hm & _).
  destruct Hgz as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as (Hgok & H0 & H1).
  destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & _ & _ & E7 & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _ & Hsk & _). destruct (Hfrd Hm) as (Est & Ehw & Eef & Eps).
  subst start how eof past.
  exists nxt, inp, outp, skip, ni, no, ti, to, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hf|]. split; [exact Hmem|]. split; [exact Hz|].
  split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|]. split; [exact Hgok|]. split; [exact H0|].
  split; [exact H1|].
  split; [intros N; destruct (E7 N) as (off & E & _); exists off; exact E|].
  exact Hsk.
Qed.

(** gz_error(state, Z_BUF_ERROR, "unexpected end of file") at the end of the input (eof = 1, nothing pending in [in],
    [out] empty, how = GZIP), returning to [R0] inside gz_skip's frame (MU: gz_skip is out of line): the invariant for the handle gz_error leaves,
    at [g]'s position, [out] still empty, the caller's buffer untouched. *)
Lemma sk_err : forall (R0 : Z) (g : G) (st : St) (m : mem)
    (s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (K : G -> St -> machine_state -> Prop),
  skinv st m g -> g_how g = GZIP -> g_eof g = 1 -> s_ain (g_strm g) = 0 -> x_have (g_x g) = 0 -> frm0 fc ->
  0 <= R0 < 2 ^ 64 -> R0 mod 2 = 0 ->
  (forall (g' : G) (st1 : St) (m1 : mem)
          (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F1 : bvmap 5 word) (fc1 : bv 32),
     skinv st1 m1 g' -> frm0 fc1 -> x_have (g_x g') = 0 -> same_posG g g' -> g_eof g' = g_eof g ->
     (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m1 x = m x) ->
     K g' st1
       (MS (mkR (wz R0) spkl gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7
                s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F1 (wz R0) fc1 None m1 (seg_rom usegs))) ->
  implM usegs (gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)) st K
    (MS (mkR (wz R0) spkl gp tp t0 t1 t2 (wz A) s1v (wz A) (wz (-5)) (wz GRD_MSG_EOF)
             a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F (wz GZ_ERROR_FN) fc None m
        (seg_rom usegs)).
Proof. laws.
  intros R0 g st m s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc K
    INV Ehow Heof1 Eain Hhv0 Hfc HR64 HR KK.
  pose proof INV as (Henv & Hfr & FRa & FRb & STa & Hgz & Her & Hm & Hrok & Hcl).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof sk_sp' as Hspi. pose proof sk_sp_mod as Hsp112.
  destruct (sk_rel st m g INV) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA' & HA63 & Hsrc & Esk).
  pose proof (Her g eq_refl) as Her0.
  destruct (Her0 Hm) as (_ & _ & _ & _ & _ & Hsz0 & _ & _ & _ & _ & _ & _ & _ & _ & Hmok & Hout & _).
  assert (Hsz : g_size g <> 0).
  { intros E. destruct (Hsz0 E) as [_ EL]. rewrite Ehow in EL. unfold GZIP, LOOK in EL. lia. }
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinterr & _ & _ & _ & _ & _ &
                      Hpc & Hplen & _).
  pose proof (MgU.GzR.PAvailG.own_err_perm dblocks iblocks g Hsz) as HOperm.
  assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (own_err g)).
  { unfold MgU.GzR.PAvailG.own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (MgU.GzR.PAvailG.own_err_sep addr dblocks iblocks g Hsz Hdisj) as HOdisj.
  assert (Hmsgr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs Em.
    pose proof (proj1 (Forall_forall _ _) Hrng (addr p, addr p + (zlen bs + 1))
                  (in_gzfp_owned addr dblocks iblocks g _
                     (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs Em))))
      as H.
    cbn [fst snd] in H. unfold zlen in H. lia. }
  assert (Hpath : cstr usegs m (addr (fst (g_path g))) (snd (g_path g))).
  { pose proof Hmem as (_ & _ & _ & Hp & _). split; [exact (proj1 Hp)| exact Hpc]. }
  assert (Hine : in_int Z_BUF_ERROR) by (unfold in_int, Z_BUF_ERROR; lia).
  assert (HAg : 0 < addr (g_self g)) by (rewrite <- Hfile; exact HA0).
  assert (HAg63 : addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63) by (rewrite <- Hfile; exact HA63).
  pose proof (GZERR g Z_BUF_ERROR (Some msg_unexpected_eof) GRD_MSG_EOF (own_err g) nxt inp outp
                (g_start g) skip (g_how g) (g_eof g) (g_past g) rst pad0 pad1 Hine Hinterr HAg HAg63 Hplen Hpin HOdisj
                Hmok Hmsgr) as GE.
  cbv zeta in GE. unfold call_contract in GE.
  change (wz GZ_ERROR_FN) with (wz (gzio_pc_u FGz_error)).
  assert (Henv' : env c st m ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ own_err g)
                    spkl tp lo).
  { eapply Lperm; [exact HOperm| exact Henv]. }
  destruct (MgU.GzR.PDecompGS.pfd_lit_eof m MI) as (Lc & Lro & Lsl).
  eapply implM_mono.
  { eapply GE; [exact Henv' | | rewrite Hspi; lia | exact Hsp112 | exact Hfc].
    cbv beta. split; [|split; [|split; [|split]]].
    - rewrite <- Hfile. exact Hhead.
    - exact Hpath.
    - rewrite <- Hfile. reflexivity.
    - rewrite pa_gzw_wz. reflexivity.
    - split; [exact Lc|]. split; [exact Lro|]. split; [vm_compute; discriminate|].
      split; [reflexivity| intros _; exact Lsl]. }
  intros g' s' ms' Hp. unfold gz_post in Hp.
  destruct Hp as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F' & fc' & m' & -> &
                  Hfc' & Henv2 & Hfr2 & Hk2 & (Her2 & Hmok2 & Hhead2 & Hmsg2)).
  rewrite (ret_pc_even R0 HR64 HR).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  destruct Her2 as (h & e' & mg & Eg' & He' & Hh'). subst g'.
  assert (Eh0 : h = 0) by (destruct Hh' as [E|E]; [exact E| rewrite E; exact Hhv0]).
  assert (KA : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE)
                  ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE)
                   :: fp_of addr (own_err g)))
    by (left; rewrite Hfile; reflexivity).
  assert (KPe : keeps usegs (MgU.GzR.PFetchGR.kept_erro addr dblocks iblocks g) m m').
  { eapply keeps_sub; [exact Hk2|]. apply not_outside_sub. constructor.
    + exists (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
      cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). right. apply in_fp.
      unfold MgU.GzR.PAvailG.own_err. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
      apply in_or_app. right. apply in_or_app. right. exact Hpn. }
  pose proof Hfields as (_ & Hfo & _). destruct (Hfo (conj Hsz (or_introl Hm))) as (po' & Epo' & Eoutp).
  assert (Hout_e : In (po', zlen (b_data (g_out g))) (own_err g)).
  { unfold own_err, buf_allocs. rewrite Epo'. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
  pose proof (in_fp addr _ _ Hout_e) as Hoi. cbn [fst snd] in Hoi.
  assert (U2 : u8arr usegs m' outp (gz_bytes (b_data (g_out g)))).
  { pose proof Hmem as (_ & Hou & _). specialize (Hou (conj Hsz (or_introl Hm))).
    apply (GzCall.u8arr_agree usegs m m' _ _ Hou).
    eapply keeps_agree_iv; [exact Hk2| right; exact Hoi| lia|].
    unfold gz_bytes, zlen. rewrite length_map. lia. }
  assert (ZP2 : rw_cells usegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { eapply pa_keeps_cells; [exact Hzs| exact Hk2| exact KA| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  assert (Henv3 : env c s' m' (own (Some (set_msg mg (set_err e' (set_have h g))))) spkl tp lo).
  { rewrite MgU.GzR.PDecompGS.gerro_same in Henv2 |- *.
    eapply Lperm; [exact (MgU.GzR.PFetchGR.gerro_perm dblocks iblocks g h e' mg _ Hsz eq_refl)| exact Henv2]. }
  assert (Hgf3 : gzh s' m' A (Some (set_msg mg (set_err e' (set_have h g))))).
  { split.
    - split; [exact Hfile|]. rewrite Hfile in ZP2, Hz |- *. rewrite MgU.GzR.PDecompGS.gerro_same in Hhead2 |- *.
      apply (MgU.GzR.PFetchGR.gerro_rel_h usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m' g h e' mg
               (b_data (g_out g)) nxt inp outp (g_start g) skip ni no ti to (g_how g) (g_eof g) (g_past g) rst ao pad0
               pad1 p1 p2);
        first [exact Hh' | exact Hfields | exact Hmem | exact Hz | exact Hdisj | exact Hrng | exact ZP2 | exact Hm
               | exact Hsz | exact Hsrc | exact KPe | exact U2 | reflexivity | exact Hhead2 | idtac].
      intros p bs Em. exact (Hmsg2 p bs Em).
    - intros g1 E. injection E as <-. split; [| split; assumption].
      apply MgU.GzR.PDecompGS.pfd_ok_err; [exact Hgok| exact Hh'|].
      destruct He' as [-> | ->]; unfold in_int, Z_BUF_ERROR, Z_MEM_ERROR; lia. }
  assert (Her3 : gz_erG (Some (set_msg mg (set_err e' (set_have h g))))).
  { intros g1 E. injection E as <-. rewrite MgU.GzR.PDecompGS.gerro_same.
    apply MgU.GzR.PFetchGR.gerro_er_h; [exact Her0| exact Hm| | | exact Hh'| | exact Hout].
    + destruct He' as [-> | ->]; [left| right; left]; reflexivity.
    + intros _. exact (conj Heof1 (conj Eain Ehow)).
    + rewrite <- MgU.GzR.PDecompGS.gerro_same. exact Hmok2. }
  assert (Hrok3 : rd_okG rd_file (Some (set_msg mg (set_err e' (set_have h g)))) s').
  { intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)). }
  destruct (sk_fetch_ret st s' m m' g (set_msg mg (set_err e' (set_have h g))) INV Hfr2 Henv3 Hgf3 Her3 Hm Hrok3)
    as [T2 Hagree].
  eapply KK; [exact T2| exact Hfc'| exact Eh0| | reflexivity| exact Hagree].
  split; [reflexivity| split; [reflexivity| split; reflexivity]].
Qed.

(** The skip loop (1.4: gz_skip's, from its head at 0x20f08; the count still to skip is state->skip, positive all
    through, so the ghost seek is 1 and gz_used = x.pos + skip), then gz_read's copy loop with nothing read yet. *)
Lemma pg_skip : forall n (g : G) (st : St) (m : mem) (bs0 : list byte)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  skinv st m g -> 0 < g_skip g -> Z.of_nat (length bs0) = len0 -> u8arr usegs m Bf bs0 ->
  x_pos (g_x g) + g_skip g + len0 <= gz_used g0 + len0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) ->
  frm0 fc ->
  implM usegs (gz_skip_loop gops gfuel n g) st
    (fun r s' ms' => if snd r =? -1 then evt usegs (Q (fst r, []) s') ms'
                     else implM usegs (gz_read_loop gops gfuel gfuel (fst r) len0 []) s'
                            (fun x s'' ms'' => evt usegs (Q (pr_fin x) s'') ms'') ms')
    (MS (mkR ra' spkl gp tp t0 t1 t2 (wz A) (wz (-1)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz len0) (wz Bf) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_LOOP) fc None m (seg_rom usegs)).
Proof.
  induction n as [|n IH]; intros g st m bs0 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    Hsk Hskp Hbl Hbs Hpos Hfd Hp0 Hfc.
  { cbn [gz_skip_loop]. apply pg_implM_gunr. }
  laws.
  pose proof (sk_env_sp st m g Hsk) as HenvS.
  pose proof Hsk as (Henv & Hfr & [j FR] & [jk FRK] & ST & Hgf & Her & Hm & Hrok & Hcl).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof (Lcsep _ _ _ _ _ _ _ _ _ HenvS Hcl) as Hsep.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hsep.
  pose proof Hgf as Hgf0.
  destruct (sk_rel st m g Hsk) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA' & HA63 & Hsrcx & Esk).
  subst skip.
  pose proof (proj1 (Forall_forall _ _) Hsep _ (in_gzfp_self addr dblocks iblocks g)) as DA.
  cbn [fst snd] in DA. rewrite <- Hfile in DA. unfold GZ_STATE_SIZE in DA.
  pose proof (pg_src g Her Hm) as Hsrc.
  pose proof Hgok as (Ok1 & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _ & Ok18 & _ & _ & _ & _ &
                      Ok23 & _).
  unfold in_int in Ok18. pose proof HB as HB'. unfold POS_MAX in Ok3, HB'.
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Hbs_away : forall m', munch [(A, A + 184)] m m' -> wmono usegs m m' -> u8arr usegs m' Bf bs0).
  { intros m' MU WM. eapply u8arr_transport; [exact Hbs| exact MU| exact WM|]. cbn [disjoint_from]. split; [|exact I].
    lia. }
  assert (FRK' : gsk_frame m spk (wz PC_GRD_SKIPRET) (wz A) s1) by (exists jk; exact FRK).
  assert (ST' : stk usegs m lo (bv_unsigned spk + -32)) by exact ST.
  (* gz_skip returned 0 (its frame popped): gz_read's copy loop, nothing read yet *)
  assert (BACK : forall st3 m3 g3 (u0 u1 u2 d1 d2 d3 d4 d5 d6 d7 u3 u4 u5 u6 : word) (F3 : bvmap 5 word) (fc3 : bv 32),
            pg_inv st3 m3 g3 -> u8arr usegs m3 Bf bs0 ->
            x_pos (g_x g3) + len0 <= gz_used g0 + len0 -> g_seek g3 = 0 -> g_fd g3 = g_fd g0 ->
            x_pos (g_x g0) <= x_pos (g_x g3) -> frm0 fc3 ->
            implM usegs (gz_read_loop gops gfuel gfuel g3 len0 []) st3
              (fun x s'' ms'' => evt usegs (Q (pr_fin x) s'') ms'')
              (MS (mkR (wz PC_GRD_SKIPRET) spk gp tp u0 u1 u2 (wz A) s1 (wz 0) d1 d2 d3 d4 d5 d6 d7
                       (wz len0) (wz Bf) s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
                  F3 (wz PC_GRD_SKIPRET) fc3 None m3 (seg_rom usegs))).
  { intros st3 m3 g3 u0 u1 u2 d1 d2 d3 d4 d5 d6 d7 u3 u4 u5 u6 F3 fc3 Hinv3 Hbs3 Hpos3 Hseek3 Hfd3 Hp3 Hfc3.
    eapply implM_evt; [eapply grd_skip_ok with (A := A); first [exact HAlo | exact HAal | lia]|].
    intros ms4 (a0' & a1' & ->).
    eapply (pg_main gfuel g3 st3 m3 [] bs0 len0 Bf 0); [unfold zlen; cbn; lia| unfold zlen; cbn; lia| reflexivity|
      exact Hinv3| lia| unfold gz_bytes; cbn [map]; apply pg_u8arr_nil; lia| exact Hbl| exact Hbs3| lia| exact Hseek3|
      exact Hfd3| exact Hp3| exact Hfc3]. }
  (* gz_skip returned -1 (its frame popped, nothing stored): gz_read returns 0 *)
  assert (FAIL : forall st3 m3 g3 (u0 u1 u2 d1 d2 d3 d4 d5 d6 d7 u3 u4 u5 u6 : word) (F3 : bvmap 5 word) (fc3 : bv 32),
            pg_inv st3 m3 g3 -> u8arr usegs m3 Bf bs0 ->
            gz_used g3 <= gz_used g0 + len0 -> g_fd g3 = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g3) -> frm0 fc3 ->
            evt usegs (Q (g3, []) st3)
              (MS (mkR (wz PC_GRD_SKIPRET) spk gp tp u0 u1 u2 (wz A) s1 (wz (-1)) d1 d2 d3 d4 d5 d6 d7
                       (wz len0) (wz Bf) s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
                  F3 (wz PC_GRD_SKIPRET) fc3 None m3 (seg_rom usegs))).
  { intros st3 m3 g3 u0 u1 u2 d1 d2 d3 d4 d5 d6 d7 u3 u4 u5 u6 F3 fc3 Hinv3 Hbs3 Hused3 Hfd3 Hp3 Hfc3.
    pose proof Hinv3 as (_ & _ & FR3 & Hgf3 & Her3 & Hm3 & Hrok3 & _).
    destruct (pg_stk st3 m3 g3 Hinv3) as [STK3 MI3].
    eapply evt_mono; [eapply grd_skip_m1 with (A := A) (lo := lo);
                      first [exact HAlo | exact HAal | exact FR3 | exact STK3 | exact MI3 | lia]|].
    intros ms4 H4. destruct H4 as (y0 & y1 & y2 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & y3 & y4 & y5 & y6 & m4 &
                                   -> & MU4 & WM4 & MI4 & STK4 & _).
    eapply (pg_exit st3 m3 m4 g3 g3 []); [exact Hinv3| | exact WM4| exact MI4| | exact Her3| exact Hrok3| reflexivity|
                                          unfold gz_bytes; cbn [map]; apply bytes_at_nil; lia| exact Hm3| exact Hused3|
                                          unfold zlen; cbn; lia| | exact Hfd3| exact Hp3| exact Hfc3].
    - eapply munch_weaken; [|exact MU4]. intros x _. exact I.
    - eapply pg_gzf_away; [exact Hgf3| exact (pg_src g3 Her3 Hm3)| exact MU4| exact WM4|
                           apply Forall_forall; intros iv _; exact I].
    - exists bs0. split; [exact Hbl|]. eapply u8arr_transport; [exact Hbs3| exact MU4| exact WM4| exact I]. }
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh0|Hh].
  - assert (Hcase : (g_eof g = 0 \/ s_ain (g_strm g) <> 0) \/ (g_eof g <> 0 /\ s_ain (g_strm g) = 0)) by lia.
    destruct Hcase as [Hne|[He Ha0]].
    + (* [out] empty, not at the end: gz_fetch (it leaves the count as it is), then the skip test *)
      eapply pr_skip_fetch; first [exact gret_mret | exact gbind_mbind | exact gunr_munr | idtac].
      1: exact Hh0. 1: exact Hne.
      pose proof Hhead as GH0. rewrite Hh0 in GH0.
      destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & Heof01 & _ & Hain & _ & Hszw & Hwant & _).
      pose proof Hgok as (_ & _ & _ & _ & _ & Hsz31 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hain32 & _).
      assert (Hain' : 0 <= s_ain (g_strm g) < 2 ^ 30).
      { destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E]; [lia|].
        destruct (Hain E) as (off & _ & Hoff & Hoff2). destruct Hszw as [Sz|Sz]; lia. }
      eapply implM_evt.
      { eapply gsk_to_fetch with (A := A) (eof := g_eof g) (ain := s_ain (g_strm g));
          first [exact HAlo | exact HAal | exact GH0 | exact Hzs | exact Hne | exact MI | lia]. }
      intros ms1 (u1' & ->).
      pose proof (FETCHC g A Hh0) as FC. unfold gz_contract, call_contract in FC.
      eapply implM_mono.
      { change (wz GZ_FETCH) with (wz (gzio_pc_u FGz_fetch)).
        eapply FC; [exact Henv| cbv beta; unfold rd_liveG; exact (conj (conj Hgf0 eq_refl) (conj Hm (conj Her Hrok)))|
                    rewrite sk_sp'; lia| exact sk_sp_mod| exact Hfc]. }
      intros [g1 r1] st2 ms2 Hpost. unfold gz_post in Hpost.
      destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
      destruct Hres as [(Ec0 & Hr & Hm1 & Hgf1 & Her1 & Hrok1) [Hpos1 _]].
      cbn [fst snd] in Ec0, Hr, Hm1, Hgf1, Her1, Hrok1, Hpos1.
      rewrite ret_pc_even by (unfold PC_GSK_FRET; lia).
      destruct (sk_fetch_ret st st2 m m2 g g1 Hsk Hfr2 Henv2 Hgf1 Her1 Hm1 Hrok1) as [Hsk2 Hagree].
      assert (Hbs2 : u8arr usegs m2 Bf bs0).
      { eapply (GzCall.u8arr_agree usegs); [exact Hbs|]. intros x Hx. apply Hagree. lia. }
      subst c0. rewrite pa_gzw_wz. cbv beta. cbn [fst snd].
      destruct Hpos1 as (P1 & P2 & P3 & P5).
      pose proof Hsk2 as (Henv2' & _ & _ & [jk2 FRK2] & ST2 & _).
      pose proof (Lmi _ _ _ _ _ _ _ Henv2') as MI2.
      destruct (sk_rel st2 m2 g1 Hsk2) as (nxt2 & inp2 & outp2 & skip2 & ni2 & no2 & ti2 & to2 & rst2 & ao2 & q0 & q1 &
        rr1 & rr2 & Hhead2 & _ & _ & _ & _ & _ & _ & _ & Hgok2 & _ & _ & _ & Esk2).
      subst skip2.
      pose proof Hgok2 as (Ok1' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16' & _).
      assert (Hskp1 : 0 < g_skip g1) by (rewrite P3; exact Hskp).
      replace (g_skip g1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      destruct Hr as [Er|Er]; subst r1.
      * (* gz_fetch returned 0: the skip test, the loop again *)
        change (0 =? -1) with false. cbn [andb]. cbv iota.
        eapply implM_evt; [eapply gsk_fetch_ok with (A := A); first [exact HAlo | exact HAal | lia]|]. intros ms3 ->.
        eapply implM_evt.
        { eapply gsk_test_more with (A := A) (have := x_have (g_x g1)) (nxt := nxt2) (skip := g_skip g1);
            first [exact HAlo | exact HAal | exact Hhead2 | exact MI2 | lia]. }
        intros ms4 (a1'' & ->).
        eapply IH; [exact Hsk2| exact Hskp1| exact Hbl| exact Hbs2| rewrite P1, P3; exact Hpos| exact (eq_trans P5 Hfd)|
                    rewrite P1; exact Hp0| exact Hfc2].
      * change (-1 =? -1) with true. cbn [andb].
        destruct (Z.eqb_spec (x_have (g_x g1)) 0) as [E0|E0]; cbv iota.
        -- (* gz_fetch failed and left no output: gz_skip returns -1, gz_read returns 0 *)
           pose proof Hhead2 as GH2. rewrite E0 in GH2.
           eapply evt_cut.
           { eapply gsk_fetch_m1_none with (A := A) (lo := lo) (nxt := nxt2) (skip := g_skip g1);
               first [exact HAlo | exact HAal | exact (ex_intro _ jk2 FRK2) | exact ST2 | exact GH2 | exact MI2
                     | (rewrite pg_sp'; lia) | lia]. }
           intros ms3 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                       -> & MU3 & WM3 & MI3 & STK3 & _).
           rewrite ret_pc_even by (unfold PC_GRD_SKIPRET; lia).
           assert (MU3' : munch [(A, A + 184)] m2 m3) by (eapply munch_weaken; [|exact MU3]; intros x _; exact I).
           assert (Hgf3 : gzh st2 m3 A (Some g1)).
           { eapply pg_gzf_away; [exact Hgf1| exact (pg_src g1 Her1 Hm1)| exact MU3| exact WM3|
                                  apply Forall_forall; intros iv _; exact I]. }
           pose proof (sk_ret st2 m2 m3 g1 g1 Hsk2 MU3' WM3 MI3 Hgf3 Her1 Hm1 Hrok1 eq_refl) as Hinv3.
           apply evt_done. cbn [fst snd]. change (-1 =? -1) with true. cbv iota.
           apply (FAIL st2 m3 g1); [exact Hinv3| | | exact (eq_trans P5 Hfd)| rewrite P1; exact Hp0| exact Hfc2].
           ++ eapply u8arr_transport; [exact Hbs2| exact MU3| exact WM3| exact I].
           ++ rewrite (gz_used_ok g1 Hgok2), P1, P3. lia.
        -- (* gz_fetch failed but left output (1.4: it is skipped first): the skip test, the loop again *)
           eapply implM_evt.
           { eapply gsk_fetch_m1_have with (A := A) (have := x_have (g_x g1)) (nxt := nxt2) (skip := g_skip g1);
               first [exact HAlo | exact HAal | exact Hhead2 | exact MI2 | lia]. }
           intros ms3 (a0'' & ->).
           eapply implM_evt.
           { eapply gsk_test_more with (A := A) (have := x_have (g_x g1)) (nxt := nxt2) (skip := g_skip g1);
               first [exact HAlo | exact HAal | exact Hhead2 | exact MI2 | lia]. }
           intros ms4 (a1'' & ->).
           eapply IH; [exact Hsk2| exact Hskp1| exact Hbl| exact Hbs2| rewrite P1, P3; exact Hpos| exact (eq_trans P5 Hfd)|
                       rewrite P1; exact Hp0| exact Hfc2].
    + (* [out] empty at the end of the input: past = 1, skip = 0, gz_skip returns 0, then the copy loop *)
      eapply pr_skip_end; first [exact gret_mret | exact gbind_mbind | exact gunr_munr | idtac].
      1: exact Hh0. 1: exact He. 1: exact Ha0.
      destruct (Her g eq_refl Hm) as (Hhow3 & _ & _ & _ & Heof01 & _).
      unfold LOOK, COPY, GZIP in Hhow3.
      pose proof Hhead as GH0. rewrite Hh0 in GH0.
      pose proof Hzs as ZS0. rewrite Ha0 in ZS0.
      destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)) eqn:Ege; cbv iota.
      * (* inside a gzip member with no error yet: gz_error(state, Z_BUF_ERROR, "unexpected end of file") first *)
        apply andb_true_iff in Ege. destruct Ege as [Ege1 Ege2]. apply Z.eqb_eq in Ege1. apply Z.eqb_eq in Ege2.
        assert (Heof1 : g_eof g = 1) by lia.
        pose proof GH0 as GHe. rewrite Ege2 in GHe.
        eapply implM_evt.
        { eapply gsk_eof_err with (A := A) (nxt := nxt) (skip := g_skip g);
            first [exact HAlo | exact HAal | exact GHe | exact ZS0 | exact He | exact Ege1 | exact MI | lia]. }
        intros ms1 ->.
        eapply (sk_err PC_GSK_EOFERR g st m); [exact Hsk| exact Ege1| exact Heof1| exact Ha0| exact Hh0| exact Hfc|
                                             unfold PC_GSK_EOFERR; lia| unfold PC_GSK_EOFERR; reflexivity|].
        intros g' st1 m1 v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F1 fc1 Hsk1 Hfc1 Hh1 Hpos1 Heof' Hagree.
        cbv beta.
        destruct Hpos1 as (P1 & P2 & P3 & P5).
        pose proof Hsk1 as (Henv1 & _ & _ & [jk1 FRK1] & ST1 & _ & Her1 & Hm1 & Hrok1 & _).
        pose proof (Lmi _ _ _ _ _ _ _ Henv1) as MI1.
        destruct (sk_rel st1 m1 g' Hsk1) as (nxt1 & inp1 & outp1 & skip1 & ni1 & no1 & ti1 & to1 & rst1 & ao1 & q0 & q1 &
          r1 & r2 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1 & Hfile1 & Hgok1 & _ & _ & Hsrcx1 & Esk1).
        assert (Hbs1 : u8arr usegs m1 Bf bs0).
        { eapply (GzCall.u8arr_agree usegs); [exact Hbs|]. intros x Hx. apply Hagree. lia. }
        eapply evt_cut.
        { eapply gsk_eoferr_ret with (A := A) (lo := lo) (have := x_have (g_x g')) (nxt := nxt1) (s0' := wz 0);
            first [exact HAlo | exact HAal | exact (ex_intro _ jk1 FRK1) | exact ST1 | exact Hhead1 | exact MI1
                  | (rewrite pg_sp'; lia) | lia]. }
        intros ms2 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 &
                    -> & MU2 & WM2 & MI2 & STK2 & GH2).
        rewrite ret_pc_even by (unfold PC_GRD_SKIPRET; lia).
        assert (MU2h : munch [(A, A + 184)] m1 m2) by (exact (pg_munch_A m1 m2 A (A + 136) ltac:(lia) ltac:(lia) MU2)).
        set (g2 := ps_end g').
        assert (Hgf2 : gzh st1 m2 A (Some g2)).
        { refine (pg_rel_hd st1 m1 m2 g' g2 A nxt1 nxt1 inp1 outp1 (g_start g') skip1 0 ni1 no1 no1 ti1 to1 (g_how g')
                    (g_eof g') (g_eof g') (g_past g') 1 rst1 ao1 ao1 q0 q1 r1 r2 Hfile1 (ps_end_ok g' Hgok1) HA' HA63
                    Hfields1 Hmem1 Hz1 Hdisj1 Hrng1 Hsrcx1 MU2h WM2 GH2 _
                    (ps_end_fields addr g' inp1 outp1 nxt1 (g_start g') skip1 ni1 no1 (g_how g') (g_eof g') (g_past g')
                       rst1 ao1 Hfields1 Hm1)
                    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
          change (s_ain (g_strm g2)) with (s_ain (g_strm g')).
          eapply rw_cells_transport; [exact Hzs1| exact MU2| exact WM2|].
          cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
        pose proof (sk_ret st1 m1 m2 g' g2 Hsk1 MU2h WM2 MI2 Hgf2 (ps_end_er g' Her1) Hm1
                      (pg_rd_same g' g2 st1 Hrok1 eq_refl eq_refl) eq_refl) as Hinv2.
        apply evt_done. cbn [fst snd]. change (0 =? -1) with false. cbv iota.
        apply (BACK st1 m2 g2); [exact Hinv2| | | reflexivity| exact (eq_trans P5 Hfd)| | exact Hfc1].
        -- eapply u8arr_transport; [exact Hbs1| exact MU2h| exact WM2|]. cbn [disjoint_from]. split; [|exact I]. lia.
        -- change (x_pos (g_x g2)) with (x_pos (g_x g')). rewrite P1. lia.
        -- change (x_pos (g_x g2)) with (x_pos (g_x g')). rewrite P1. exact Hp0.
      * (* not (GZIP with no error yet) *)
        apply pg_implM_gret. apply evt_done. cbv beta.
        assert (Hnz : g_how g <> 2 \/ g_err g <> 0).
        { apply andb_false_iff in Ege. destruct Ege as [E|E]; apply Z.eqb_neq in E; [left| right]; exact E. }
        eapply evt_cut.
        { eapply gsk_eof_skip with (A := A) (lo := lo) (nxt := nxt) (skip := g_skip g);
            first [exact HAlo | exact HAal | exact FRK' | exact ST' | exact GH0 | exact ZS0 | exact He | exact Hnz
                  | exact MI | (rewrite pg_sp'; lia) | lia]. }
        intros ms2 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 &
                    -> & MU2 & WM2 & MI2 & STK2 & GH2).
        rewrite ret_pc_even by (unfold PC_GRD_SKIPRET; lia).
        assert (MU2h : munch [(A, A + 184)] m m2) by (exact (pg_munch_A m m2 A (A + 136) ltac:(lia) ltac:(lia) MU2)).
        set (g2 := ps_end g).
        assert (Hgf2 : gzh st m2 A (Some g2)).
        { refine (pg_rel_hd st m m2 g g2 A nxt nxt inp outp (g_start g) (g_skip g) 0 ni no no ti to (g_how g)
                    (g_eof g) (g_eof g) (g_past g) 1 rst ao ao pad0 pad1 p1 p2 Hfile (ps_end_ok g Hgok) HA' HA63
                    Hfields Hmem Hz Hdisj Hrng Hsrcx MU2h WM2 _ _
                    (ps_end_fields addr g inp outp nxt (g_start g) (g_skip g) ni no (g_how g) (g_eof g) (g_past g) rst ao
                       Hfields Hm)
                    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
          - change (x_have (g_x g2)) with (x_have (g_x g)). rewrite Hh0. exact GH2.
          - change (s_ain (g_strm g2)) with (s_ain (g_strm g)).
            eapply rw_cells_transport; [exact Hzs| exact MU2| exact WM2|].
            cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
        pose proof (sk_ret st m m2 g g2 Hsk MU2h WM2 MI2 Hgf2 (ps_end_er g Her) Hm
                      (pg_rd_same g g2 st Hrok eq_refl eq_refl) eq_refl) as Hinv2.
        apply evt_done. cbn [fst snd]. change (0 =? -1) with false. cbv iota.
        apply (BACK st m2 g2); [exact Hinv2| exact (Hbs_away m2 MU2h WM2)| | reflexivity| exact Hfd| exact Hp0| exact Hfc].
        change (x_pos (g_x g2)) with (x_pos (g_x g)). lia.
  - (* bytes in [out]: 1.4's gz_skip_have applies as much of the count as they allow *)
    eapply pr_skip_have; first [exact gret_mret | exact gbind_mbind | exact gunr_munr | idtac].
    1: exact Hh.
    rewrite (pr_skip_have_eq g).
    pose proof (pr_er_have g Her Hm Hh) as [Hn0 Hhv].
    assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
    pose proof Hfields as (_ & Fout & Fnxt & _).
    destruct (Fout Hol) as (po & Eout & Eoutp).
    pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
    assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
    { change (In (addr po, addr po + zlen (b_data (g_out g)))
                 ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Eout]. }
    pose proof Hrng as Hrng'. rewrite Forall_forall in Hrng'. pose proof (Hrng' _ Hpo) as Rpo. cbn [fst snd] in Rpo.
    pose proof (Ok23 Hol) as Hlo_out. rewrite Hm, Z.eqb_refl in Hlo_out.
    destruct (Z_le_gt_dec (g_skip g) (x_have (g_x g))) as [Hle|Hgt].
    + (* the count ends within [out]: skip = 0, gz_skip returns 0, then the copy loop *)
      replace (Z.min (g_skip g) (x_have (g_x g))) with (g_skip g) by lia.
      assert (Hk1 : 0 < g_skip g <= x_have (g_x g)) by lia.
      set (g2 := ps_upd g (g_skip g)).
      assert (Hgok2 : gz_ok g2)
        by (apply ps_upd_ok; [exact Hgok| exact Hhv| exact Hk1| lia| unfold POS_MAX; lia]).
      assert (Es2 : g_skip g2 = 0) by (change (g_skip g2) with (g_skip g - g_skip g); lia).
      rewrite Es2. change (0 =? 0) with true. cbv iota.
      eapply evt_cut.
      { eapply gsk_have_done with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (skip := g_skip g);
          first [exact HAlo | exact HAal | exact FRK' | exact ST' | exact Hhead | exact MI | (rewrite pg_sp'; lia) | lia]. }
      intros ms2 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 &
                  -> & MU2 & WM2 & MI2 & STK2 & GH2).
      rewrite ret_pc_even by (unfold PC_GRD_SKIPRET; lia).
      assert (MU2h : munch [(A, A + 184)] m m2) by (exact (pg_munch_A m m2 A (A + 136) ltac:(lia) ltac:(lia) MU2)).
      assert (Hgf2 : gzh st m2 A (Some g2)).
      { refine (pg_rel_hd st m m2 g g2 A nxt (nxt + g_skip g) inp outp (g_start g) (g_skip g) (g_skip g - g_skip g) ni
                  no no ti to (g_how g) (g_eof g) (g_eof g) (g_past g) (g_past g) rst ao ao pad0 pad1 p1 p2 Hfile Hgok2
                  HA' HA63 Hfields Hmem Hz Hdisj Hrng Hsrcx MU2h WM2 GH2 _
                  (ps_upd_fields addr g (g_skip g) inp outp nxt (g_start g) (g_skip g) ni no (g_how g) (g_eof g)
                     (g_past g) rst ao Hfields Hm Hk1)
                  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
        change (s_ain (g_strm g2)) with (s_ain (g_strm g)).
        eapply rw_cells_transport; [exact Hzs| exact MU2| exact WM2|].
        cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
      pose proof (sk_ret st m m2 g g2 Hsk MU2h WM2 MI2 Hgf2 (ps_upd_er g (g_skip g) Her Hm Hk1) Hm
                    (pg_rd_same g g2 st Hrok eq_refl eq_refl) eq_refl) as Hinv2.
      apply evt_done. cbn [fst snd]. change (0 =? -1) with false. cbv iota.
      apply (BACK st m2 g2); [exact Hinv2| exact (Hbs_away m2 MU2h WM2)| | | exact Hfd| | exact Hfc].
      * change (x_pos (g_x g2)) with (x_pos (g_x g) + g_skip g). lia.
      * rewrite (gz_ok_seek g2 Hgok2), Es2. reflexivity.
      * change (x_pos (g_x g2)) with (x_pos (g_x g) + g_skip g). lia.
    + (* all of [out] goes: the count stays positive, the skip loop again *)
      replace (Z.min (g_skip g) (x_have (g_x g))) with (x_have (g_x g)) by lia.
      assert (Hk1 : 0 < x_have (g_x g) <= x_have (g_x g)) by lia.
      set (g2 := ps_upd g (x_have (g_x g))).
      assert (Hgok2 : gz_ok g2)
        by (apply ps_upd_ok; [exact Hgok| exact Hhv| exact Hk1| lia| unfold POS_MAX; lia]).
      assert (Es2 : g_skip g2 = g_skip g - x_have (g_x g)) by reflexivity.
      replace (g_skip g2 =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite Es2; lia). cbv iota.
      eapply implM_evt.
      { eapply gsk_have_more with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (skip := g_skip g);
          first [exact HAlo | exact HAal | exact FRK' | exact Hhead | exact MI | (rewrite pg_sp'; lia) | lia]. }
      intros ms2 (y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m2 &
                  -> & FRK2 & GH2 & MU2 & WM2 & MI2).
      assert (MU2h : munch [(A, A + 184)] m m2) by (exact (pg_munch_A m m2 A (A + 136) ltac:(lia) ltac:(lia) MU2)).
      assert (Hgf2 : gzh st m2 A (Some g2)).
      { refine (pg_rel_hd st m m2 g g2 A nxt (nxt + x_have (g_x g)) inp outp (g_start g) (g_skip g)
                  (g_skip g - x_have (g_x g)) ni no no ti to (g_how g) (g_eof g) (g_eof g) (g_past g) (g_past g) rst ao ao
                  pad0 pad1 p1 p2 Hfile Hgok2 HA' HA63 Hfields Hmem Hz Hdisj Hrng Hsrcx MU2h WM2 GH2 _
                  (ps_upd_fields addr g (x_have (g_x g)) inp outp nxt (g_start g) (g_skip g) ni no (g_how g) (g_eof g)
                     (g_past g) rst ao Hfields Hm Hk1)
                  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
        change (s_ain (g_strm g2)) with (s_ain (g_strm g)).
        eapply rw_cells_transport; [exact Hzs| exact MU2| exact WM2|].
        cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
      pose proof (sk_inv_head st m m2 g g2 Hsk MU2h WM2 MI2 Hgf2 (ps_upd_er g (x_have (g_x g)) Her Hm Hk1) Hm
                    (pg_rd_same g g2 st Hrok eq_refl eq_refl) eq_refl) as Hsk2.
      eapply IH; [exact Hsk2| rewrite Es2; lia| exact Hbl| exact (Hbs_away m2 MU2h WM2)| | exact Hfd| | exact Hfc].
      * change (x_pos (g_x g2)) with (x_pos (g_x g) + x_have (g_x g)). rewrite Es2. lia.
      * change (x_pos (g_x g2)) with (x_pos (g_x g) + x_have (g_x g)). lia.
Qed.

(** gz_read's entry with [len0 <> 0]: a pending seek (cleared, then gz_skip), then the copy loop. *)
Lemma pg_entry : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (bs : list byte),
  gzh sE mE A (Some g0) -> gz_erG (Some g0) -> g_mode g0 = GZ_READ -> rd_okG rd_file (Some g0) sE ->
  client c sE sp Bf len0 -> Z.of_nat (length bs) = len0 -> u8arr usegs mE Bf bs -> gz_room (Some g0) len0 ->
  frm0 fc ->
  implM usegs (gz_skip_pending gops gfuel g0) sE
    (fun r s' ms' => if snd r =? -1 then evt usegs (Q (fst r, []) s') ms'
                     else implM usegs (gz_read_loop gops gfuel gfuel (fst r) len0 []) s'
                            (fun x s'' ms'' => evt usegs (Q (pr_fin x) s'') ms'') ms')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz Bf) (wz len0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GZ_RD) fc None mE (seg_rom usegs)).
Proof.
  intros t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc bs Hgf Her Hm Hrok Hcl Hbl Hbs Hroom Hfc. laws.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g0 eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as (_ & _ & _ & _ & _ & Hsk & _). subst skip.
  pose proof (pg_src g0 Her Hm) as Hsrc.
  pose proof Hgok as (_ & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _).
  unfold POS_MAX in Ok3.
  pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK. pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI.
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hbelow.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hbelow.
  (* 1.4: gz_used is x.pos + skip, and the ghost seek is (skip <> 0) *)
  pose proof (gz_used_ok g0 Hgok) as Eu0.
  pose proof (gz_ok_seek g0 Hgok) as Esk0.
  (* the frame push: the invariant at the frame's sp, the buffer untouched *)
  assert (Hpush : forall m1, munch [(lo, bv_unsigned sp)] mE m1 -> wmono usegs mE m1 -> mem_inv usegs m1 ->
            grd_frame m1 sp ra s0 s1 s2 s3 s4 s5 s6 -> pg_inv sE m1 g0 /\ u8arr usegs m1 Bf bs).
  { intros m1 MU WM MI1 FR1.
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g0))) mE m1).
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    split.
    - refine (conj _ (conj (Lloc c sE mE m1 sp [(Bf, Bf + len0)] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia])) (conj FR1 (conj _ (conj Her (conj Hm
             (conj Hrok Hcl))))))).
      + exact (Lpush c sE mE m1 _ sp (wz (bv_unsigned sp + -80)) tp lo HenvE ltac:(rewrite pg_sp'; lia) MU' WM MI1).
      + eapply pg_gzf_away; [exact Hgf0| exact Hsrc| exact MU| exact WM|].
        eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
        split; [lia| exact I].
    - eapply u8arr_transport; [exact Hbs| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I]. }
  destruct (Z.eq_dec (g_skip g0) 0) as [Ek0|Ek].
  - (* no skip pending: the copy loop *)
    unfold gz_skip_pending. rewrite Ek0. cbn [negb Z.eqb].
    apply pg_implM_gret. cbv beta. cbn [fst snd]. change (0 =? -1) with false. cbv iota.
    pose proof Hhead as GH0. rewrite Ek0 in GH0.
    eapply evt_mono.
    { eapply grd_noskip with (A := A) (lo := lo) (have := x_have (g_x g0)) (nxt := nxt) (len := len0) (buf := Bf);
        first [exact HAlo | exact HAal | exact STK | exact GH0 | exact MI | lia]. }
    intros ms1 H1.
    destruct H1 as (ra1 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                    -> & FR1 & STK1 & _ & MU1 & WM1 & MI1).
    destruct (Hpush m1 MU1 WM1 MI1 FR1) as [Hinv1 Hbs1].
    eapply (pg_main gfuel g0 sE m1 [] bs len0 Bf 0); [unfold zlen; cbn; lia| unfold zlen; cbn; lia| reflexivity|
      exact Hinv1| lia| unfold gz_bytes; cbn [map]; apply pg_u8arr_nil; lia| exact Hbl| exact Hbs1|
      rewrite Eu0; lia| rewrite Esk0, Ek0; reflexivity| reflexivity| lia| exact Hfc].
  - (* a skip pending (1.4: the count is state->skip): gz_read's frame, then gz_skip(state): its frame, its loop *)
    unfold gz_skip_pending, gz_skip.
    replace (negb (g_skip g0 =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Ek); reflexivity). cbv iota.
    eapply implM_evt.
    { eapply grd_toskip with (A := A) (lo := lo) (have := x_have (g_x g0)) (nxt := nxt) (len := len0) (buf := Bf)
        (skip := g_skip g0);
        first [exact HAlo | exact HAal | exact STK | exact Hhead | exact MI | lia]. }
    intros ms1 (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                -> & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
    destruct (Hpush m1 MU1 WM1 MI1 FR1) as [Hinv1 Hbs1].
    assert (STK1' : stk usegs m1 lo (bv_unsigned (wz (bv_unsigned sp + -80)))).
    { rewrite pg_sp'. replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia. exact STK1. }
    eapply implM_evt.
    { eapply gsk_entry with (A := A) (lo := lo);
        first [exact HAlo | exact HAal | exact STK1' | exact MI1 | (rewrite pg_sp'; lia) | lia]. }
    intros ms3 (a0' & m3 & -> & FRK3 & STK3 & MU3 & WM3 & MI3).
    pose proof (sk_entry sE m1 m3 g0 Hinv1 MU3 WM3 MI3 FRK3 STK3) as Hsk3.
    assert (Hbs3 : u8arr usegs m3 Bf bs).
    { eapply u8arr_transport; [exact Hbs1| exact MU3| exact WM3|]. cbn [disjoint_from]. split; [|exact I].
      rewrite pg_sp'. destruct HBfs; lia. }
    eapply (pg_skip gfuel g0 sE m3 bs); [exact Hsk3| lia| exact Hbl| exact Hbs3| rewrite Eu0; lia| reflexivity| lia|
                                       exact Hfc].
Qed.

End Paths.

Theorem gz_read_okGN :
  gz_read_stmtGN usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client
    rd_file.
Proof.
  unfold gz_read_stmtGN, gz_contract, call_contract. intros g file Bf len Hlen Hroom Himg.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (Hlive & Ha1 & Ha2 & HBf0 & HBf63 & Hcl & bs & Hbl & Hbs).
  destruct Hlive as ([Hf Ha0] & Hmode & Her & Hrok).
  subst a1 a2. laws.
  change (wz (gzio_pc_u FGz_read)) with (wz GZ_RD).
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  pose proof (pg_client_stack c s m _ sp tp lo Bf len Henv Hcl) as HBfs.
  assert (HAal8 : addr (g_self g) mod 8 = 0).
  { pose proof (LALIGN _ _ _ _ _ _ _ Henv) as HL16. pose proof (Forall_inv HL16) as H16. cbn [fst] in H16.
    rewrite (Z.div_mod (addr (g_self g)) 16) by lia. rewrite H16, Z.add_0_r.
    replace (16 * (addr (g_self g) / 16)) with ((2 * (addr (g_self g) / 16)) * 8) by lia. apply Z.mod_mul. lia. }
  destruct (Z.eq_dec len 0) as [E0|Hl0].
  - (* len = 0: 0 at once *)
    rewrite E0. unfold gz_read. replace (0 =? 0) with true by reflexivity. cbv iota. apply pg_implM_gret.
    pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
    eapply evt_mono; [eapply grd_len0 with (A := addr (g_self g)) (lo := lo); first [exact HAlo | exact STK | exact MI | lia]|].
    intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & STK' & _).
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m').
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    destruct (Lown c s m m' _ sp tp lo Henv MU' WM MI') as [Henv' Hfr'].
    pose proof (pg_src g Her Hmode) as Hsrc.
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv'|].
    split; [exact (Lmono c s s m m' sp sp [] _ Hfr' ltac:(lia) (fun x _ => I))|].
    split; [apply keeps_nil|].
    cbn [fst snd]. split; [reflexivity|]. split.
    + unfold rd_afterG. split; [|exact (conj Her Hrok)].
      eapply pg_gzf_away; [exact Hf0| exact Hsrc| exact MU| exact WM|].
      eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
      split; [lia| exact I].
    + split; [unfold gz_bytes; cbn [map]; apply bytes_at_nil; lia|]. split; [exact Hmode| split; [lia|]].
      split; [unfold zlen; cbn; lia|].
      split; [exists []; split; [reflexivity| apply pg_u8arr_nil; lia]| split; [reflexivity| lia]].
  - eapply pr_model_read; first [exact gret_mret | exact gbind_mbind | exact gunr_munr | idtac].
    1: exact Hl0.
    eapply (pg_entry ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g (addr (g_self g)) Bf len);
      first [exact HAlo | exact HAal8 | exact Henv | exact Hlo | exact Hsp | exact Hlo0 | exact Hsp63 | exact HAlo | exact Hnz | exact HBf0 |
             exact HBf63 | exact HBfs | exact Hf0 | exact Her | exact Hmode | exact Hrok | exact Hcl | exact Hbl |
             exact Hbs | exact Hroom | exact (Hroom g eq_refl) | exact Hfc | exact Himg | lia].
Qed.

End ReadS.
