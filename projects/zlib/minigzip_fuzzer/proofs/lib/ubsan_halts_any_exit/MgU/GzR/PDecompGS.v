(*        2026-11-12 (minigzip at zlib 1.4): NEW text, the shared part of gz_decomp's G contract.  Its kit lemmas and
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
   relation lemmas are        's (the 1.3.1 GzR/PDecompG.v, md5 c23a472868ec72a09d3c526e6c56d210, lines 29-613),
   carried to 1.4's record shapes; the context is one class ([DCtx]) so that the two destination texts
   (GzR/PDecompGO.v, GzR/PDecompGU.v) and the top text (GzR/PDecompG.v) share it by one instance.  Marks: [14]. *)
(** MgU copy at zlib 1.4 (      , 2026-11-12): the plain 1.4 text of union u6 (below) over [usegs], minigzip's
    UBSan image MU, with the MgU copies of its GzR imports and MU's pcs. *)

(** * GzR.PDecompGS — gz_decomp's contract on a GZP of any content (zlib 1.4): what both destinations share

    - the kit: cells side by side, the z_stream head's next_out / avail_out cells, the literal messages of 1.4's
      plain image, gz_error's handle in [PFetchGM.gerro]'s form;
    - [DCtx]: the context of the whole walk (the callees' contracts: gz_avail's d form, inflate's N form, gz_error;
      the environment laws; the stack premises of 1.4's 96-byte frame);
    - the relation lemmas: a read handle's relation in the model's terms, the handles after the tail's stores and
      after an inflate call. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image ITree
  ITreeLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws GzDeflCalls
  GzContractsRs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContracts GzReadCalls GzRFrame RLook PAvail
  GzReadContractsG GzReadContractsGN GzReadCallsG RAvail RAvailG PAvailG PFetchGM PFetchGR RDecompG PDecompGM.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzComp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzCompU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
(* No single tactic of this walk needs a minute; a longer one is a mistake to see at once. *)

(** Cells side by side (       's PLookG lemma, the second address as an equation). *)
Lemma pfd_rw_cells_app : forall m A B cs1 cs2,
  rw_cells usegs m A cs1 -> rw_cells usegs m B cs2 -> B = A + Z.of_nat (cells_size cs1) ->
  rw_cells usegs m A (cs1 ++ cs2).
Proof.
  intros m A B cs1 cs2 [[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)] ->.
  pose proof (cells_bytes_length cs1 W1) as L1.
  unfold rw_cells, cells_at. rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split; [split; [split; assumption|] |].
  - split; [exact B1|]. rewrite L1. exact B2.
  - split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
    + apply HW1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply HW2. lia.
Qed.

(** The z_stream head with next_out / avail_out as their own cells hold them. *)
Lemma pfd_zs_fix : forall m S ni ai ti no ao to p1 p2 no' ao',
  rw_cells usegs m S (zs_head ni ai ti no ao to p1 p2) -> rw_cells usegs m (S + 24) [C8 (wz no'); C4 (wz ao')] ->
  rw_cells usegs m S (zs_head ni ai ti no' ao' to p1 p2).
Proof.
  intros m S ni ai ti no ao to p1 p2 no' ao' H Hc. unfold zs_head in *.
  change [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to)]
    with ([C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)] ++ [C8 (wz no); C4 (wz ao)] ++ [CB 4 p2; C8 (wz to)]) in H.
  apply rw_cells_app_rs in H. destruct H as [H1 H]. apply rw_cells_app_rs in H. destruct H as [_ H3].
  change [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no'); C4 (wz ao'); CB 4 p2; C8 (wz to)]
    with ([C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)] ++ [C8 (wz no'); C4 (wz ao')] ++ [CB 4 p2; C8 (wz to)]).
  apply (pfd_rw_cells_app m S (S + 24)); [exact H1| |].
  2: { change (Z.of_nat (cells_size [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)])) with 24. reflexivity. }
  apply (pfd_rw_cells_app m (S + 24) (S + 36)); [exact Hc| |].
  2: { change (Z.of_nat (cells_size [C8 (wz no'); C4 (wz ao')])) with 12. lia. }
  change (Z.of_nat (cells_size [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)])) with 24 in H3.
  change (Z.of_nat (cells_size [C8 (wz no); C4 (wz ao)])) with 12 in H3.
  replace (S + 36) with (S + 24 + 12) by lia. exact H3.
Qed.

(** A run of model bytes in three pieces. *)
Lemma pfd_u8arr_split3 : forall m a (l1 l2 l3 : list Z),
  u8arr usegs m a (gz_bytes (l1 ++ l2 ++ l3)) <->
  u8arr usegs m a (gz_bytes l1) /\ u8arr usegs m (a + zlen l1) (gz_bytes l2)
  /\ u8arr usegs m (a + zlen l1 + zlen l2) (gz_bytes l3).
Proof.
  intros m a l1 l2 l3. rewrite !GzComp.gzbytes_app, !GzCompU.u8arr_app. unfold gz_bytes, zlen. rewrite !length_map.
  tauto.
Qed.

(** A list as the bytes before a window, the window, the rest. *)
Lemma pfd_split3 : forall (l : list Z) o n, 0 <= o -> 0 <= n -> o + n <= zlen l ->
  l = firstn (Z.to_nat o) l ++ lsub l o n ++ skipn (Z.to_nat (o + n)) l.
Proof.
  intros l o n H1 H2 H3. unfold lsub, zlen in *.
  transitivity (firstn (Z.to_nat o) l ++ skipn (Z.to_nat o) l); [symmetry; apply firstn_skipn|]. f_equal.
  transitivity (firstn (Z.to_nat n) (skipn (Z.to_nat o) l) ++ skipn (Z.to_nat n) (skipn (Z.to_nat o) l));
    [symmetry; apply firstn_skipn|]. f_equal.
  rewrite skipn_skipn. f_equal. lia.
Qed.

(** [out] after a round: the bytes before the window, the round's output at the window's front, the rest. *)
Lemma pfd_lput_win : forall (l outb : list Z) off n, 0 <= off -> 0 <= n -> off + n <= zlen l -> zlen outb <= n ->
  lput l off outb = firstn (Z.to_nat off) l ++ lput (lsub l off n) 0 outb ++ skipn (Z.to_nat (off + n)) l.
Proof.
  intros l outb off n H1 H2 H3 H4. unfold lput, lsub, zlen in *.
  change (Z.to_nat 0) with 0%nat. cbn [firstn app Nat.add].
  assert (EL : length (skipn (Z.to_nat off) l) = (length l - Z.to_nat off)%nat) by apply length_skipn.
  assert (E1 : skipn (Z.to_nat off + length outb) l = skipn (length outb) (skipn (Z.to_nat off) l))
    by (rewrite skipn_skipn; f_equal; lia).
  assert (E2 : skipn (length outb) (skipn (Z.to_nat off) l)
               = skipn (length outb) (firstn (Z.to_nat n) (skipn (Z.to_nat off) l))
                 ++ skipn (Z.to_nat n) (skipn (Z.to_nat off) l)).
  { transitivity (skipn (length outb) (firstn (Z.to_nat n) (skipn (Z.to_nat off) l)
                                       ++ skipn (Z.to_nat n) (skipn (Z.to_nat off) l)));
      [rewrite firstn_skipn; reflexivity|].
    rewrite skipn_app, length_firstn.
    replace (length outb - Init.Nat.min (Z.to_nat n) (length (skipn (Z.to_nat off) l)))%nat with 0%nat by lia.
    reflexivity. }
  assert (E3 : skipn (Z.to_nat n) (skipn (Z.to_nat off) l) = skipn (Z.to_nat (off + n)) l)
    by (rewrite skipn_skipn; f_equal; lia).
  rewrite E1, E2, E3. rewrite <- !app_assoc. reflexivity.
Qed.

(** The z_stream head's next_out / avail_out cells. *)
Lemma pfd_zs_out : forall m S ni ai ti no ao to p1 p2,
  rw_cells usegs m S (zs_head ni ai ti no ao to p1 p2) -> rw_cells usegs m (S + 24) [C8 (wz no); C4 (wz ao)].
Proof.
  intros m S ni ai ti no ao to p1 p2 H. unfold zs_head in H.
  change [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to)]
    with ([C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)] ++ [C8 (wz no); C4 (wz ao)] ++ [CB 4 p2; C8 (wz to)]) in H.
  apply rw_cells_app_rs in H. destruct H as [_ H]. apply rw_cells_app_rs in H. destruct H as [H _].
  change (Z.of_nat (cells_size [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)])) with 24 in H. exact H.
Qed.

(** A literal message: gz_error's premises from its bytes and the rodata after its NUL. *)
Lemma pfd_lit : forall m M msg sl, mem_inv usegs m -> 0 <= M -> M + zlen msg + 1 + Z.of_nat (length sl) <= 2 ^ 64 ->
  ro_bytes usegs M (gz_bytes (msg ++ [0])) -> ro_bytes usegs (M + zlen msg + 1) sl ->
  (- (M + zlen msg + 1)) mod 8 <= Z.of_nat (length sl) -> Forall (fun c => 0 < c < 256) msg ->
  cstr usegs m M msg /\ ro_bytes usegs M (gz_bytes (msg ++ [0]))
  /\ exists sl', ro_bytes usegs (M + zlen msg + 1) sl' /\ (- (M + zlen msg + 1)) mod 8 <= Z.of_nat (length sl')
                 /\ M + zlen msg + 1 + Z.of_nat (length sl') <= 2 ^ 64.
Proof.
  intros m M msg sl MI H0 H1 Hro Hsl Hm8 Hc. split; [split; [|exact Hc]|].
  - apply ro_bytes_at; [exact MI| exact H0| |exact Hro].
    unfold gz_bytes, zlen in *. rewrite length_map, length_app. cbn [length]. lia.
  - split; [exact Hro|]. exists sl. split; [exact Hsl| split; assumption].
Qed.

(** [14] The slack after a literal is read off 1.4's plain image (8 bytes of rodata after its NUL). *)
Local Ltac pfd_lit_tac m MI M msg :=
  let o := eval vm_compute in (image_bytes usegs (M + zlen msg + 1) 8) in
  lazymatch o with
  | Some ?sl =>
      apply (pfd_lit m _ _ sl); [exact MI| vm_compute; discriminate| vm_compute; discriminate
      | apply ro_bytes_b_sound; vm_compute; reflexivity
      | apply ro_bytes_b_sound; vm_compute; reflexivity
      | vm_compute; discriminate| repeat (apply Forall_cons; [lia|]); apply Forall_nil]
  end.

Lemma pfd_lit_eof : forall m, mem_inv usegs m ->
  cstr usegs m GDC_MSG_EOF msg_unexpected_eof /\ ro_bytes usegs GDC_MSG_EOF (gz_bytes (msg_unexpected_eof ++ [0]))
  /\ exists sl, ro_bytes usegs (GDC_MSG_EOF + zlen msg_unexpected_eof + 1) sl
                /\ (- (GDC_MSG_EOF + zlen msg_unexpected_eof + 1)) mod 8 <= Z.of_nat (length sl)
                /\ GDC_MSG_EOF + zlen msg_unexpected_eof + 1 + Z.of_nat (length sl) <= 2 ^ 64.
Proof. intros m MI. unfold msg_unexpected_eof. pfd_lit_tac m MI GDC_MSG_EOF msg_unexpected_eof. Qed.

Lemma pfd_lit_corrupt : forall m, mem_inv usegs m ->
  cstr usegs m GDC_MSG_CORRUPT msg_inflate_corrupt
  /\ ro_bytes usegs GDC_MSG_CORRUPT (gz_bytes (msg_inflate_corrupt ++ [0]))
  /\ exists sl, ro_bytes usegs (GDC_MSG_CORRUPT + zlen msg_inflate_corrupt + 1) sl
                /\ (- (GDC_MSG_CORRUPT + zlen msg_inflate_corrupt + 1)) mod 8 <= Z.of_nat (length sl)
                /\ GDC_MSG_CORRUPT + zlen msg_inflate_corrupt + 1 + Z.of_nat (length sl) <= 2 ^ 64.
Proof. intros m MI. unfold msg_inflate_corrupt. pfd_lit_tac m MI GDC_MSG_CORRUPT msg_inflate_corrupt. Qed.

Lemma pfd_lit_data : forall m, mem_inv usegs m ->
  cstr usegs m GDC_MSG_DATA msg_data_error /\ ro_bytes usegs GDC_MSG_DATA (gz_bytes (msg_data_error ++ [0]))
  /\ exists sl, ro_bytes usegs (GDC_MSG_DATA + zlen msg_data_error + 1) sl
                /\ (- (GDC_MSG_DATA + zlen msg_data_error + 1)) mod 8 <= Z.of_nat (length sl)
                /\ GDC_MSG_DATA + zlen msg_data_error + 1 + Z.of_nat (length sl) <= 2 ^ 64.
Proof. intros m MI. unfold msg_data_error. pfd_lit_tac m MI GDC_MSG_DATA msg_data_error. Qed.

Lemma pfd_lit_oom : forall m, mem_inv usegs m ->
  cstr usegs m GDC_MSG_OOM msg_out_of_memory /\ ro_bytes usegs GDC_MSG_OOM (gz_bytes (msg_out_of_memory ++ [0]))
  /\ exists sl, ro_bytes usegs (GDC_MSG_OOM + zlen msg_out_of_memory + 1) sl
                /\ (- (GDC_MSG_OOM + zlen msg_out_of_memory + 1)) mod 8 <= Z.of_nat (length sl)
                /\ GDC_MSG_OOM + zlen msg_out_of_memory + 1 + Z.of_nat (length sl) <= 2 ^ 64.
Proof. intros m MI. unfold msg_out_of_memory. pfd_lit_tac m MI GDC_MSG_OOM msg_out_of_memory. Qed.

(** A message in rodata is not at address 0. *)
Lemma pfd_ro_nz : forall P bs, ro_bytes usegs P (gz_bytes (bs ++ [0])) -> P <> 0.
Proof.
  intros P bs H ->. assert (E : exists b rest, gz_bytes (bs ++ [0]) = b :: rest).
  { destruct bs as [|c bs]; do 2 eexists; reflexivity. }
  destruct E as (b & rest & E). rewrite E in H. destruct H as [[_ Hra] _]. vm_compute in Hra. discriminate Hra.
Qed.

(** gz_error's handle with [out] as it was, in [PFetchGM.gerro]'s form. *)
Lemma gerro_same : forall {ptr DS IS : Type} (g : gzst ptr DS IS) h e mg,
  set_msg mg (set_err e (set_have h g)) = gerro g h e mg (b_data (g_out g)).
Proof.
  intros ptr DS IS g h e mg. unfold gerro.
  destruct g as [self [xh xn xp] mode fd path size want inb [op od] direct junk how again start eof past level strategy
                 reset skip seek err msg strm].
  reflexivity.
Qed.

(** [14] gz_error keeps x.have: its handle is [gerro] at the x.have it found. *)
Lemma gerro_keep : forall {ptr DS IS : Type} (g : gzst ptr DS IS) e mg,
  set_msg mg (set_err e g) = gerro g (x_have (g_x g)) e mg (b_data (g_out g)).
Proof.
  intros ptr DS IS g e mg. unfold gerro.
  destruct g as [self [xh xn xp] mode fd path size want inb [op od] direct junk how again start eof past level strategy
                 reset skip seek err msg strm].
  reflexivity.
Qed.

(** The position, the pending seek, the skip and the fd pass along (S2's [PFetchG.same_posG_trans], restated here so
    that gz_decomp's texts do not import gz_fetch's). *)
Lemma pfd_same_posG_trans : forall {ptr DS IS : Type} (g1 g2 g3 : gzst ptr DS IS),
  same_posG g1 g2 -> same_posG g2 g3 -> same_posG g1 g3.
Proof.
  intros ptr DS IS g1 g2 g3 (E1 & E2 & E3 & E4) (F1 & F2 & F3 & F4).
  split; [congruence| split; [congruence| split; congruence]].
Qed.

(* ------------------------------------------------------------------------- *)
(* [14] The statement                                                        *)
(* ------------------------------------------------------------------------- *)

Section Stmt14.
Variable segs : list Segment.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_file : St -> Z -> Prop.

Local Notation gzc := (gz_contract segs pc_of stack_of dblocks iblocks env frame).
Local Notation rliveG := (rd_liveG segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).
Local Notation rafterG := (rd_afterG segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).

(** gz_decomp(state) at zlib 1.4, called at [how = GZIP] with next_out / avail_out set by the caller: the window of
    [avail_out] >= 1 bytes at [Bo] is [out] at [next_out] ([user = false]: gz_fetch's call; what it writes is the
    handle's [out] after) or the caller's buffer ([user = true]: gz_read's direct branch; the bytes produced are at
    [Bo] after).  0 or -1 in a0.
    This is 1.3.1's [GzReadContractsGN.gz_decomp_stmtGrN] with three changes that 1.4's gz_decomp forces (lead
    11:48Z, ASK G1): (1) of the result only "0 -> the buffers exist" is said: 1.4 answers -1 whenever the last
    inflate code is not Z_OK / Z_STREAM_END, and for inflate's Z_BUF_ERROR it sets no error; (2) no clause says the
    relation holds as is after -1 at user = true: 1.4's tail stores x.have / x.next on every path, so the relation
    holds once the caller has stored x.have = 0, after both results; (3) x.have counts the bytes delivered after
    both results. *)
Definition gz_decomp_spec14 (g : G) (file Bo : Z) (user : bool) : Prop :=
  g_how g = GZIP -> 0 < s_aout (g_strm g) < 2 ^ 31 -> (user = true -> buf_offimg g Bo) ->
  gzc FGz_decomp (Some g) (gz_decomp gops gfuel g user)
    (if user then [(Bo, Bo + s_aout (g_strm g))] else []) (fun r => Some (fst (fst r)))
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       rliveG g file s m a0
       /\ rw_cells segs m (file + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz (s_aout (g_strm g)))]
       /\ (user = false -> exists p, b_ptr (g_out g) = Some p /\ Bo = addr p + s_nout (g_strm g)
                                     /\ 0 <= s_nout (g_strm g) /\ s_nout (g_strm g) + s_aout (g_strm g) <= 2 * g_size g)
       /\ (user = true -> rd_bufG segs client c s m sp Bo (s_aout (g_strm g))))
    (fun r s' m' a0' =>
       a0' = gzw (snd r) /\ (snd r = 0 \/ snd r = -1) /\ g_mode (fst (fst r)) = GZ_READ
       /\ (user = false -> rafterG file (Some (fst (fst r))) s' m')
       /\ (user = true -> rw_cells segs m' file [C4 (wz (x_have (g_x (fst (fst r)))))]
                          /\ forall m'' : mem,
                             (forall a : word, bv_unsigned a < file \/ file + 4 <= bv_unsigned a -> m'' a = m' a) ->
                             bytes_at segs m'' file (le4 (wz 0)) ->
                             rafterG file (Some (set_have 0 (fst (fst r)))) s' m'')
       /\ same_posG g (fst (fst r))
       /\ (user = true -> bytes_at segs m' Bo (gz_bytes (snd (fst r))) /\ rd_arrG segs m' Bo (s_aout (g_strm g)))
       /\ (snd r = 0 -> g_size (fst (fst r)) <> 0)
       /\ (user = true -> x_have (g_x (fst (fst r))) = zlen (snd (fst r))
                          /\ zlen (snd (fst r)) <= s_aout (g_strm g))).

(** gz_decomp's contract at zlib 1.4, both destinations; and one destination's half. *)
Definition gz_decomp_stmt14 : Prop := forall (g : G) (file Bo : Z) (user : bool), gz_decomp_spec14 g file Bo user.

Definition gz_decomp_half14 (user : bool) : Prop := forall (g : G) (file Bo : Z), gz_decomp_spec14 g file Bo user.

Lemma gz_decomp_stmt14_of : gz_decomp_half14 true -> gz_decomp_half14 false -> gz_decomp_stmt14.
Proof. intros Ht Hf g file Bo [|]; [exact (Ht g file Bo)| exact (Hf g file Bo)]. Qed.

End Stmt14.

(** [14] The context of gz_decomp's walk, as ONE class: the model's operations and their monad laws, the stack
    premises of 1.4's 96-byte frame, the relation's parameters, the environment and its laws, the callees' contracts
    (gz_error; gz_avail as gz_decomp calls it, next_out / avail_out as cells; inflate by its N form), and the
    client laws of the caller's-buffer destination. *)
Class DCtx {St ptr DS IS Cl : Type} : Type := {
  gops : gz_ops (@M St) ptr DS IS;
  gret_mret : forall (A : Type) (a : A), gret gops a = mret a;
  gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f;
  gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A;
  gfuel : nat;
  stack_of : gz_fn -> Z;
  inflate_stack : Z;
  Hsd96 : 96 <= stack_of FGz_decomp;
  Hsa : 96 + stack_of FGz_avail <= stack_of FGz_decomp;
  Hsi : 96 + inflate_stack <= stack_of FGz_decomp;
  Hsg : 96 + stack_of FGz_error <= stack_of FGz_decomp;
  addr : ptr -> Z;
  zrd : bool -> mem -> Z -> DS -> Prop;
  zri : mem -> Z -> IS -> Prop;
  d_tin : DS -> Z;
  d_tout : DS -> Z;
  i_tin : IS -> Z;
  i_tout : IS -> Z;
  dblocks : DS -> list (ptr * Z);
  iblocks : IS -> list (ptr * Z);
  env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop;
  frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop;
  client : Cl -> St -> word -> Z -> Z -> Prop;
  rd_file : St -> Z -> Prop;
  LAWS : env_laws usegs addr env frame client;
  law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo /\ bv_unsigned sp < 2 ^ 63;
  law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O);
  (* MU (      , 2026-11-12; as the 1.3.1 MgU walks' LALIGN): the state block is owned, so 16-aligned (UBSan checks
     gz_decomp's state pointer at its entry) *)
  LALIGN : law_owned_align addr env;
  zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
    disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
    Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
    zrd b m' S d;
  zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
    disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
    Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
    zri m' S i;
  zrd_keeps : forall b m m' S d, zrd b m S d ->
    keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d;
  zri_keeps : forall m m' S i, zri m S i ->
    keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i;
  GZERR : gz_error_stmt usegs gops gzio_pc_u stack_of addr env frame;
  (* a call keeps the fd reading its file *)
  rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_file s fd -> rd_file s' fd;
  (* gz_avail as gz_decomp calls it (next_out / avail_out as cells) *)
  AVAIL : gz_avail_stmtGd usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
            frame rd_file;
  (* inflate by its N form (G1 from the avail_in test, G2 from next_in in [in], G5 from er_rd's size bound; at
     user = false X = [], at user = true G3 and the client bounds from the statement's premise) *)
  INFLN : inflate_specN usegs gops inflate_stack addr zri i_tin i_tout iblocks env frame client;
  (* the caller's buffer across calls, below gz_decomp's frame, and each slice of it *)
  CLAWS : client_laws env frame client;
  CLSP : law_client_sp client;
  CLSUB : forall c s sp E n E' n', client c s sp E n -> E <= E' -> 0 <= n' -> E' + n' <= E + n -> client c s sp E' n'
}.

(** The environment laws, taken apart ([LAWS] is the class's; global, for the destination texts too). *)
Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

(** Conjunctions taken apart: in the hypotheses, in the goal (implications are left whole). *)
Ltac hsplit := repeat match goal with H : _ /\ _ |- _ => destruct H end.
(** ... one hypothesis only (a section hypothesis that is a conjunction cannot be cleared, and [hsplit] would
    loop on it). *)
Ltac hsp H :=
  lazymatch type of H with
  | _ /\ _ => let H1 := fresh in let H2 := fresh in destruct H as [H1 H2]; hsp H1; hsp H2
  | _ => idtac
  end.
Ltac gsplit := repeat match goal with |- _ /\ _ => split end.

Section DecompG.
Context {St ptr DS IS Cl : Type} {X : @DCtx St ptr DS IS Cl}.
Local Notation G := (gzst ptr DS IS).

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation rposG := (rd_posG usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).
Local Notation rliveG := (rd_liveG usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).
Local Notation rafterG := (rd_afterG usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).

(** A read handle's head, z_stream head and the rest of [gz_rel], with [how] / [eof] as the model has them
    ([PFetchG.pfg_rel_rd]). *)
Lemma pfd_rel_rd : forall (s : St) (m : mem) file (g : G),
  gzh s m file (Some g) -> g_mode g = GZ_READ ->
  exists nxt inp outp start skip ni no ti to past rst ao pad0 pad1 p1 p2,
    rw_cells usegs m file
      (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
               inp outp (g_direct g) (g_how g) start (g_eof g) past (g_level g) (g_strategy g) rst skip (g_seek g)
               (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1)
    /\ rw_cells usegs m (file + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt start skip ni no (g_how g) (g_eof g) past rst ao
    /\ gz_mem usegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (file + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g) /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ file = addr (g_self g) /\ gz_ok g /\ 0 < file /\ file + GZ_STATE_SIZE < 2 ^ 63.
Proof.
  intros s m file g [[Hfile Hrel] Hok] Hm. destruct (Hok g eq_refl) as (Hgok & H0 & H1).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _). destruct (Hfrd Hm) as (Est & Ehw & Eef & Eps). subst how eof.
  exists nxt, inp, outp, start, skip, ni, no, ti, to, past, rst, ao, pad0, pad1, p1, p2.
  repeat (split; [eassumption|]). repeat split; assumption.
Qed.

(** [14] The handle after stores to x.have, x.next, junk and how: the junk store after inflate, and gz_decomp's
    tail. *)
Definition gdT (hw jk xn hv : Z) (g : G) : G := set_how hw (set_junk jk (set_xnext xn (set_have hv g))).

Lemma gd_g4_T : forall had (g : G),
  gd_g4 had g = gdT (g_how g) (if s_aout (g_strm g) <? had then 0 else g_junk g) (x_next (g_x g)) (x_have (g_x g)) g.
Proof.
  intros had g. unfold gd_g4, gdT.
  destruct (s_aout (g_strm g) <? had);
    destruct g as [self [xh xn xp] mode fd path size want inb out direct junk how again start eof past level strategy
                   reset skip seek err msg strm]; reflexivity.
Qed.

Lemma gdtail_T : forall user had (g : G) r,
  gdtail user had g r
  = gdT (if r =? 1 then LOOK else g_how g) (if r =? 1 then 0 else g_junk g)
        (if user then x_next (g_x g) else s_nout (g_strm g) - (had - s_aout (g_strm g)))
        (had - s_aout (g_strm g)) g.
Proof.
  intros user had g r. unfold gdtail, gdT. change Z_STREAM_END with 1.
  destruct (r =? 1), user;
    destruct g as [self [xh xn xp] mode fd path size want inb out direct junk how again start eof past level strategy
                   reset skip seek err msg strm]; reflexivity.
Qed.

(** [gz_fields] passes from a read handle to a read handle with the same buffers and scalars: how / eof are the new
    handle's, x.next is pinned by the new x.have, next_out / avail_out are free (a read handle pins neither). *)
Lemma pfd_fields_rd : forall (g g' : G) inp outp nxt start skip ni no how eof past rst ao nxt' no' ao',
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  g_mode g = GZ_READ -> g_mode g' = GZ_READ -> g_size g' = g_size g -> g_in g' = g_in g ->
  b_ptr (g_out g') = b_ptr (g_out g) -> g_start g' = g_start g -> g_past g' = g_past g -> g_skip g' = g_skip g ->
  (s_ain (g_strm g') <> 0 -> s_ain (g_strm g) <> 0 /\ s_src (g_strm g') = s_src (g_strm g)) ->
  (out_live g' -> x_have (g_x g') <> 0 -> nxt' = outp + x_next (g_x g')) ->
  gz_fields addr g' inp outp nxt' start skip ni no' (g_how g') (g_eof g') past rst ao'.
Proof.
  intros g g' inp outp nxt start skip ni no how eof past rst ao nxt' no' ao'
         (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9) Hm Hm' Esz Ein Eop Est Eps Esk Hsrc Hn.
  destruct (H4 Hm) as (E1 & E2 & E3 & E4).
  assert (Hol : out_live g' -> out_live g).
  { unfold out_live. rewrite Esz. intros [K _]. split; [exact K| left; exact Hm]. }
  unfold gz_fields. gsplit.
  - rewrite Esz, Ein. exact H1.
  - intros L. rewrite Eop. exact (H2 (Hol L)).
  - intros L Hh. exact (Hn L (Hh Hm')).
  - intros _. rewrite Est, Eps. split; [exact E1|]. split; [reflexivity|]. split; [reflexivity| exact E4].
  - intros N. exfalso. exact (N Hm').
  - rewrite Esk. exact H6.
  - intros N. destruct (Hsrc N) as [N' E]. rewrite E. exact (H7 N').
  - intros (_ & W & _). exfalso. rewrite Hm' in W. unfold GZ_READ, GZ_WRITE in W. lia.
  - intros W. exfalso. rewrite Hm' in W. unfold GZ_READ, GZ_WRITE in W. lia.
Qed.

Lemma pfd_in_int_LOOK : in_int LOOK.
Proof. unfold in_int, LOOK. lia. Qed.

Lemma pfd_in_int_1 : in_int 1.
Proof. unfold in_int. lia. Qed.

Lemma pfd_ok_T : forall (g : G) hw jk xn hv, gz_ok g -> in_int hw -> 0 <= hv < 2 ^ 31 -> 0 <= xn <= 2 * g_size g ->
  gz_ok (gdT hw jk xn hv g).
Proof. intros g hw jk xn hv H Hh Hv Hx. unfold gz_ok in H |- *. hsplit. gsplit; assumption. Qed.

Lemma pfd_ok_err : forall (g : G) h e mg, gz_ok g -> (h = 0 \/ h = x_have (g_x g)) -> in_int e ->
  gz_ok (set_msg mg (set_err e (set_have h g))).
Proof.
  intros g h e mg H Hh He. unfold gz_ok in H |- *. hsplit. gsplit; try assumption.
  all: destruct Hh as [-> | ->]; first [assumption | (change (0 <= 0); lia) | (change (0 < 2 ^ 31); lia)].
Qed.

(** The trailing-garbage exit's handle: avail_in = 0, eof, how = LOOK. *)
Lemma pfd_ok_trail : forall (g : G), gz_ok g -> gz_ok (set_how LOOK (set_eof 1 (set_ain 0 g))).
Proof.
  intros g H. unfold gz_ok in H |- *. hsplit.
  gsplit; first [assumption | exact pfd_in_int_LOOK | exact pfd_in_int_1 | (change (0 <= 0); lia)
                | (change (0 < 2 ^ 32); lia)].
Qed.

Lemma pfd_er_trail : forall (g : G), er_rd g -> g_mode g = GZ_READ -> g_err g <> Z_BUF_ERROR ->
  er_rd (set_how LOOK (set_eof 1 (set_ain 0 g))).
Proof.
  intros g H Hm Hb _.
  destruct (H Hm) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18
                      & E19 & E20).
  refine (conj _ (conj _ (conj _ (conj E4 (conj _ (conj _ (conj _ (conj E8 (conj E9 (conj E10 (conj E11
         (conj E12 (conj E13 (conj E14 (conj E15 (conj E16 (conj E17 (conj _ (conj E19 E20))))))))))))))))))).
  - left. reflexivity.
  - intros E. exfalso. change (LOOK = COPY) in E. unfold LOOK, COPY in E. lia.
  - intros E. exfalso. change (LOOK = GZIP) in E. unfold LOOK, GZIP in E. lia.
  - right. reflexivity.
  - intros _. split; reflexivity.
  - intros N. exfalso. apply N. reflexivity.
  - intros E. exfalso. exact (Hb E).
Qed.

(** [er_rd] for [gdT]: how as it was or LOOK (then no Z_BUF_ERROR is pending), junk as it was or 0, x.next within
    [out] while x.have is not 0. *)
Lemma pfd_er_T : forall (g : G) hw jk xn hv, er_rd g -> g_mode g = GZ_READ ->
  (hw = g_how g \/ hw = LOOK) -> (hw = LOOK -> g_err g <> Z_BUF_ERROR) -> (jk = g_junk g \/ jk = 0) ->
  (hv <> 0 -> 0 <= xn /\ xn + hv <= 2 * g_size g) ->
  er_rd (gdT hw jk xn hv g).
Proof.
  intros g hw jk xn hv H Hm Hhw Hb Hjk Hx _.
  destruct (H Hm) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18
                      & E19 & E20).
  assert (J : jk = -1 \/ jk = 0 \/ jk = 1) by (destruct Hjk as [-> | ->]; [exact E19| right; left; reflexivity]).
  destruct Hhw as [-> | ->].
  - exact (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 (conj E6 (conj E7 (conj Hx (conj E9 (conj E10 (conj E11
           (conj E12 (conj E13 (conj E14 (conj E15 (conj E16 (conj E17 (conj E18 (conj J E20))))))))))))))))))).
  - refine (conj _ (conj _ (conj _ (conj E4 (conj E5 (conj _ (conj E7 (conj Hx (conj E9 (conj E10 (conj E11
           (conj E12 (conj E13 (conj E14 (conj E15 (conj E16 (conj E17 (conj _ (conj J E20))))))))))))))))))).
    + left. reflexivity.
    + intros E. exfalso. change (LOOK = COPY) in E. unfold LOOK, COPY in E. lia.
    + intros E. exfalso. change (LOOK = GZIP) in E. unfold LOOK, GZIP in E. lia.
    + intros E. split; [exact (proj1 (E6 E))| reflexivity].
    + intros E. exfalso. exact (Hb eq_refl E).
Qed.

(** [er_rd]'s clauses by name (it has 20 conjuncts at zlib 1.4 + S2's er_rd edition). *)
Lemma pfd_er_again : forall g : G, er_rd g -> g_mode g = GZ_READ -> g_again g = 0.
Proof.
  intros g H Hm.
  destruct (H Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). exact E.
Qed.

Lemma pfd_er_junk : forall g : G, er_rd g -> g_mode g = GZ_READ -> g_junk g = -1 \/ g_junk g = 0 \/ g_junk g = 1.
Proof.
  intros g H Hm.
  destruct (H Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _). exact E.
Qed.

Lemma pfd_er_zinf : forall g : G, er_rd g -> g_mode g = GZ_READ -> g_size g <> 0 -> exists i, s_z (g_strm g) = ZInf i.
Proof.
  intros g H Hm Hs. destruct (H Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E14 & _). exact (E14 Hs).
Qed.

Lemma pfd_er_nobuf : forall g : G, er_rd g -> g_mode g = GZ_READ -> s_ain (g_strm g) <> 0 -> g_err g <> Z_BUF_ERROR.
Proof.
  intros g H Hm N E.
  destruct (H Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E18 & _).
  destruct (E18 E) as (_ & E' & _). contradiction.
Qed.

Lemma pfd_er_gzip_size : forall g : G, er_rd g -> g_mode g = GZ_READ -> g_how g = GZIP -> g_size g <> 0.
Proof.
  intros g H Hm Eh E. destruct (H Hm) as (_ & _ & _ & _ & _ & E6 & _).
  destruct (E6 E) as [_ EL]. rewrite Eh in EL. unfold GZIP, LOOK in EL. lia.
Qed.

(** avail_in of a read handle with input pending: within [in]. *)
Lemma pfd_ain_rng : forall g : G, gz_ok g -> er_rd g -> g_mode g = GZ_READ -> s_ain (g_strm g) <> 0 ->
  0 < s_ain (g_strm g) < 2 ^ 31.
Proof.
  intros g Hok H Hm N. destruct (H Hm) as (_ & _ & _ & _ & _ & _ & E7 & _).
  destruct (E7 N) as (off & _ & Ho0 & Ho1). unfold gz_ok in Hok. hsplit. lia.
Qed.

(** What a read handle owns besides its stream's blocks. *)
Definition oinf (g : G) : list (ptr * Z) :=
  (g_self g, GZ_STATE_SIZE) :: buf_allocs (g_in g) ++ buf_allocs (g_out g)
    ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g.

Lemma pfd_own_inf : forall (g : G) is, g_size g <> 0 -> s_z (g_strm g) = ZInf is ->
  own (Some g) = oinf g ++ iblocks is.
Proof.
  intros g is Hs Ez. cbn [owned]. unfold gz_allocs, gz_owned, z_allocs, oinf, msg_allocs.
  rewrite (proj2 (Z.eqb_neq _ 0) Hs), Ez. cbn [app]. f_equal. rewrite <- !app_assoc. cbn [app]. reflexivity.
Qed.

(** What inflate must leave alone of a read handle: the head, [in], [out] before and after the window, the path, the
    message. *)
Definition ikeep (g : G) (inp outp : Z) : list (Z * Z) :=
  [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM); (inp, inp + zlen (b_data (g_in g)));
   (outp, outp + s_nout (g_strm g));
   (outp + s_nout (g_strm g) + s_aout (g_strm g), outp + zlen (b_data (g_out g)));
   (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))] ++ fp_of addr (msg_allocs g).

(** The separation inflate's spec asks of gz_decomp's call: the input and the window apart, the window and the input
    owned, the kept part apart from what inflate writes, the stream owned, the window apart from the stream. *)
Lemma pfd_infl_sep : forall (g : G) is pi po off (sp' : word),
  g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZInf is ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  0 <= off -> off + s_ain (g_strm g) <= zlen (b_data (g_in g)) -> 0 <= s_nout (g_strm g) -> 0 <= s_aout (g_strm g) ->
  s_nout (g_strm g) + s_aout (g_strm g) <= zlen (b_data (g_out g)) ->
  (addr pi + off + s_ain (g_strm g) <= addr po + s_nout (g_strm g)
   \/ addr po + s_nout (g_strm g) + s_aout (g_strm g) <= addr pi + off)
  /\ owned_in addr (oinf g ++ iblocks is)
       [(addr po + s_nout (g_strm g), addr po + s_nout (g_strm g) + s_aout (g_strm g))]
  /\ disj_all ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB)
               :: (addr po + s_nout (g_strm g), addr po + s_nout (g_strm g) + s_aout (g_strm g))
               :: istate_fp addr iblocks (addr (g_self g) + GZ_OFF_STRM) is) (ikeep g (addr pi) (addr po))
  /\ owned_in addr (oinf g ++ iblocks is)
       ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE) :: fp_of addr (iblocks is))
  /\ disjoint_from ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
                    :: fp_of addr (iblocks is)) (addr po + s_nout (g_strm g)) (s_aout (g_strm g))
  /\ owned_in addr (oinf g ++ iblocks is) [(addr pi + off, addr pi + off + s_ain (g_strm g))]
  /\ kx_off addr (oinf g ++ iblocks is) sp' (ikeep g (addr pi) (addr po)).
Proof.
  intros g is pi po off sp' Hs Hpi Hpo Ez Hdisj Ho0 Ho1 Hn0 Ha0 Hna.
  assert (Efo : fp_of addr (oinf g ++ iblocks is) = gz_fp addr dblocks iblocks g)
    by (rewrite <- (pfd_own_inf g is Hs Ez); reflexivity).
  pose proof (gz_fp_rd addr dblocks iblocks g pi po Hs Hpi Hpo) as Efp.
  unfold z_allocs in Efp. rewrite Ez in Efp. cbn [app] in Efp.
  rewrite Efp in Hdisj.
  unfold owned_in, kx_off, disj_all, ikeep, istate_fp. rewrite Efo, Efp.
  unfold msg_allocs in *. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE in *.
  pose proof (Nat2Z.is_nonneg (length (b_data (g_in g)))) as Hil.
  pose proof (Nat2Z.is_nonneg (length (b_data (g_out g)))) as Hol.
  pose proof (Nat2Z.is_nonneg (length (snd (g_path g)))) as Hpl.
  unfold zlen in *.
  destruct (g_msg g) as [[q cs]|]; unfold fp_of in *; cbn [map app fst snd ivs_disjoint] in *;
    repeat match goal with
           | H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H
           | H : _ /\ _ |- _ => destruct H
           end; cbn [fst snd] in *;
    (split; [lia|]);
    (split; [apply Forall_cons; [| apply Forall_nil]; do 2 eexists; split; [right; right; left; reflexivity| cbn [fst snd]; lia]|]);
    (split; [repeat (apply Forall_cons; [cbn [fst snd disjoint_from]; repeat split; try lia;
                                         apply GzComp.disjoint_from_forall;
                                         match goal with H : Forall _ (map _ (iblocks is)) |- _ =>
                                           eapply Forall_impl; [| exact H]; intros [x y] Hxy; cbn [fst snd] in *; lia
                                         end|]); apply Forall_nil|]);
    (split; [apply Forall_cons; [do 2 eexists; split; [left; reflexivity| cbn [fst snd]; lia]|];
             apply Forall_forall; intros iv Hiv; exists (fst iv), (snd iv); split; [repeat right; destruct iv; exact Hiv| lia]|]);
    (split; [cbn [disjoint_from]; split; [lia|];
             apply GzComp.disjoint_from_forall;
             match goal with H : Forall _ (map _ (iblocks is)) |- _ =>
               eapply Forall_impl; [| exact H]; intros [x y] Hxy; cbn [fst snd] in *; lia
             end|]);
    (split; [apply Forall_cons; [| apply Forall_nil]; do 2 eexists; split; [right; left; reflexivity| cbn [fst snd]; lia]|]);
    repeat (apply Forall_cons; [left; unfold owned_in, fp_of; rewrite Efo, Efp; apply Forall_cons; [| apply Forall_nil];
                                first [ do 2 eexists; split; [left; reflexivity| cbn [fst snd]; lia]
                                      | do 2 eexists; split; [right; left; reflexivity| cbn [fst snd]; lia]
                                      | do 2 eexists; split; [right; right; left; reflexivity| cbn [fst snd]; lia]
                                      | do 2 eexists; split; [right; right; right; left; reflexivity| cbn [fst snd]; lia]
                                      | do 2 eexists; split; [right; right; right; right; left; reflexivity
                                                             | cbn [fst snd]; lia] ]|]);
    apply Forall_nil.
Qed.

(** The input apart from the stream and the stream's blocks (the inflate N forms' G2, pc-inflate 19:12Z item 2):
    next_in lies in [in], gz's own allocation. *)
Lemma pfd_in_sep : forall (g : G) is pi po off,
  g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZInf is ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  0 <= off -> off + s_ain (g_strm g) <= zlen (b_data (g_in g)) ->
  disjoint_from ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
                 :: fp_of addr (iblocks is)) (addr pi + off) (s_ain (g_strm g)).
Proof.
  intros g is pi po off Hs Hpi Hpo Ez Hdisj Ho0 Ho1.
  pose proof (gz_fp_rd addr dblocks iblocks g pi po Hs Hpi Hpo) as Efp.
  unfold z_allocs in Efp. rewrite Ez in Efp. cbn [app] in Efp.
  rewrite Efp in Hdisj.
  unfold msg_allocs in *. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE in *.
  pose proof (Nat2Z.is_nonneg (length (b_data (g_in g)))) as Hil.
  pose proof (Nat2Z.is_nonneg (length (b_data (g_out g)))) as Hol.
  pose proof (Nat2Z.is_nonneg (length (snd (g_path g)))) as Hpl.
  unfold zlen in *.
  destruct (g_msg g) as [[q cs]|]; unfold fp_of in *; cbn [map app fst snd ivs_disjoint] in *;
    repeat match goal with
           | H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H
           | H : _ /\ _ |- _ => destruct H
           end; cbn [fst snd] in *;
    (cbn [disjoint_from]; split; [lia|]);
    (apply GzComp.disjoint_from_forall;
     match goal with H : Forall _ (map _ (iblocks is)) |- _ =>
       eapply Forall_impl; [| exact H]; intros [x y] Hxy; cbn [fst snd] in *; lia
     end).
Qed.

Lemma pfd_allocs_infl : forall (g : G) is is' used outb nb, s_z (g_strm g) = ZInf is -> iblocks is' = iblocks is ++ nb ->
  zlen (lput (b_data (g_out g)) (s_nout (g_strm g)) outb) = zlen (b_data (g_out g)) ->
  gz_allocs dblocks iblocks (out_put outb (in_advance used (set_z (ZInf is') g))) = gz_allocs dblocks iblocks g ++ nb.
Proof.
  intros g is is' used outb nb Ez Eb El. unfold gz_allocs, gz_owned, buf_allocs, z_allocs.
  cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_self g_size g_in g_out
       g_path g_msg g_strm b_ptr b_data s_z s_nout].
  rewrite Ez, Eb, El. cbn [app]. f_equal. rewrite <- app_assoc. cbn [app]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma pfd_ok_infl : forall (g : G) is' used outb, gz_ok g -> 0 <= used <= s_ain (g_strm g) ->
  zlen outb <= s_aout (g_strm g) -> 0 <= s_nout (g_strm g) -> s_nout (g_strm g) + s_aout (g_strm g) <= zlen (b_data (g_out g)) ->
  s_nout (g_strm g) + s_aout (g_strm g) <= 2 * g_size g ->
  gz_ok (out_put outb (in_advance used (set_z (ZInf is') g))).
Proof.
  intros g is' used outb Hok Hu Hob Hn0 Hna Hn2.
  assert (Hlen : zlen (lput (b_data (g_out g)) (s_nout (g_strm g)) outb) = zlen (b_data (g_out g)))
    by (apply GzComp.lput_len; lia).
  pose proof (Nat2Z.is_nonneg (length outb)) as Hob0.
  (* [14] by conjunct, not by position: the fields inflate's round moves are avail_in, next_out, avail_out, [out] *)
  unfold gz_ok in Hok |- *. hsplit.
  gsplit; try assumption;
    cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_x g_mode g_size g_out
         g_strm s_ain s_nout s_aout b_data];
    first [ (unfold zlen in *; lia)
          | (intros N; match goal with K : g_mode g <> GZ_READ -> _ |- _ => specialize (K N) end; unfold zlen in *;
             lia)
          | (intros L; rewrite Hlen; match goal with K : out_live g -> _ |- _ => exact (K L) end) ].
Qed.

Lemma pfd_er_infl : forall (g : G) is' used outb off, er_rd g -> g_mode g = GZ_READ -> s_ain (g_strm g) <> 0 ->
  s_src (g_strm g) = SrcIn off -> 0 <= used <= s_ain (g_strm g) -> Forall (fun c => 0 <= c < 256) outb ->
  er_rd (out_put outb (in_advance used (set_z (ZInf is') g))).
Proof.
  intros g is' used outb off H Hm Hain Esrc Hu Hob _.
  destruct (H Hm) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18
                      & E19 & E20).
  assert (Hsz : g_size g <> 0) by (intros E; destruct (E6 E) as [EA _]; contradiction).
  destruct (E7 Hain) as (off' & Esrc' & Ho0 & Ho1). rewrite Esrc in Esrc'. injection Esrc' as <-.
  assert (Hebuf : g_err g <> Z_BUF_ERROR) by (intros E; destruct (E18 E) as (_ & E' & _); contradiction).
  cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_x g_mode g_fd g_path
       g_size g_want g_in g_out g_direct g_how g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err
       g_msg g_strm s_ain s_nout s_aout s_src s_z b_data].
  rewrite Esrc.
  (* [14] er_rd's junk and again conjuncts pass through *)
  refine (conj E1 (conj E2 (conj _ (conj E4 (conj E5 (conj _ (conj _ (conj E8 (conj E9 (conj E10 (conj E11
         (conj E12 (conj _ (conj _ (conj E15 (conj _ (conj E17 (conj _ (conj E19 E20))))))))))))))))))).
  - intros Eh. split; [exact (proj1 (E3 Eh))| exists is'; reflexivity].
  - intros E. contradiction.
  - intros _. exists (off + used). split; [reflexivity| lia].
  - intros E. contradiction.
  - intros _. exists is'. reflexivity.
  - apply pag_Forall_lput; [exact E16| exact Hob].
  - intros E. contradiction.
Qed.

(** After inflate: next_in / avail_in moved by [used], [outb] at next_out, the stream's state [is'] with its blocks
    grown by [nb]; everything else as [ikeep] kept it. *)
Lemma pfd_rel_infl : forall m m' (g : G) is is' used outb nb pi po off nxt inp outp start skip ni no how eof past rst ao
                            pad0 pad1 p1' p2',
  let A := addr (g_self g) in
  g_mode g = GZ_READ -> g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po ->
  s_z (g_strm g) = ZInf is -> s_ain (g_strm g) <> 0 -> s_src (g_strm g) = SrcIn off ->
  rw_cells usegs m A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  keeps usegs (ikeep g inp outp) m m' ->
  0 <= s_nout (g_strm g) -> 0 <= s_aout (g_strm g) -> s_nout (g_strm g) + s_aout (g_strm g) <= zlen (b_data (g_out g)) ->
  0 <= used <= s_ain (g_strm g) -> zlen outb <= s_aout (g_strm g) ->
  iblocks is' = iblocks is ++ nb -> ivs_disjoint (fp_of addr nb) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr nb) ->
  Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) (gz_fp addr dblocks iblocks g))
         (fp_of addr nb) ->
  rw_cells usegs m' (A + GZ_OFF_STRM)
    (zs_head (ni + used) (s_ain (g_strm g) - used) (i_tin is') (outp + s_nout (g_strm g) + zlen outb)
             (s_aout (g_strm g) - zlen outb) (i_tout is') p1' p2') ->
  zri m' (A + GZ_OFF_STRM) is' ->
  u8arr usegs m' (outp + s_nout (g_strm g))
    (gz_bytes (lput (lsub (b_data (g_out g)) (s_nout (g_strm g)) (s_aout (g_strm g))) 0 outb)) ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' A
    (out_put outb (in_advance used (set_z (ZInf is') g))).
Proof.
  intros m m' g is is' used outb nb pi po off nxt inp outp start skip ni no how eof past rst ao pad0 pad1 p1' p2' A
         Hm Hsz Hpi Hpo Ez Hain Hsrc Hhead Hf Hmem Hdisj Hrng Hk Hn0 Ha0 Hnw Hused Hob Eb Dnb Rnb Xnb Hzs Hzr Hwin.
  pose proof Hf as (Hfi & Hfo & Hfx & Hfr & Hfrst & Hfsk & Hfni & Hfcl).
  destruct (Hfi Hsz) as (pi' & Epi & Einp). rewrite Hpi in Epi. injection Epi as <-.
  assert (Hol : out_live g) by (split; [exact Hsz| left; exact Hm]).
  destruct (Hfo Hol) as (po' & Epo & Eoutp). rewrite Hpo in Epo. injection Epo as <-.
  assert (Hlen : zlen (lput (b_data (g_out g)) (s_nout (g_strm g)) outb) = zlen (b_data (g_out g)))
    by (apply GzComp.lput_len; lia).
  pose proof (pfd_allocs_infl g is is' used outb nb Ez Eb Hlen) as Ealloc.
  assert (Efp : gz_fp addr dblocks iblocks (out_put outb (in_advance used (set_z (ZInf is') g)))
                = gz_fp addr dblocks iblocks g ++ fp_of addr nb)
    by (unfold gz_fp; rewrite Ealloc; unfold fp_of; apply map_app).
  exists nxt, inp, outp, start, skip, (ni + used), (outp + s_nout (g_strm g) + zlen outb), (i_tin is'), (i_tout is'),
         how, eof, past, rst, (s_aout (g_strm g) - zlen outb), pad0, pad1, p1', p2'.
  split.
  { apply (GzCall.rw_cells_agree usegs m m' _ _ Hhead). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
    unfold head_cells. rewrite gz_head_size. unfold GZ_OFF_STRM. lia. }
  split; [exact Hzs|].
  split.
  { split; [exact Hfi|]. split; [exact Hfo|]. split; [exact Hfx|]. split; [exact Hfr|]. split; [exact Hfrst|].
    split; [exact Hfsk|].
    split.
    - cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_ain s_src].
      intros Ha. specialize (Hfni Hain). revert Hfni.
      destruct (s_src (g_strm g)) as [off'|bs off']; cbv iota; [intros Hni; lia| intros _; exact I].
    - (* [14] the compressing-write and write-mode conjuncts are vacuous on a read handle *)
      split; [intros (_ & Hw & _)| intros Hw]; exfalso; change (g_mode g = GZ_WRITE) in Hw; rewrite Hm in Hw;
        unfold GZ_READ, GZ_WRITE in Hw; lia. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    split.
    { intros _. apply (GzCall.u8arr_agree usegs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv; [exact Hk| right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros _. cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_out b_data
                     g_strm s_nout].
      pose proof (Hou Hol) as Ho.
      rewrite (pfd_split3 (b_data (g_out g)) (s_nout (g_strm g)) (s_aout (g_strm g))) in Ho by lia.
      apply pfd_u8arr_split3 in Ho. destruct Ho as (U1 & _ & U3).
      rewrite (pfd_lput_win (b_data (g_out g)) outb (s_nout (g_strm g)) (s_aout (g_strm g))) by lia.
      assert (Lf : zlen (firstn (Z.to_nat (s_nout (g_strm g))) (b_data (g_out g))) = s_nout (g_strm g))
        by (unfold zlen in *; rewrite length_firstn; lia).
      assert (Ll : zlen (lsub (b_data (g_out g)) (s_nout (g_strm g)) (s_aout (g_strm g))) = s_aout (g_strm g))
        by (unfold zlen, lsub in *; rewrite length_firstn, length_skipn; lia).
      assert (Lw : zlen (lput (lsub (b_data (g_out g)) (s_nout (g_strm g)) (s_aout (g_strm g))) 0 outb)
                   = s_aout (g_strm g)) by (rewrite GzComp.lput_len; lia).
      rewrite Lf, Ll in U3. apply pfd_u8arr_split3. rewrite Lf, Lw.
      split; [|split; [exact Hwin|]].
      - apply (GzCall.u8arr_agree usegs m m' _ _ U1).
        eapply keeps_agree_iv; [exact Hk| right; right; left; reflexivity| lia|].
        unfold gz_bytes. rewrite length_map. unfold zlen in Lf. lia.
      - apply (GzCall.u8arr_agree usegs m m' _ _ U3).
        eapply keeps_agree_iv; [exact Hk| right; right; right; left; reflexivity| lia|].
        unfold gz_bytes, zlen. rewrite length_map, length_skipn. unfold zlen in Hnw. lia. }
    split.
    { cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_ain s_src
           g_in b_data].
      intros Ha. specialize (Huser Hain). revert Huser.
      destruct (s_src (g_strm g)) as [off'|bs off'] eqn:Esrc; cbv iota.
      - intros [Ho Hob']. split; lia.
      - exfalso. congruence. }
    split.
    { apply (GzCall.u8arr_agree usegs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact Hk| right; right; right; right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. change (g_msg g = Some (p, bs)) in Em. apply (GzCall.u8arr_agree usegs m m' _ _ (Hmsg p bs Em)).
    eapply keeps_agree_iv;
      [exact Hk| unfold ikeep, msg_allocs; rewrite Em; right; right; right; right; right; left; reflexivity
      | cbn [fst snd]; lia|].
    cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
  split.
  { unfold gz_zstate. cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_z].
    split; [exact Hzr| split; reflexivity]. }
  rewrite Efp. split.
  - apply GzComp.ivs_disjoint_app. split; [exact Hdisj|]. split; [exact Dnb|].
    apply Forall_forall. intros a Ha. apply Forall_forall. intros b Hb.
    rewrite Forall_forall in Xnb. specialize (Xnb b Hb). rewrite Forall_forall in Xnb. specialize (Xnb a Ha). lia.
  - apply Forall_app. split; assumption.
Qed.

(* ------------------------------------------------------------------------- *)
(* [14] The handle after the machine's stores in the head                    *)
(* ------------------------------------------------------------------------- *)

(** The relation for [gdT] after stores inside the head and the z_stream's public part: the head as [RLook.glk_hd]
    with the new x.have / x.next / junk / how, next_out / avail_out as the cells hold them, everything else kept
    ([PFetchGR.pfr_rel]).  [Ag] is the state block's address. *)
Lemma pfd_gzh_T : forall (g : G) hw jk xn hv (s : St) (m m' : mem) Ag nxt inp outp start skip ni no ti to past rst ao
                         pad0 pad1 p1 p2 nxt' no' ao',
  Ag = addr (g_self g) -> 0 < Ag -> Ag + GZ_STATE_SIZE < 2 ^ 63 ->
  gz_fields addr g inp outp nxt start skip ni no (g_how g) (g_eof g) past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (Ag + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  g_mode g = GZ_READ -> g_size g <> 0 -> er_rd g -> (16 <= length pad0)%nat ->
  munch [(Ag, Ag + GZ_OFF_STRM + ZSTREAM_PUB)] m m' -> wmono usegs m m' ->
  rw_cells usegs m' Ag
    (glk_hd hv nxt' (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp
            (g_direct g) jk hw (g_again g) start (g_eof g) past (g_level g) (g_strategy g) rst skip (g_err g)
            (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
  rw_cells usegs m' (Ag + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no' ao' to p1 p2) ->
  (hv <> 0 -> nxt' = outp + xn) ->
  gz_ok (gdT hw jk xn hv g) ->
  gzh s m' Ag (Some (gdT hw jk xn hv g)).
Proof.
  intros g hw jk xn hv s m m' Ag nxt inp outp start skip ni no ti to past rst ao pad0 pad1 p1 p2 nxt' no' ao'
         EA HA0 HA63 Hfields Hmem Hz Hdisj Hrng Hm Hsz Her L16 MU WM GH' ZP' Hnx Hok'.
  subst Ag.
  destruct (Her Hm) as (_ & _ & _ & _ & _ & _ & E7 & _).
  assert (Hsrc : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off).
  { intros N. destruct (E7 N) as (off & E & _). exists off. exact E. }
  pose proof Hfields as (_ & Hfo & _).
  destruct (Hfo (conj Hsz (or_introl Hm))) as (po & Epo & Eoutp).
  assert (MUh : munch (hz_iv addr g) m m') by exact MU.
  assert (KP : keeps usegs (kr_of addr dblocks iblocks g) m m').
  { eapply munch_keeps; [exact MU| exact WM|].
    intros x Hx. destruct (not_outside_in _ _ Hx) as (a & b & Hab & Hx').
    cbn [outside]. split; [|exact I].
    destruct Hab as [E|Hab].
    - injection E as <- <-. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE in *. lia.
    - pose proof (kr_of_owned addr dblocks iblocks g (a, b) Hsz Hab) as Ho.
      pose proof (owned_sep_hz addr dblocks iblocks g _ Hdisj Ho) as Hs. unfold hz_iv in Hs.
      cbn [disjoint_from fst snd] in Hs. unfold GZ_OFF_STRM, ZSTREAM_PUB in *. lia. }
  split.
  - split; [reflexivity|].
    eapply pfr_rel with (g := g) (m := m) (nxt := nxt') (how := hw) (eof := g_eof g) (no := no') (ao := ao')
                        (pad0 := pad0) (pad1 := pad1);
      [exact zrd_keeps| exact zri_keeps| exact Hfields| exact Hmem| exact Hz| exact Hdisj| exact Hrng| exact Hsrc
      | exact KP| idtac| idtac| exact ZP'| idtac| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
      | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity].
    + intros Hol. pose proof Hmem as (_ & Hou & _). rewrite Eoutp in Hou |- *.
      eapply u8arr_owned_hz;
        [exact Hdisj| apply (in_fp addr _ (po, zlen (b_data (g_out g)))); apply in_owned_out; [exact Hsz| exact Epo]
        | unfold zlen; reflexivity| exact MUh| exact WM| exact (Hou (conj Hsz (or_introl Hm)))].
    + unfold head_cells.
      exact (glk_hd_to (gdT hw jk xn hv g) m' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (g_seek g) _ _ pad0 pad1 Hm L16 GH').
    + exact (pfd_fields_rd g (gdT hw jk xn hv g) inp outp nxt start skip ni no (g_how g) (g_eof g) past rst ao nxt' no'
               ao' Hfields Hm Hm eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (fun N => conj N eq_refl)
               (fun _ Hh => Hnx Hh)).
  - intros g1 E. injection E as <-. split; [exact Hok'| split; assumption].
Qed.

(** Two handles with the same [out], next_out and avail_out: all that a destination's facts may depend on. *)
Definition dst_same (g g' : G) : Prop :=
  g_out g' = g_out g /\ s_nout (g_strm g') = s_nout (g_strm g) /\ s_aout (g_strm g') = s_aout (g_strm g).

(** strm->msg after inflate ([GzReadCallsG.inflate_specN]'s last conjunct, the cell at [Am]): NULL, or a literal. *)
Definition gd_mfact (Am : Z) (zmsg : option (list Z)) (m : mem) : Prop :=
  match zmsg with
  | None => rw_cells usegs m Am [C8 (wz 0)]
  | Some bs => exists P, rw_cells usegs m Am [C8 (wz P)] /\ cstr usegs m P bs
                 /\ ro_bytes usegs P (gz_bytes (bs ++ [0])) /\ zlen bs <= 46
                 /\ exists sl, ro_bytes usegs (P + zlen bs + 1) sl
                               /\ (- (P + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                               /\ P + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64
  end.

(** It survives stores in the head (the junk store). *)
Lemma gd_mfact_own : forall A0 zmsg (m m' : mem),
  gd_mfact (A0 + GZ_OFF_STRM + ZSTREAM_PUB) zmsg m -> munch [(A0, A0 + GZ_OFF_STRM)] m m' -> mem_inv usegs m' ->
  gd_mfact (A0 + GZ_OFF_STRM + ZSTREAM_PUB) zmsg m'.
Proof.
  intros A0 zmsg m m' H MU MI'.
  assert (C : forall v, rw_cells usegs m (A0 + GZ_OFF_STRM + ZSTREAM_PUB) [C8 v] ->
                        rw_cells usegs m' (A0 + GZ_OFF_STRM + ZSTREAM_PUB) [C8 v]).
  { intros v Hc. apply (pa_rw_cells_eq usegs m m' _ _ Hc). intros x Hx. apply MU. cbn [outside].
    cbn [cells_size csize Nat.add] in Hx. unfold GZ_OFF_STRM, ZSTREAM_PUB in *. split; [lia| exact I]. }
  destruct zmsg as [bs|]; cbn [gd_mfact] in H |- *; [| exact (C _ H)].
  destruct H as (P & Hc & Hs & Hro & Hl & Hsl). exists P. split; [exact (C _ Hc)|].
  split; [| split; [exact Hro| split; [exact Hl| exact Hsl]]].
  destruct Hs as [Hb Hch]. split; [| exact Hch].
  pose proof (bytes_at_bound _ _ _ _ Hb) as Hbd.
  apply ro_bytes_at; first [exact MI' | exact Hro | exact (proj1 Hbd) | exact (proj2 Hbd) | lia].
Qed.

(* ------------------------------------------------------------------------- *)
(* [14] The statement, at the walk's context                                 *)
(* ------------------------------------------------------------------------- *)

(** [gz_decomp_spec14] / [gz_decomp_half14] / [gz_decomp_stmt14] on the plain image with the class's pieces. *)
Definition decomp_spec14 (g : G) (file Bo : Z) (user : bool) : Prop :=
  gz_decomp_spec14 usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_file g file Bo user.

(** One destination's half, and the whole. *)
Definition decomp_body14 (user : bool) : Prop :=
  gz_decomp_half14 usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_file user.

Definition gz_decomp_stmtG14 : Prop :=
  gz_decomp_stmt14 usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_file.

Lemma decomp_body14_stmt : decomp_body14 true -> decomp_body14 false -> gz_decomp_stmtG14.
Proof. exact (gz_decomp_stmt14_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). Qed.

(* ------------------------------------------------------------------------- *)
(* [14] The run core, parametric in the destination                          *)
(* ------------------------------------------------------------------------- *)

Section Run.
Variable user : bool.
Variables (g0 : G) (c : Cl) (s0 : St) (m0 : mem) (sp tp gp ra : word) (lo : Z).
Variables (s0r s1r s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 : word).
Hypothesis Henv0 : env c s0 m0 (own (Some g0)) sp tp lo.
Hypothesis Hlo : lo <= bv_unsigned sp - stack_of FGz_decomp.
Hypothesis Hsp16 : bv_unsigned sp mod 16 = 0.
Hypothesis Hhad0 : 0 < s_aout (g_strm g0) < 2 ^ 31.

Local Notation usp := (bv_unsigned sp).
Local Notation A := (addr (g_self g0)).
Local Notation had := (s_aout (g_strm g0)).
(** The register file in the loop (RDecomp14's): s0 = state, [s1v] the last result, s2 = &strm, s3 = had, s4 .. s9
    the codes. *)
Local Notation DR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 :=
  (mkR ra' (wz (usp + -96)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 (wz (A + 136)) (wz had) (wz (-1))
       (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2) s10 s11 t3 t4 t5 t6).
Local Notation pfrm j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra :=
  [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Local Notation R := (G * list Z * Z)%type.

(** The destination: the frame's footprint, the next_out word, its facts, gz_decomp's post. *)
Variable Xf : list (Z * Z).
Variable NO : G -> list Z -> Z.
Variable D : G -> list Z -> mem -> Prop.
Variable Qd : R -> St -> machine_state -> Prop.

(** gz_decomp with its frame pushed and the handle [g] at [A]. *)
Definition finv (g : G) (s : St) (m : mem) : Prop :=
  env c s m (own (Some g)) (wz (usp + -96)) tp lo /\ frame c s0 s m0 m sp Xf
  /\ (exists j, rw_cells usegs m (usp + -96) (pfrm j s9r s8r s7r s6r s5r s4r s3r s2r s1r s0r ra))
  /\ stk usegs m lo (usp + -96)
  /\ gzh s m A (Some g) /\ g_mode g = GZ_READ /\ gz_erG (Some g) /\ rd_okG rd_file (Some g) s
  /\ same_posG g0 g /\ mem_inv usegs m /\ g_size g <> 0.

(** ... and next_out / avail_out at their cells, the destination's facts for the bytes [acc] produced so far. *)
Definition dinv (g : G) (acc : list Z) (s : St) (m : mem) : Prop :=
  finv g s m
  /\ rw_cells usegs m (A + GZ_OFF_STRM + 24) [C8 (wz (NO g acc)); C4 (wz (s_aout (g_strm g)))]
  /\ 0 <= s_aout (g_strm g) <= had
  /\ D g acc m.

(** The loop's invariant: how at GZIP. *)
Definition tinv (g : G) (acc : list Z) (s : St) (m : mem) : Prop := dinv g acc s m /\ g_how g = GZIP.

(** The destination's laws: its word and its facts pass to a handle with the same [out] / next_out / avail_out,
    across the machine's own stores (the frame, the head and the z_stream's public part), and across a call whose
    frame writes nothing of the caller's. *)
Hypothesis NO_same : forall g g' acc, dst_same g g' -> NO g' acc = NO g acc.
Hypothesis D_own : forall g g' acc m m', D g acc m ->
  munch [(lo, usp); (A, A + GZ_OFF_STRM + ZSTREAM_PUB)] m m' -> wmono usegs m m' -> dst_same g g' -> D g' acc m'.
Hypothesis D_call : forall g g' acc s s' m m', D g acc m -> finv g s m ->
  frame c s s' m m' (wz (usp + -96)) [] -> dst_same g g' -> D g' acc m'.

Lemma pfd_env0 : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo /\ usp < 2 ^ 63 /\ A + GZ_STATE_SIZE <= lo /\ lo + 96 <= usp.
Proof.
  destruct (law_img _ _ _ _ _ _ _ Henv0) as [H1 H2]. split; [exact H1|]. split; [exact H2|].
  pose proof (law_below _ _ _ _ _ _ _ Henv0) as Hb.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hb.
  rewrite Forall_forall in Hb. split; [exact (Hb _ (in_gzfp_self addr dblocks iblocks g0))|].
  pose proof Hsd96. lia.
Qed.

(** MU: the state block is 8-aligned ([LALIGN]: owned blocks are 16-aligned). MgU.GzR.RDecompG's segments carry the
    premise [A mod 8 = 0]; [seg] below closes it with this. *)
Lemma pfd_A8 : A mod 8 = 0.
Proof.
  pose proof (LALIGN _ _ _ _ _ _ _ Henv0) as HL16. pose proof (Forall_inv HL16) as H16. cbn [fst] in H16.
  rewrite (Z.div_mod A 16) by lia. rewrite H16, Z.add_0_r.
  replace (16 * (A / 16)) with ((2 * (A / 16)) * 8) by lia. apply Z.mod_mul. lia.
Qed.

(** The callees' stack budgets below gz_decomp's frame. *)
Lemma pfd_stk : lo + 96 + stack_of FGz_avail <= usp /\ lo + 96 + inflate_stack <= usp
                /\ lo + 96 + stack_of FGz_error <= usp.
Proof. pose proof Hsa. pose proof Hsi. pose proof Hsg. lia. Qed.

Lemma pfd_spi : bv_unsigned (wz (usp + -96)) = usp + -96.
Proof. pose proof pfd_env0 as (H1 & H2 & H3 & H4). rewrite unsigned_lit; lia. Qed.

Lemma pfd_sp96_mod : bv_unsigned (wz (usp + -96)) mod 16 = 0.
Proof. rewrite pfd_spi. pose proof Hsp16. Z.div_mod_to_equations. lia. Qed.

Lemma dst_same_refl : forall g : G, dst_same g g.
Proof. intros g. split; [reflexivity| split; reflexivity]. Qed.

(** After the machine's own stores inside the head and the z_stream's public part: [finv] for the new handle. *)
Lemma finv_own : forall (g g' : G) s m m',
  finv g s m -> munch [(A, A + GZ_OFF_STRM + ZSTREAM_PUB)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  own (Some g') = own (Some g) -> gzh s m' A (Some g') -> g_mode g' = GZ_READ -> gz_erG (Some g') ->
  rd_okG rd_file (Some g') s -> same_posG g0 g' -> g_size g' <> 0 -> finv g' s m'.
Proof.
  laws. intros g g' s m m' (Henv & Hfr & [j FR] & STK & Hgz & Hm & Her & Hrok & Hpos & MI & Hsz) MU WM MI' Eown Hgz'
    Hm' Her' Hrok' Hpos' Hsz'.
  pose proof pfd_env0 as (Hlo0 & Hsp63 & HAlo & Hlo96). pose proof pfd_spi as Hspi. unfold GZ_STATE_SIZE in HAlo.
  assert (MU' : munch ((lo, bv_unsigned (wz (usp + -96))) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    split; [|exact I]. change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    destruct (pfd_rel_rd s m A g Hgz Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
      & _ & _ & _ & EA & _).
    pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g)) as Hn. rewrite <- EA in Hn.
    unfold GZ_STATE_SIZE in Hn. unfold GZ_OFF_STRM, ZSTREAM_PUB. lia. }
  destruct (Lown c s m m' _ _ tp lo Henv MU' WM MI') as [Henv' Hfr'].
  split; [rewrite Eown; exact Henv'|].
  split; [eapply Ltrans; [exact Hfr| eapply Lmono; [exact Hfr'| rewrite Hspi; lia| intros x _; exact I]]|].
  split; [exists j; apply (pa_rw_cells_eq usegs m m' _ _ FR); intros x Hx; apply MU; cbn [outside];
          cbn [cells_size csize Nat.add] in Hx; unfold GZ_OFF_STRM, ZSTREAM_PUB; split; [lia| exact I]|].
  split; [eapply stk_transport_disjoint; [exact STK| exact MU| exact WM|]; cbn; unfold GZ_OFF_STRM, ZSTREAM_PUB;
          split; [lia| exact I]|].
  split; [exact Hgz'|]. split; [exact Hm'|]. split; [exact Her'|]. split; [exact Hrok'|].
  split; [exact Hpos'|]. split; [exact MI'| exact Hsz'].
Qed.

(** The junk store after inflate returned [rc] (0x1efac - 0x1efbc): the loop invariant for [gd_g4]. *)
Lemma pfd_junk : forall (g : G) acc rc s m (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  tinv g acc s m -> - 2 ^ 31 <= rc < 2 ^ 31 ->
  evt usegs (fun ms' => exists m',
               ms' = MS (DR (wz PC_GDC_INFL_RET) t0 t1 t2 (wz rc) (wz (s_aout (g_strm (gd_g4 had g)))) a2 a3 a4 a5 a6 a7
                            (wz rc) t3 t4 t5 t6) F (wz PC_GDC_CLASS) fc None m' (seg_rom usegs)
               /\ tinv (gd_g4 had g) acc s m' /\ munch [(A, A + GZ_OFF_STRM)] m m' /\ mem_inv usegs m')
    (MS (DR (wz PC_GDC_INFL_RET) t0 t1 t2 (wz rc) a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6) F (wz PC_GDC_INFL_RET) fc None m
        (seg_rom usegs)).
Proof.
  intros g acc rc s m t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 F fc ((INV & DO & Hao & HD) & Ehow) Hrc.
  pose proof INV as (Henv & Hfr & FRj & STK & Hgz & Hm & Her & Hrok & Hpos & MI & Hsz).
  pose proof pfd_env0 as (Hlo0 & Hsp63 & HAlo & Hlo96). pose proof Hhad0 as Hhad.
  destruct (pfd_rel_rd s m A g Hgz Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & past & rst & ao & pad0 &
    pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & EA & Hgok & HA0 & HA63).
  pose proof (Her g eq_refl) as Her0.
  pose proof (pfd_zs_fix _ _ _ _ _ _ _ _ _ _ _ _ Hzs DO) as ZP.
  pose proof (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GH.
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  eapply evt_mono.
  { eapply gdc_infl_ret with (A := A) (had := had) (rc := rc) (ao := s_aout (g_strm g));
      first [exact GH | exact ZP | exact MI | lia]. }
  intros ms' (m' & -> & GH' & ZP' & MU & WM & MI').
  rewrite gd_g4_T.
  exists m'. split; [reflexivity|]. split; [| split; [exact MU| exact MI']].
  set (jk := if s_aout (g_strm g) <? had then 0 else g_junk g) in *.
  assert (MU2 : munch [(A, A + GZ_OFF_STRM + ZSTREAM_PUB)] m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    unfold GZ_OFF_STRM, ZSTREAM_PUB in *. split; [lia| exact I]. }
  assert (Hok' : gz_ok (gdT (g_how g) jk (x_next (g_x g)) (x_have (g_x g)) g)).
  { pose proof Hgok as K. unfold gz_ok in K. hsp K. apply pfd_ok_T; [exact Hgok| assumption| split; assumption
                                                                      | split; assumption]. }
  assert (Hgz' : gzh s m' A (Some (gdT (g_how g) jk (x_next (g_x g)) (x_have (g_x g)) g))).
  { eapply (pfd_gzh_T g (g_how g) jk (x_next (g_x g)) (x_have (g_x g)) s m m' A nxt inp outp start skip ni no ti to past
              rst ao pad0 pad1 p1 p2 nxt (NO g acc) (s_aout (g_strm g)));
      first [exact EA | exact HA0 | exact HA63 | exact Hfields | exact Hmem | exact Hz | exact Hdisj | exact Hrng
            | exact Hm | exact Hsz | exact (Her0 Hm) | exact Her0 | exact L16 | exact MU2 | exact WM | exact GH'
            | exact ZP' | exact Hok' | idtac].
    intros Hh. pose proof Hfields as (_ & _ & H3 & _).
    exact (H3 (conj Hsz (or_introl Hm)) (fun _ => Hh)). }
  assert (DSm : dst_same g (gdT (g_how g) jk (x_next (g_x g)) (x_have (g_x g)) g))
    by (split; [reflexivity| split; reflexivity]).
  split; [| exact Ehow].
  split; [| split; [| split; [exact Hao|]]].
  - apply (finv_own g _ s m m'); first [exact INV | exact MU2 | exact WM | exact MI' | reflexivity | exact Hgz'
                                       | exact Hm | exact Hsz | idtac].
    + intros g1 E. injection E as <-.
      destruct (Her0 Hm) as (_ & _ & _ & _ & _ & _ & _ & E8 & _).
      apply pfd_er_T; [exact Her0| exact Hm| left; reflexivity
                      | intros E; exfalso; rewrite Ehow in E; unfold GZIP, LOOK in E; lia
                      | unfold jk; destruct (s_aout (g_strm g) <? had); [right| left]; reflexivity| exact E8].
    + intros g1 E _. injection E as <-. exact (Hrok g eq_refl Hm).
    + exact (pfd_same_posG_trans _ _ _ Hpos ltac:(split; [reflexivity| split; [reflexivity| split; reflexivity]])).
  - rewrite (NO_same _ _ acc DSm). exact (pfd_zs_out _ _ _ _ _ _ _ _ _ _ ZP').
  - eapply (D_own g _ acc m m' HD); [| exact WM| exact DSm].
    eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (_ & Hx & _).
    unfold GZ_OFF_STRM, ZSTREAM_PUB in *. split; [lia| exact I].
Qed.

(** gz_error(state, [e], [M]) from gz_decomp, returning to the tail (s1 = [s1v] kept): the handle gz_error leaves,
    its error [e] or Z_MEM_ERROR, at the loop invariant. *)
Lemma pfd_gzerr : forall (g : G) acc e msg M s m (s1v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (K : G -> St -> machine_state -> Prop),
  tinv g acc s m ->
  (e = Z_BUF_ERROR \/ e = Z_MEM_ERROR \/ e = Z_DATA_ERROR \/ e = Z_STREAM_ERROR) ->
  (e = Z_BUF_ERROR -> g_eof g = 1 /\ s_ain (g_strm g) = 0) ->
  cstr usegs m M msg -> ro_bytes usegs M (gz_bytes (msg ++ [0])) -> zlen msg <= 46 ->
  (e <> Z_MEM_ERROR -> exists sl, ro_bytes usegs (M + zlen msg + 1) sl
                                  /\ (- (M + zlen msg + 1)) mod 8 <= Z.of_nat (length sl)
                                  /\ M + zlen msg + 1 + Z.of_nat (length sl) <= 2 ^ 64) ->
  frm0 fc ->
  (forall (g' : G) s' m' (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32),
     tinv g' acc s' m' -> frm0 fc' ->
     (exists e' h mg, g' = set_msg mg (set_err e' (set_have h g)) /\ (e' = e \/ e' = Z_MEM_ERROR)) ->
     K g' s' (MS (DR (wz PC_GDC_TAIL) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6) F' (wz PC_GDC_TAIL) fc' None m'
                  (seg_rom usegs))) ->
  implM usegs (gz_error gops g e (Some msg)) s K
    (MS (DR (wz PC_GDC_TAIL) t0 t1 t2 (wz A) (wz e) (wz M) a3 a4 a5 a6 a7 s1v t3 t4 t5 t6) F (wz GZ_ERROR_FN) fc None m
        (seg_rom usegs)).
Proof.
  laws. intros g acc e msg M s m s1v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc K
    ((INV & DO & Hao & HD) & Ehow) He Hbuf HMc HMro HMl HMs Hfc HK.
  pose proof INV as (Henv & Hfr & [j FR] & STK & Hgz & Hm & Her & Hrok & Hpos & MI & Hsz).
  pose proof pfd_env0 as (Hlo0 & Hsp63 & HAlo & Hlo96). pose proof pfd_spi as Hspi. pose proof pfd_sp96_mod as Hsp96.
  pose proof pfd_stk as (_ & _ & Hstk).
  destruct (pfd_rel_rd s m A g Hgz Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & past & rst & ao & pad0 &
    pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & EA & Hgok & HA0 & HA63).
  pose proof (Her g eq_refl) as Her0.
  destruct (Her0 Hm) as (_ & _ & _ & _ & _ & _ & E7 & _ & _ & _ & _ & _ & _ & _ & Hmok & Hout & _).
  assert (Hsrc : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off).
  { intros N. destruct (E7 N) as (off & E & _). exists off. exact E. }
  assert (Hinterr : in_int (g_err g) /\ Forall (fun c => 0 < c < 256) (snd (g_path g)) /\ zlen (snd (g_path g)) < 32).
  { pose proof Hgok as K0. unfold gz_ok in K0. hsp K0. split; [assumption| split; assumption]. }
  destruct Hinterr as (Hinterr & Hpc & Hplen).
  assert (Hine : in_int e) by (unfold in_int; destruct He as [-> | [-> | [-> | ->]]];
                               unfold Z_BUF_ERROR, Z_MEM_ERROR, Z_DATA_ERROR, Z_STREAM_ERROR; lia).
  pose proof (own_err_perm dblocks iblocks g Hsz) as HOperm.
  assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (own_err dblocks iblocks g)).
  { unfold own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (own_err_sep addr dblocks iblocks g Hsz Hdisj) as HOdisj.
  assert (Hmsgr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs Em.
    pose proof (proj1 (Forall_forall _ _) Hrng (addr p, addr p + (zlen bs + 1))
                  (in_gzfp_owned addr dblocks iblocks g _
                     (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs Em))))
      as H.
    cbn [fst snd] in H. unfold zlen in H. lia. }
  assert (Hpath : cstr usegs m (addr (fst (g_path g))) (snd (g_path g))).
  { pose proof Hmem as (_ & _ & _ & Hp & _). split; [exact (proj1 Hp)| exact Hpc]. }
  pose proof (GZERR g e (Some msg) M (own_err dblocks iblocks g) nxt inp outp start skip (g_how g) (g_eof g) past rst
                pad0 pad1 Hine Hinterr ltac:(rewrite <- EA; exact HA0) ltac:(rewrite <- EA; exact HA63) Hplen Hpin
                HOdisj Hmok Hmsgr) as GE.
  cbv zeta in GE. unfold call_contract in GE.
  change (wz GZ_ERROR_FN) with (wz (gzio_pc_u FGz_error)).
  assert (Henv' : env c s m ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ own_err dblocks iblocks g)
                    (wz (usp + -96)) tp lo).
  { eapply Lperm; [exact HOperm| exact Henv]. }
  eapply implM_mono.
  { eapply GE; [exact Henv' | | rewrite Hspi; lia | exact Hsp96 | exact Hfc].
    cbv beta. split; [|split; [|split; [|split]]].
    - rewrite <- EA. exact Hhead.
    - exact Hpath.
    - rewrite <- EA. reflexivity.
    - rewrite pa_gzw_wz. reflexivity.
    - split; [exact HMc|]. split; [exact HMro|]. split; [exact HMl|]. split; [reflexivity| exact HMs]. }
  intros g' s' ms' Hp. unfold gz_post in Hp.
  destruct Hp as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F' & fc' & m' & -> &
                  Hfc' & Henv2 & Hfr2 & Hk2 & (Her2 & Hmok2 & Hhead2 & Hmsg2)).
  rewrite ret_pc_even by (unfold PC_GDC_TAIL; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  destruct Her2 as (h & e' & mg & Eg' & He' & Hh'). subst g'.
  apply HK; [| exact Hfc' | exists e', h, mg; split; [reflexivity| exact He']].
  (* the handle gz_error left, at the loop invariant *)
  assert (KA : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE)
                  ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (own_err dblocks iblocks g)))
    by (left; rewrite EA; reflexivity).
  assert (KPe : keeps usegs (kept_erro addr dblocks iblocks g) m m').
  { eapply keeps_sub; [exact Hk2|]. apply not_outside_sub. constructor.
    + exists (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
      cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). right. apply in_fp.
      unfold own_err. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
      apply in_or_app. right. apply in_or_app. right. exact Hpn. }
  pose proof Hfields as (_ & Hfo & _). destruct (Hfo (conj Hsz (or_introl Hm))) as (po' & Epo' & Eoutp).
  assert (Hout_e : In (po', zlen (b_data (g_out g))) (own_err dblocks iblocks g)).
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
  assert (DSm : dst_same g (set_msg mg (set_err e' (set_have h g)))) by (split; [reflexivity| split; reflexivity]).
  assert (FINV' : finv (set_msg mg (set_err e' (set_have h g))) s' m').
  { split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]].
    - rewrite gerro_same in Henv2 |- *.
      eapply Lperm; [exact (gerro_perm dblocks iblocks g h e' mg _ Hsz eq_refl)| exact Henv2].
    - eapply Ltrans; [exact Hfr| eapply Lmono; [exact Hfr2| rewrite Hspi; lia| intros x _; exact I]].
    - exists j. apply (pa_rw_cells_eq usegs m m' _ _ FR). intros x Hx.
      eapply Labove; [exact Hfr2| rewrite Hspi; lia| exact I].
    - pose proof (Lstk _ _ _ _ _ _ _ Henv2) as S2. rewrite Hspi in S2. exact S2.
    - split.
      + split; [exact EA|]. rewrite EA in ZP2, Hz |- *. rewrite gerro_same in Hhead2 |- *.
        apply (gerro_rel_h usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_keeps zri_keeps m m' g h e' mg
                 (b_data (g_out g)) nxt inp outp start skip ni no ti to (g_how g) (g_eof g) past rst ao pad0 pad1 p1 p2);
          first [exact Hh' | exact Hfields | exact Hmem | exact Hz | exact Hdisj | exact Hrng | exact ZP2 | exact Hm
                 | exact Hsz | exact Hsrc | exact KPe | exact U2 | reflexivity | exact Hhead2 | idtac].
        intros p bs Em. exact (Hmsg2 p bs Em).
      + intros g1 E. injection E as <-. split; [| split; assumption].
        apply pfd_ok_err; [exact Hgok| exact Hh'|]. destruct He' as [-> | ->]; [exact Hine|].
        unfold in_int, Z_MEM_ERROR. lia.
    - exact Hm.
    - intros g1 E. injection E as <-. rewrite gerro_same.
      apply gerro_er_h; [exact Her0| exact Hm| | | exact Hh'| | exact Hout].
      + destruct He' as [-> | ->]; [| right; left; reflexivity].
        destruct He as [-> | [-> | [-> | ->]]]; [left| right; left| right; right; left| right; right; right; left];
          reflexivity.
      + intros E. destruct He' as [Ee | Ee]; [| exfalso; rewrite Ee in E; unfold Z_MEM_ERROR, Z_BUF_ERROR in E; lia].
        rewrite Ee in E. destruct (Hbuf E) as [F1 F2]. split; [exact F1| split; [exact F2| exact Ehow]].
      + rewrite <- gerro_same. exact Hmok2.
    - intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)).
    - exact (pfd_same_posG_trans _ _ _ Hpos ltac:(split; [reflexivity| split; [reflexivity| split; reflexivity]])).
    - exact MI2.
    - exact Hsz. }
  split; [| exact Ehow].
  split; [exact FINV'|]. split; [| split; [exact Hao|]].
  - rewrite (NO_same _ _ acc DSm).
    eapply pa_keeps_cells; [exact DO| exact Hk2| exact KA| unfold GZ_OFF_STRM; lia|].
    unfold GZ_OFF_STRM, GZ_STATE_SIZE. cbn [cells_size csize Nat.add]. lia.
  - exact (D_call g _ acc s s' m m' HD INV Hfr2 DSm).
Qed.

(** The head (as RDecomp14's segments take it) and the z_stream head of a handle at [dinv], with its pure facts. *)
Lemma pfd_cells : forall (g : G) acc s m, dinv g acc s m ->
  exists nxt inp outp start skip ni ti to past rst pad1 pa pd p1 p2,
    rw_cells usegs m A (glk_hd (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                          (g_size g) (g_want g) inp outp (g_direct g) (g_junk g) (g_how g) (g_again g) start (g_eof g)
                          past (g_level g) (g_strategy g) rst skip (g_err g) (msg_addr addr g) pa pd pad1)
    /\ rw_cells usegs m (A + 136) (zs_head ni (s_ain (g_strm g)) ti (NO g acc) (s_aout (g_strm g)) to p1 p2)
    /\ 0 < A /\ A + GZ_STATE_SIZE < 2 ^ 63 /\ gz_ok g /\ er_rd g /\ g_mode g = GZ_READ /\ mem_inv usegs m
    /\ g_size g <> 0.
Proof.
  intros g acc s m (INV & DO & _).
  destruct INV as (_ & _ & _ & _ & Hgz & Hm & Her & _ & _ & MI & Hsz).
  destruct (pfd_rel_rd s m A g Hgz Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & past & rst & ao & pad0 &
    pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & EA & Hgok & HA0 & HA63).
  exists nxt, inp, outp, start, skip, ni, ti, to, past, rst, pad1, (firstn 4 pad0), (firstn 4 (skipn 12 pad0)), p1, p2.
  split; [exact (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead)|].
  split; [exact (pfd_zs_fix _ _ _ _ _ _ _ _ _ _ _ _ Hzs DO)|].
  split; [exact HA0|]. split; [exact HA63|]. split; [exact Hgok|]. split; [exact (Her g eq_refl)|].
  split; [exact Hm|]. split; [exact MI| exact Hsz].
Qed.

(** Z_DATA_ERROR with junk = 1 (0x1efbc ...): trailing garbage; avail_in = 0, eof = 1, how = LOOK, s1 = 0, to the
    tail. *)
Lemma pfd_trail : forall (g : G) acc s m (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  tinv g acc s m -> g_junk g = 1 -> g_err g <> Z_BUF_ERROR ->
  evt usegs (fun ms' => exists m' b0 b1,
               ms' = MS (DR (wz PC_GDC_INFL_RET) t0 t1 t2 b0 b1 a2 a3 a4 a5 a6 a7 (wz 0) t3 t4 t5 t6) F (wz PC_GDC_TAIL)
                        fc None m' (seg_rom usegs)
               /\ dinv (set_how LOOK (set_eof 1 (set_ain 0 g))) acc s m')
    (MS (DR (wz PC_GDC_INFL_RET) t0 t1 t2 (wz (-3)) (wz (s_aout (g_strm g))) a2 a3 a4 a5 a6 a7 (wz (-3)) t3 t4 t5 t6) F
        (wz PC_GDC_CLASS) fc None m (seg_rom usegs)).
Proof.
  intros g acc s m t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc ((INV & DO & Hao & HD) & Ehow) Ej Hebuf.
  pose proof INV as (Henv & Hfr & FRj & STK & Hgz & Hm & Her & Hrok & Hpos & MI & Hsz).
  pose proof pfd_env0 as (Hlo0 & Hsp63 & HAlo & Hlo96). pose proof Hhad0 as Hhad.
  destruct (pfd_rel_rd s m A g Hgz Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & past & rst & ao & pad0 &
    pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & EA & Hgok & HA0 & HA63).
  pose proof (Her g eq_refl) as Her0.
  pose proof (pfd_zs_fix _ _ _ _ _ _ _ _ _ _ _ _ Hzs DO) as ZP.
  pose proof (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GH.
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  pose proof Hfields as (_ & _ & H3 & _).
  pose proof GH as GH1. rewrite Ej in GH1.
  eapply evt_mono.
  { first [eapply gdc_rc_trail with (A := A) (lo := lo) (had := had) | eapply gdc_rc_trail with (A := A) (had := had)];
      first [exact GH1 | exact ZP | exact MI | lia]. }
  intros ms' (m' & b0 & b1 & -> & GH' & ZP' & MU & WM & MI').
  exists m', b0, b1. split; [reflexivity|].
  assert (GH2 : rw_cells usegs m' A
                  (glk_hd (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g)
                          (g_want g) inp outp (g_direct g) (g_junk g) LOOK (g_again g) start 1 past (g_level g)
                          (g_strategy g) rst skip (g_err g) (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0))
                          pad1)).
  { rewrite Ej. exact GH'. }
  assert (Hrel : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g))
                   (set_how LOOK (set_eof 1 (set_ain 0 g)))).
  { rewrite EA in GH2, ZP', Hz, MU.
    refine (gz_rel_hz usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
              m m' g (set_how LOOK (set_eof 1 (set_ain 0 g))) nxt inp outp start skip ni ni (NO g acc) ti to LOOK 1 past
              rst (s_aout (g_strm g)) pad0 pad1 p1 p2 nxt start skip no (g_how g) (g_eof g) past rst ao
              Hfields Hmem Hz Hdisj Hrng _ WM _ _ _
              eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    - exact MU.
    - exact (glk_hd_to (set_how LOOK (set_eof 1 (set_ain 0 g))) m' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (g_seek g) _ _
               pad0 pad1 Hm L16 GH2).
    - exact ZP'.
    - exact (pfd_fields_rd g (set_how LOOK (set_eof 1 (set_ain 0 g))) inp outp nxt start skip ni no (g_how g) (g_eof g)
               past rst ao nxt (NO g acc) (s_aout (g_strm g)) Hfields Hm Hm eq_refl eq_refl eq_refl eq_refl eq_refl
               eq_refl (fun N => False_ind _ (N eq_refl))
               (fun _ Hh => H3 (conj Hsz (or_introl Hm)) (fun _ => Hh))). }
  assert (Hgz' : gzh s m' A (Some (set_how LOOK (set_eof 1 (set_ain 0 g))))).
  { split; [split; [exact EA| rewrite EA; exact Hrel]|]. intros g1 E. injection E as <-.
    split; [exact (pfd_ok_trail g Hgok)| split; assumption]. }
  assert (DSm : dst_same g (set_how LOOK (set_eof 1 (set_ain 0 g)))) by (split; [reflexivity| split; reflexivity]).
  split; [| split; [| split; [exact Hao|]]].
  - apply (finv_own g _ s m m'); first [exact INV | exact MU | exact WM | exact MI' | reflexivity | exact Hgz'
                                       | exact Hm | exact Hsz | idtac].
    + intros g1 E. injection E as <-. exact (pfd_er_trail g Her0 Hm Hebuf).
    + intros g1 E _. injection E as <-. exact (Hrok g eq_refl Hm).
    + exact (pfd_same_posG_trans _ _ _ Hpos ltac:(split; [reflexivity| split; [reflexivity| split; reflexivity]])).
  - rewrite (NO_same _ _ acc DSm). exact (pfd_zs_out _ _ _ _ _ _ _ _ _ _ ZP').
  - eapply (D_own g _ acc m m' HD); [| exact WM| exact DSm].
    eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (_ & Hx & _).
    split; [exact Hx| exact I].
Qed.

(** The loop's post: [PDecompGM.pfdm_decomp]'s premise at [Qd]. *)
Definition QL : R -> St -> machine_state -> Prop :=
  fun res s' ms' =>
    evt usegs (Qd (gdtail user had (fst (fst res)) (snd res), snd (fst res), gdres (snd res)) s') ms'.

Section Loop.
(** The destination's two walks.  The tail from 0x1f064 with the loop's last handle [g] and s1 = [r] (C's ret; how
    is GZIP, or LOOK after trailing garbage): gz_decomp's post. *)
Hypothesis TAIL : forall (g : G) (r : Z) acc s m (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  dinv g acc s m -> (g_how g = GZIP \/ g_how g = LOOK) -> - 2 ^ 31 <= r < 2 ^ 31 ->
  (r = 1 \/ g_how g = LOOK -> g_err g <> Z_BUF_ERROR) -> frm0 fc ->
  evt usegs (Qd (gdtail user had g r, acc, gdres r) s)
    (MS (DR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz r) t3 t4 t5 t6) F (wz PC_GDC_TAIL) fc None m (seg_rom usegs)).

(** The inflate call of a round: to the loop invariant of the round's handle and bytes, with inflate's code in a0
    and strm->msg as inflate left it. *)
Hypothesis INFLCALL : forall (g : G) acc is s m (t0 t1 t2 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  tinv g acc s m -> 0 < s_aout (g_strm g) -> s_ain (g_strm g) <> 0 -> s_z (g_strm g) = ZInf is -> frm0 fc ->
  implM usegs (gi_inflate gops is (in_avail g) (s_aout (g_strm g))) s
    (fun res s' ms' =>
       let '(is', used, outb, rc, zmsg) := res in
       exists (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
         ms' = MS (DR (wz PC_GDC_INFL_RET) u0 u1 u2 (wz rc) u3 u4 u5 u6 u7 u8 u9 s1v u10 u11 u12 u13) F'
                  (wz PC_GDC_INFL_RET) fc' None m' (seg_rom usegs)
         /\ frm0 fc' /\ tinv (gd_g3 user g is' used outb) (gd_acc user acc outb) s' m'
         /\ - 2 ^ 31 <= rc < 2 ^ 31 /\ gd_mfact (A + GZ_OFF_STRM + ZSTREAM_PUB) zmsg m')
    (MS (DR (wz PC_GDC_INFL_RET) t0 t1 t2 (wz (A + 136)) (wz 0) a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6) F (wz GDC_INFLATE) fc
        None m (seg_rom usegs)).

(** The loop from its head with [n] rounds of fuel; s1 = [rprev], the previous answer. *)
Definition LOOPN (n : nat) : Prop :=
  forall (g : G) acc rprev s m (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  tinv g acc s m -> 0 < s_aout (g_strm g) -> - 2 ^ 31 <= rprev < 2 ^ 31 -> rprev <> 1 -> frm0 fc ->
  implM usegs (gz_decomp_loop gops gfuel n g user acc had rprev) s QL
    (MS (DR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz rprev) t3 t4 t5 t6) F (wz PC_GDC_HEAD) fc None m (seg_rom usegs)).

(** A segment of RDecomp14's, at this frame. *)
Local Ltac seg L :=
  first [eapply L with (A := A) (lo := lo) (had := had) | eapply L with (A := A) (had := had)];
  try (match goal with |- _ mod 8 = 0 => exact pfd_A8 end).

(** After gz_error's return (at the tail, s1 = [r], not Z_STREAM_END): gz_decomp's post. *)
Lemma pfd_err_tail : forall (g : G) acc r s m (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  tinv g acc s m -> - 2 ^ 31 <= r < 2 ^ 31 -> r <> 1 -> frm0 fc ->
  evt usegs (QL (g, acc, r) s)
    (MS (DR (wz PC_GDC_TAIL) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz r) t3 t4 t5 t6) F (wz PC_GDC_TAIL) fc None m
        (seg_rom usegs)).
Proof.
  intros g acc r s m t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc [T Ehow] Hr Hr1 Hfc.
  apply evt_done. unfold QL. cbn [fst snd].
  apply TAIL; [exact T| left; exact Ehow| exact Hr| | exact Hfc].
  intros [E|E]; exfalso; [exact (Hr1 E)| rewrite Ehow in E; unfold GZIP, LOOK in E; lia].
Qed.

(** After inflate's return with [rc]: the junk store, then by [rc] an error arm's gz_error, the trailing-garbage
    exit, the next round, or the tail. *)
Lemma pfd_class : forall n acc0 (g1 : G) is' used outb rc zmsg s m
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  LOOPN n -> tinv (gd_g3 user g1 is' used outb) (gd_acc user acc0 outb) s m -> - 2 ^ 31 <= rc < 2 ^ 31 ->
  g_err g1 <> Z_BUF_ERROR -> gd_mfact (A + GZ_OFF_STRM + ZSTREAM_PUB) zmsg m -> frm0 fc ->
  gd_infl gops gfuel user n acc0 had g1 QL (is', used, outb, rc, zmsg) s
    (MS (DR (wz PC_GDC_INFL_RET) t0 t1 t2 (wz rc) a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6) F (wz PC_GDC_INFL_RET) fc None m
        (seg_rom usegs)).
Proof.
  intros n acc0 g1 is' used outb rc zmsg s m t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 F fc LP T3 Hrc Hebuf MF Hfc.
  pose proof pfd_env0 as (Hlo0 & Hsp63 & HAlo & Hlo96). pose proof Hhad0 as Hhad.
  unfold gd_infl. cbv beta iota.
  set (g3 := gd_g3 user g1 is' used outb) in *. set (acc := gd_acc user acc0 outb) in *.
  assert (Hebuf3 : g_err g3 <> Z_BUF_ERROR) by (unfold g3, gd_g3; destruct user; exact Hebuf).
  pose proof (pfd_junk g3 acc rc s m t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 F fc T3 Hrc) as J.
  set (g4 := gd_g4 had g3) in *.
  assert (Hebuf4 : g_err g4 <> Z_BUF_ERROR)
    by (unfold g4, gd_g4; destruct (s_aout (g_strm g3) <? had); exact Hebuf3).
  split; [|split; [|split; [|split; [|split]]]].
  - (* Z_STREAM_ERROR / Z_NEED_DICT *)
    intros Erc. eapply implM_evt; [exact J|]. intros ms1 (m1 & -> & T4 & MU1 & MI1).
    pose proof Erc as Erc'. unfold Z_STREAM_ERROR, Z_NEED_DICT in Erc'.
    eapply implM_evt; [seg gdc_rc_corrupt; first [exact MI1 | lia]|]. intros ms2 ->.
    destruct (pfd_lit_corrupt m1 MI1) as (Lc & Lro & Lsl).
    apply (pfd_gzerr g4 acc Z_STREAM_ERROR msg_inflate_corrupt GDC_MSG_CORRUPT s m1);
      [exact T4| right; right; right; reflexivity| intros C; unfold Z_STREAM_ERROR, Z_BUF_ERROR in C; lia
      | exact Lc| exact Lro| vm_compute; discriminate| intros _; exact Lsl| exact Hfc|].
    intros g' s'' m'' v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 F'' fc'' T5 Hfc5 _.
    apply pfd_err_tail; [exact T5| exact Hrc| lia| exact Hfc5].
  - (* Z_MEM_ERROR *)
    intros Erc. eapply implM_evt; [exact J|]. intros ms1 (m1 & -> & T4 & MU1 & MI1).
    pose proof Erc as Erc'. unfold Z_MEM_ERROR in Erc'. subst rc.
    eapply implM_evt; [seg gdc_rc_mem; first [exact MI1 | lia]|]. intros ms2 ->.
    destruct (pfd_lit_oom m1 MI1) as (Lc & Lro & Lsl).
    apply (pfd_gzerr g4 acc Z_MEM_ERROR msg_out_of_memory GDC_MSG_OOM s m1);
      [exact T4| right; left; reflexivity| intros C; unfold Z_MEM_ERROR, Z_BUF_ERROR in C; lia
      | exact Lc| exact Lro| vm_compute; discriminate| intros _; exact Lsl| exact Hfc|].
    intros g' s'' m'' v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 F'' fc'' T5 Hfc5 _.
    apply pfd_err_tail; [exact T5| lia| lia| exact Hfc5].
  - (* Z_DATA_ERROR with junk = 1: trailing garbage *)
    intros Erc Ej. eapply evt_cut; [exact J|]. intros ms1 (m1 & -> & T4 & MU1 & MI1).
    pose proof Erc as Erc'. unfold Z_DATA_ERROR in Erc'. subst rc.
    eapply evt_cut; [eapply pfd_trail; [exact T4| exact Ej| exact Hebuf4]|].
    intros ms2 (m2 & b0 & b1 & -> & D5).
    apply evt_done. unfold QL. cbn [fst snd].
    apply TAIL; [exact D5| right; reflexivity| unfold Z_OK; lia| intros _; exact Hebuf4| exact Hfc].
  - (* Z_DATA_ERROR, a real error: gz_error(state, Z_DATA_ERROR, strm->msg or "compressed data error") *)
    intros Erc Ej. eapply implM_evt; [exact J|]. intros ms1 (m1 & -> & T4 & MU1 & MI1).
    pose proof Erc as Erc'. unfold Z_DATA_ERROR in Erc'. subst rc.
    pose proof (gd_mfact_own A zmsg m m1 MF MU1 MI1) as MF1.
    destruct (pfd_cells g4 acc s m1 (proj1 T4)) as (nxt & inp & outp & start & skip & ni & ti & to & past & rst & pad1 & pa
      & pd & p1 & p2 & GH & ZP & HA0 & HA63 & Hgok & Her0 & Hm & _ & Hsz).
    pose proof (pfd_er_junk g4 Her0 Hm) as Hjk.
    replace (A + GZ_OFF_STRM + ZSTREAM_PUB) with (A + 184) in MF1 by (unfold GZ_OFF_STRM, ZSTREAM_PUB; lia).
    destruct zmsg as [bs|]; cbn [gd_mfact] in MF1.
    + destruct MF1 as (P & HPc & HPs & HPro & HPl & HPsl).
      pose proof (pfd_ro_nz P bs HPro) as HPnz.
      pose proof HPs as (HP0 & _). pose proof (bytes_at_bound _ _ _ _ HP0) as (HPa & _).
      assert (HPb : P < 2 ^ 63).
      { pose proof (bytes_at_below _ _ _ _ MI1 HP0 ltac:(unfold gz_bytes; destruct bs; discriminate)) as B.
        unfold UTOP in B. lia. }
      eapply implM_evt; [seg gdc_rc_data; first [exact GH | exact HPc | exact Ej | exact MI1 | lia]|]. intros ms2 ->.
      replace (P =? 0) with false by (symmetry; apply Z.eqb_neq; exact HPnz).
      apply (pfd_gzerr g4 acc Z_DATA_ERROR bs P s m1);
        [exact T4| right; right; left; reflexivity| intros C; unfold Z_DATA_ERROR, Z_BUF_ERROR in C; lia
        | exact HPs| exact HPro| exact HPl| intros _; exact HPsl| exact Hfc|].
      intros g' s'' m'' v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 F'' fc'' T5 Hfc5 _.
      apply pfd_err_tail; [exact T5| lia| lia| exact Hfc5].
    + eapply implM_evt; [seg gdc_rc_data; first [exact GH | exact MF1 | exact Ej | exact MI1 | lia]|]. intros ms2 ->.
      destruct (pfd_lit_data m1 MI1) as (Lc & Lro & Lsl).
      apply (pfd_gzerr g4 acc Z_DATA_ERROR msg_data_error GDC_MSG_DATA s m1);
        [exact T4| right; right; left; reflexivity| intros C; unfold Z_DATA_ERROR, Z_BUF_ERROR in C; lia
        | exact Lc| exact Lro| vm_compute; discriminate| intros _; exact Lsl| exact Hfc|].
      intros g' s'' m'' v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 F'' fc'' T5 Hfc5 _.
      apply pfd_err_tail; [exact T5| lia| lia| exact Hfc5].
  - (* another code, not Z_STREAM_END, with room left: the next round *)
    intros N1 N2 N3 N4 N5 N6. eapply implM_evt; [exact J|]. intros ms1 (m1 & -> & T4 & MU1 & MI1).
    unfold Z_STREAM_ERROR, Z_NEED_DICT, Z_MEM_ERROR, Z_DATA_ERROR, Z_STREAM_END in N1, N2, N3, N4, N6.
    pose proof T4 as ((_ & _ & Hao4 & _) & _).
    (* MU: RDecompG's gdc_rc_loop / gdc_rc_done carry the section's [0 < A] *)
    destruct (pfd_cells g4 acc s m1 (proj1 T4)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _
      & HA0 & _).
    eapply implM_evt; [seg gdc_rc_loop; first [exact MI1 | lia]|]. intros ms2 ->.
    apply LP; [exact T4| lia| exact Hrc| exact N6| exact Hfc].
  - (* Z_STREAM_END, or no room left: the tail *)
    intros N1 N2 N3 N4 Hd. eapply evt_cut; [exact J|]. intros ms1 (m1 & -> & T4 & MU1 & MI1).
    unfold Z_STREAM_ERROR, Z_NEED_DICT, Z_MEM_ERROR, Z_DATA_ERROR, Z_STREAM_END in N1, N2, N3, N4, Hd.
    pose proof T4 as ((_ & _ & Hao4 & _) & _).
    destruct (pfd_cells g4 acc s m1 (proj1 T4)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _
      & HA0 & _).
    eapply evt_cut; [seg gdc_rc_done; first [exact MI1 | lia]|]. intros ms2 ->.
    apply evt_done. unfold QL. cbn [fst snd].
    apply TAIL; [exact (proj1 T4)| left; exact (proj2 T4)| exact Hrc| intros _; exact Hebuf4| exact Hfc].
Qed.

(** One inflate call of a round, and the dispatch on its code. *)
Lemma pfd_infl : forall n acc (g : G) is rprev s m (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  LOOPN n -> tinv g acc s m -> 0 < s_aout (g_strm g) -> s_ain (g_strm g) <> 0 -> s_z (g_strm g) = ZInf is -> frm0 fc ->
  implM usegs (gi_inflate gops is (in_avail g) (s_aout (g_strm g))) s (gd_infl gops gfuel user n acc had g QL)
    (MS (DR (wz PC_GDC_INFL_RET) t0 t1 t2 (wz (A + 136)) (wz 0) a2 a3 a4 a5 a6 a7 (wz rprev) t3 t4 t5 t6) F
        (wz GDC_INFLATE) fc None m (seg_rom usegs)).
Proof.
  intros n acc g is rprev s m t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc LP T0 Hao0 Hain Ez Hfc.
  destruct (pfd_cells g acc s m (proj1 T0)) as (nxt & inp & outp & start & skip & ni & ti & to & past & rst & pad1 & pa
    & pd & p1 & p2 & _ & _ & _ & _ & _ & Her0 & Hm & _ & _).
  pose proof (pfd_er_nobuf g Her0 Hm Hain) as Hebuf.
  eapply implM_mono;
    [exact (INFLCALL g acc is s m t0 t1 t2 a2 a3 a4 a5 a6 a7 (wz rprev) t3 t4 t5 t6 F fc T0 Hao0 Hain Ez Hfc)|].
  intros [[[[is' used] outb] rc] zmsg] s' ms'
         (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & F' & fc' & m' & -> & Hfc' & T3 & Hrc
          & MF).
  exact (pfd_class n acc g is' used outb rc zmsg s' m' u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (wz rprev) u10 u11 u12 u13 F' fc' LP
           T3 Hrc Hebuf MF Hfc').
Qed.

(** A round from the loop head with nothing to read: gz_avail, then its -1, the end of the input, or inflate. *)
Lemma pfd_avail : forall n acc (g : G) rprev s m (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  LOOPN n -> tinv g acc s m -> 0 < s_aout (g_strm g) -> s_ain (g_strm g) = 0 -> - 2 ^ 31 <= rprev < 2 ^ 31 ->
  rprev <> 1 -> frm0 fc ->
  implM usegs (gz_decomp_loop gops gfuel (S n) g user acc had rprev) s QL
    (MS (DR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz rprev) t3 t4 t5 t6) F (wz PC_GDC_HEAD) fc None m (seg_rom usegs)).
Proof.
  laws. intros n acc g rprev s m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc LP T0 Hao0 Hain Hr1 Hr1' Hfc.
  pose proof T0 as ((INV & DO & Hao & HD) & Ehow).
  pose proof INV as (Henv & Hfr & [j FR] & STK & Hgz & Hm & Her & Hrok & Hpos & MI & Hsz).
  pose proof pfd_env0 as (Hlo0 & Hsp63 & HAlo & Hlo96). pose proof pfd_spi as Hspi. pose proof pfd_sp96_mod as Hsp96.
  pose proof pfd_stk as (Hstka & _ & _). pose proof Hhad0 as Hhad.
  eapply pfdm_avail; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hain].
  destruct (pfd_cells g acc s m (proj1 T0)) as (nxt & inp & outp & start & skip & ni & ti & to & past & rst & pad1 & pa
    & pd & p1 & p2 & GH & ZP & HA0 & HA63 & Hgok & Her0 & _ & _ & _).
  rewrite Hain in ZP.
  eapply implM_evt; [seg gdc_head_avail; first [exact ZP | exact MI | lia]|]. intros ms ->.
  pose proof (AVAIL g A (NO g acc) (s_aout (g_strm g)) Hsz) as AC.
  unfold gz_contract, call_contract in AC.
  change (wz GZ_AVAIL) with (wz (gzio_pc_u FGz_avail)).
  eapply implM_mono.
  { eapply AC; [exact Henv| | rewrite Hspi; lia| exact Hsp96| exact Hfc].
    cbv beta. split; [| exact DO].
    split; [split; [exact Hgz| reflexivity]|]. split; [exact Hm|]. split; [exact Her| exact Hrok]. }
  intros [g1 rr] s' ms' Hp. unfold gz_post in Hp.
  destruct Hp as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F' & fc' & m' & -> &
                  Hfc' & Henv2 & Hfr2 & Hk2 &
                  (((Ea0 & Hrr & Hm1 & (Hgz1 & Her1 & Hrok1)) & Hpos1 & Hlr1) & Ez1 & Hek & Has & (Eout & Enout & Eaout &
                   Ehow1) & DO1)).
  cbn [fst snd] in *.
  rewrite pa_gzw_wz in Ea0. subst k3.
  rewrite ret_pc_even by (unfold PC_GDC_AVAIL_RET; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  pose proof (Her1 g1 eq_refl) as Her10.
  assert (Ehow1' : g_how g1 = GZIP) by (rewrite Ehow1; exact Ehow).
  pose proof (pfd_er_gzip_size g1 Her10 Hm1 Ehow1') as Hsz1.
  assert (DSm : dst_same g g1) by (split; [exact Eout| split; [exact Enout| exact Eaout]]).
  assert (T1 : tinv g1 acc s' m').
  { split; [| exact Ehow1'].
    split; [|split; [|split]].
    - split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]].
      + exact Henv2.
      + eapply Ltrans; [exact Hfr| eapply Lmono; [exact Hfr2| rewrite Hspi; lia| intros x _; exact I]].
      + exists j. apply (pa_rw_cells_eq usegs m m' _ _ FR). intros x Hx.
        eapply Labove; [exact Hfr2| rewrite Hspi; lia| exact I].
      + pose proof (Lstk _ _ _ _ _ _ _ Henv2) as S2. rewrite Hspi in S2. exact S2.
      + exact Hgz1.
      + exact Hm1.
      + exact Her1.
      + exact Hrok1.
      + exact (pfd_same_posG_trans _ _ _ Hpos Hpos1).
      + exact MI2.
      + exact Hsz1.
    - rewrite (NO_same _ _ acc DSm), Eaout. exact DO1.
    - rewrite Eaout. exact Hao.
    - exact (D_call g g1 acc s s' m m' HD INV Hfr2 DSm). }
  destruct (pfd_cells g1 acc s' m' (proj1 T1)) as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & ti1 & to1 & past1 & rst1
    & pad11 & pa1 & pd1 & p11 & p21 & GH1 & ZP1 & _ & _ & Hgok1 & _ & _ & _ & _).
  split.
  { intros N. exact (pfd_er_zinf g1 Her10 Hm1 Hsz1). }
  split; [|split; [|split]].
  - (* gz_avail returned -1: s1 = state->err, to the tail *)
    intros ->.
    assert (Hie : - 2 ^ 31 <= g_err g1 < 2 ^ 31).
    { pose proof Hgok1 as K. unfold gz_ok in K. hsp K. match goal with H : in_int (g_err g1) |- _ => exact H end. }
    eapply evt_cut; [seg gdc_avail_m1; first [exact GH1 | exact MI2 | lia]|]. intros ms (b0 & ->).
    apply evt_done. unfold QL. cbn [fst snd].
    apply TAIL; [exact (proj1 T1)| left; exact Ehow1'| exact Hie| | exact Hfc'].
    intros [E|E]; [rewrite E; unfold Z_BUF_ERROR; lia| exfalso; rewrite Ehow1' in E; unfold GZIP, LOOK in E; lia].
  - (* the end of the input, no stall: gz_error(state, Z_BUF_ERROR, "unexpected end of file"), to the tail *)
    intros N Ea Eg. destruct Hrr as [-> | ->]; [| exfalso; apply N; reflexivity].
    destruct (Has eq_refl) as [_ Heof]. specialize (Heof Ea).
    rewrite Ea in ZP1.
    eapply implM_evt; [seg gdc_eoi_err; first [exact GH1 | exact ZP1 | exact Eg | exact MI2 | lia]|]. intros ms ->.
    destruct (pfd_lit_eof m' MI2) as (Lc & Lro & Lsl).
    apply (pfd_gzerr g1 acc Z_BUF_ERROR msg_unexpected_eof GDC_MSG_EOF s' m');
      [exact T1| left; reflexivity| intros _; split; [exact Heof| exact Ea]| exact Lc| exact Lro
      | vm_compute; discriminate| intros _; exact Lsl| exact Hfc'|].
    intros g' s'' m'' v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 F'' fc'' T4 Hfc4 _.
    apply pfd_err_tail; [exact T4| exact Hr1| exact Hr1'| exact Hfc4].
  - (* the end of the input with a stall: a read handle never has [again] *)
    intros N Ea Eg. exfalso. exact (Eg (pfd_er_again g1 Her10 Hm1)).
  - (* input: inflate *)
    intros N Ea is1 Ez1'. destruct Hrr as [-> | ->]; [| exfalso; apply N; reflexivity].
    pose proof (pfd_ain_rng g1 Hgok1 Her10 Hm1 Ea) as Har.
    eapply implM_evt; [seg gdc_avail_go; first [exact ZP1 | exact MI2 | lia]|]. intros ms ->.
    apply (pfd_infl n acc g1 is1 rprev s' m'); [exact LP| exact T1| rewrite Eaout; exact Hao0| exact Ea| exact Ez1'
                                               | exact Hfc'].
Qed.

Lemma pfd_loop : forall n, LOOPN n.
Proof.
  induction n as [|n IH]; intros g acc rprev s m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc T0 Hao0 Hr1 Hr1'
    Hfc.
  - apply pfdm_nofuel. exact gunr_munr.
  - destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [Ea|Ea].
    + eapply pfd_avail; eassumption.
    + pose proof pfd_env0 as (Hlo0 & Hsp63 & HAlo & Hlo96). pose proof Hhad0 as Hhad.
      destruct (pfd_cells g acc s m (proj1 T0)) as (nxt & inp & outp & start & skip & ni & ti & to & past & rst & pad1 & pa
        & pd & p1 & p2 & GH & ZP & HA0 & HA63 & Hgok & Her0 & Hm & MI & Hsz).
      destruct (pfd_er_zinf g Her0 Hm Hsz) as (is & Ez).
      eapply pfdm_noavail; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Ea];
        [exists is; exact Ez|].
      split; [|split; [|split]].
      * intros C. discriminate C.
      * intros _ C. contradiction.
      * intros _ C. contradiction.
      * intros _ _ is' Ez'. rewrite Ez in Ez'. injection Ez' as <-.
        pose proof (pfd_ain_rng g Hgok Her0 Hm Ea) as Har.
        eapply implM_evt; [seg gdc_head_inflate; first [exact ZP | exact MI | lia]|]. intros ms ->.
        apply (pfd_infl n acc g is rprev s m); [exact IH| exact T0| exact Hao0| exact Ea| exact Ez| exact Hfc].
Qed.

(** gz_decomp from its entry: the frame pushed, the loop, the tail. *)
Lemma pfd_decomp : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzh s0 m0 A (Some g0) -> g_mode g0 = GZ_READ -> gz_erG (Some g0) -> rd_okG rd_file (Some g0) s0 ->
  rw_cells usegs m0 (A + GZ_OFF_STRM + 24) [C8 (wz (NO g0 [])); C4 (wz had)] -> D g0 [] m0 ->
  g_how g0 = GZIP -> frm0 fc ->
  implM usegs (gz_decomp gops gfuel g0 user) s0 Qd
    (MS (mkR ra sp gp tp t0 t1 t2 s0r s1r (wz A) a1 a2 a3 a4 a5 a6 a7 s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 t3 t4 t5
             t6) F (wz GDC_DECOMP) fc None m0 (seg_rom usegs)).
Proof.
  laws. intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hgz Hm Her Hrok DO HD0 Ehow Hfc.
  pose proof pfd_env0 as (Hlo0 & Hsp63 & HAlo & Hlo96). pose proof pfd_spi as Hspi. pose proof Hhad0 as Hhad.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI0. pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK0.
  destruct (pfd_rel_rd s0 m0 A g0 Hgz Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & past & rst & ao & pad0
    & pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & EA & Hgok & HA0 & HA63).
  pose proof (pfd_zs_fix _ _ _ _ _ _ _ _ _ _ _ _ Hzs DO) as ZP.
  pose proof (glk_hd_of g0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GH.
  pose proof (Her g0 eq_refl) as Her0.
  pose proof (pfd_er_gzip_size g0 Her0 Hm Ehow) as Hsz.
  eapply pfdm_decomp; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr].
  eapply implM_evt.
  { seg gdc_entry; first [exact GH | exact ZP | exact STK0 | exact MI0 | lia]. }
  intros ms (m1 & j & -> & FR1 & STK1 & GH1 & ZP1 & MU1 & WM1 & MI1).
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g0))) m0 m1).
  { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  assert (Hsrc : s_ain (g_strm g0) <> 0 -> exists off, s_src (g_strm g0) = SrcIn off).
  { intros N. destruct (Her0 Hm) as (_ & _ & _ & _ & _ & _ & E7 & _). destruct (E7 N) as (off & E & _).
    exists off. exact E. }
  pose proof (law_below _ _ _ _ _ _ _ Henv0) as Hb.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hb.
  assert (T0 : tinv g0 [] s0 m1).
  { split; [| exact Ehow].
    split; [|split; [|split]].
    - split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]].
      + apply (Lpush c s0 m0 m1 _ sp _ tp lo Henv0); [rewrite Hspi; lia| exact MU1'| exact WM1| exact MI1].
      + apply (Lloc c s0 m0 m1 sp Xf lo MU1 WM1). exists (own (Some g0)), tp, lo. split; [exact Henv0| lia].
      + exists j. exact FR1.
      + exact STK1.
      + eapply pfr_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgz| exact Hsrc| exact MU1| exact WM1|].
        eapply Forall_impl; [| exact Hb]. intros [a b] Hab. cbn [fst snd disjoint_from] in *. split; [lia| exact I].
      + exact Hm.
      + exact Her.
      + exact Hrok.
      + split; [reflexivity| split; [reflexivity| split; reflexivity]].
      + exact MI1.
      + exact Hsz.
    - apply (pa_rw_cells_eq usegs m0 m1 _ _ DO). intros x Hx. apply MU1. cbn [outside].
      cbn [cells_size csize Nat.add] in Hx. unfold GZ_OFF_STRM, GZ_STATE_SIZE in *. split; [lia| exact I].
    - lia.
    - eapply (D_own g0 g0 [] m0 m1 HD0); [| exact WM1| apply dst_same_refl].
      eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
  (* MU: gz_decomp's entry leaves a0 = 0 (the result of UBSan's alignment test of the state), not the state *)
  apply (pfd_loop gfuel g0 [] 0 s0 m1 ra t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc T0); [lia| lia| lia
                                                                                                     | exact Hfc].
Qed.

End Loop.

End Run.

End DecompG.
