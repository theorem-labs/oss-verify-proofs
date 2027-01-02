(** * Gz.GzContractsE — gz_comp with lps's write answers, plain (HNE-3     DRAFT;        , 2026-11-02; gzio row 1 at
      alloc_forced_cfg)

    [gz_comp_stmtE]: [GzContracts.gz_comp_stmt]'s text without its last line, the unconditional
    [s_ain (g_strm (fst r)) = 0]. A write error ([Gz.GzCalleesE.write_spec_e]'s -1) in the direct loop or in the deflate
    loop's write-out returns -1 with input still pending (C leaves avail_in as it is). The line
    [snd r = 0 -> s_ain (g_strm (fst r)) = 0] stays. DRAFT for                (R0), to move into GzContracts at assembly
    (the 15:43Z rule: gz_comp_stmt / stmt2 unchanged). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzContracts GzStale.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section ContractsE.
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
Variable wr_ok : St -> Z -> Prop.
(**       lps refuses an n-byte write on fd ([Gz.GzCalleesE.wr_refused]). *)
Variable wr_refused : St -> Z -> Z -> Prop.

Local Notation gzc := (gz_contract segs pc_of stack_of dblocks iblocks env frame).
Local Notation at_file := (GzContracts.at_file segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_w := (GzContracts.res_w segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation user_src := (GzContracts.user_src segs).

(** A handle after a failed write (               21:04Z,         21:01Z): [gzf] with the stream's flag left open. A
    write error after deflate's Z_STREAM_END at Z_FINISH returns with reset 0 and a finished stream, where [gzf]'s
    [zrd (gz_live g)] says "not finished".      (g-residue, 2026-11-03): at [GzStale.gzf_rel_e], so the handle may hold
    a stale caller's buffer (gz_write's failure arm). *)
Definition gzf_e (s : St) (m : mem) (file : Z) (f : option G) : Prop :=
  gzf_rel_e segs addr (fun _ m0 S d => exists b, zrd b m0 S d) zri d_tin d_tout i_tin i_tout dblocks iblocks m file f
  /\ (forall g, f = Some g -> gz_ok g /\ 0 < file /\ file + GZ_STATE_SIZE < 2 ^ 63).

Definition res_w_e (file : Z) (r : G * Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  (a0' = gzw (snd r) /\ gzf_e s' m' file (Some (fst r))) /\ fresh_ok (fst r) /\ msg_ok (fst r) /\ out_ok (fst r).

(**       [gzf] / [res_w] at [GzStale.gzf_rel_e] (the stream's flag kept): a failed gz_write's handle, whose caller's
    buffer gz_write's failure arm may have made stale. *)
Definition gzf_s (s : St) (m : mem) (file : Z) (f : option G) : Prop :=
  gzf_rel_e segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m file f
  /\ (forall g, f = Some g -> gz_ok g /\ 0 < file /\ file + GZ_STATE_SIZE < 2 ^ 63).

Definition res_w_s (file : Z) (r : G * Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  (a0' = gzw (snd r) /\ gzf_s s' m' file (Some (fst r))) /\ fresh_ok (fst r) /\ msg_ok (fst r) /\ out_ok (fst r).

Lemma res_w_s_of : forall file r s' m' a0',
  res_w file r s' m' a0' -> res_w_s file r s' m' a0'.
Proof.
  intros file r s' m' a0' [[Ea [Hrel Hok]] Hr]. split; [| exact Hr]. split; [exact Ea|].
  split; [exact (gzf_rel_to_e _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel)| exact Hok].
Qed.

(** gz_rel_e at a weaker stream relation. *)
Lemma gz_rel_e_zrd_mono : forall (zrd1 zrd2 : bool -> mem -> Z -> DS -> Prop) m A (g : G),
  (forall b m0 S d, zrd1 b m0 S d -> zrd2 b m0 S d) ->
  gz_rel_e segs addr zrd1 zri d_tin d_tout i_tin i_tout dblocks iblocks m A g ->
  gz_rel_e segs addr zrd2 zri d_tin d_tout i_tin i_tout dblocks iblocks m A g.
Proof.
  intros zrd1 zrd2 m A g Hz (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                             pad1 & p1 & p2 & H1 & H2 & H3 & H4 & H5 & H6 & H7).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [| split; assumption].
  unfold gz_zstate in *. destruct (s_z (g_strm g)); try exact H5.
  destruct H5 as (Hd & E1 & E2). exact (conj (Hz _ _ _ _ Hd) (conj E1 E2)).
Qed.

Lemma res_w_e_of_s : forall file r s' m' a0',
  res_w_s file r s' m' a0' -> res_w_e file r s' m' a0'.
Proof.
  intros file r s' m' a0' [[Ea [Hrel Hok]] Hr]. split; [| exact Hr]. split; [exact Ea|]. split; [| exact Hok].
  destruct Hrel as [Ef Hr']. split; [exact Ef|].
  eapply gz_rel_e_zrd_mono; [| exact Hr']. intros b m0 S d H. exists b. exact H.
Qed.

(** A [res_w_s] handle that is not stale is [res_w]'s. *)
Lemma gzf_e_of_s : forall s m file (f : option G), gzf_s s m file f -> gzf_e s m file f.
Proof.
  intros s m file [g|] [Hrel Hok]; split; try exact Hok; cbn in Hrel |- *; [| exact Hrel].
  destruct Hrel as [Ef Hr]. split; [exact Ef|].
  eapply gz_rel_e_zrd_mono; [| exact Hr]. intros b m0 S d H. exists b. exact H.
Qed.

(**      on k1r (g-residue, 2026-11-03 13:4xZ; TL 13:12Z item 3 (vi)): [gzf_e] and [GzContracts.gzf] at the
    existential stream relation (gzf_e's text before     ), one from the other on a handle that is not short. *)
Lemma gzf_e_to_ex : forall s m file (f : option G), gzf_e s m file f ->
  (forall g, f = Some g -> in_short g = false) ->
  GzContracts.gzf segs addr (fun _ m0 S d => exists b, zrd b m0 S d) zri d_tin d_tout i_tin i_tout dblocks iblocks
    s m file f.
Proof.
  intros s m file [g|] [Hrel Hok] Hl; split; try exact Hok; cbn in Hrel |- *; [| exact Hrel].
  destruct Hrel as [Ef Hr]. split; [exact Ef| exact (gz_rel_e_long _ _ _ _ _ _ _ _ _ _ _ _ _ Hr (Hl g eq_refl))].
Qed.

Lemma gzf_e_of_ex : forall s m file (f : option G),
  GzContracts.gzf segs addr (fun _ m0 S d => exists b, zrd b m0 S d) zri d_tin d_tout i_tin i_tout dblocks iblocks
    s m file f -> gzf_e s m file f.
Proof.
  intros s m file [g|] [Hrel Hok]; split; try exact Hok; cbn in Hrel |- *; [| exact Hrel].
  destruct Hrel as [Ef Hr]. split; [exact Ef| exact (gz_rel_to_e _ _ _ _ _ _ _ _ _ _ _ _ _ Hr)].
Qed.

Lemma gzf_of_s : forall s m file (f : option G), gzf_s s m file f ->
  (forall g, f = Some g -> in_short g = false) -> GzContracts.gzf segs addr zrd zri d_tin d_tout i_tin i_tout
                                                      dblocks iblocks s m file f.
Proof.
  intros s m file [g|] [Hrel Hok] Hl; split; try exact Hok; cbn in Hrel |- *; [| exact Hrel].
  destruct Hrel as [Ef Hr]. split; [exact Ef| exact (gz_rel_e_long _ _ _ _ _ _ _ _ _ _ _ _ _ Hr (Hl g eq_refl))].
Qed.

Lemma res_w_of_s : forall file r s' m' a0',
  res_w_s file r s' m' a0' -> in_short (fst r) = false -> res_w file r s' m' a0'.
Proof.
  intros file r s' m' a0' [[Ea [[Ef Hrel] Hok]] Hr] Hl. split; [| exact Hr]. split; [exact Ea|].
  split; [| exact Hok]. split; [exact Ef| exact (gz_rel_e_long _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel Hl)].
Qed.

(** gz_rel at a weaker stream relation. *)
Lemma gz_rel_zrd_mono : forall (zrd1 zrd2 : bool -> mem -> Z -> DS -> Prop) m A (g : G),
  (forall b m0 S d, zrd1 b m0 S d -> zrd2 b m0 S d) ->
  gz_rel segs addr zrd1 zri d_tin d_tout i_tin i_tout dblocks iblocks m A g ->
  gz_rel segs addr zrd2 zri d_tin d_tout i_tin i_tout dblocks iblocks m A g.
Proof.
  intros zrd1 zrd2 m A g Hz (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                             pad1 & p1 & p2 & H1 & H2 & H3 & H4 & H5 & H6 & H7).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [| split; assumption].
  unfold gz_zstate in *. destruct (s_z (g_strm g)); try exact H5.
  destruct H5 as (Hd & E1 & E2). exact (conj (Hz _ _ _ _ Hd) (conj E1 E2)).
Qed.

(** A failed call's err (    ,               's ERR, GzADrv.GzuWBa): set, and not Z_BUF_ERROR (gzseek reads
    Z_BUF_ERROR as no error). A write side error is gz_error's Z_ERRNO, or Z_MEM_ERROR (gz_init, or the message). *)
Definition err_set (e : Z) : Prop := e <> Z_OK /\ e <> Z_BUF_ERROR.

(** A failed gz_comp's handle (    ,         2026-11-03): live as [gzf] says, unless a Z_FINISH call finished the
    stream and then its write-out failed; deflate finishes a stream only with all its input used, so nothing is
    pending then (              's WBOUND stream clause, GzADrv.GzuWBc [WC]). gzclose_w needs it: its gz_comp at
    Z_FINISH is the only call on such a handle ([gz_comp_stmtEf]). *)
Definition comp_fin (flush file : Z) (r : G * Z) (s' : St) (m' : mem) : Prop :=
  GzContracts.gzf segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s' m' file (Some (fst r))
  \/ (flush = Z_FINISH /\ s_ain (g_strm (fst r)) = 0).

(** A caller's buffer still pending after gz_comp is the one pending before (gz_comp only advances next_in;     ):
    what lets gz_write's large branch say that its failed round left the caller's buffer, and nothing else, pending. *)
Definition src_keep (g g' : G) : Prop :=
  forall bs off, s_src (g_strm g) = SrcUser bs off ->
    s_ain (g_strm g') = 0 \/ exists off', s_src (g_strm g') = SrcUser bs off'.

(**       what a gz_comp that failed at Z_NO_FLUSH leaves for gzclose_w's gz_comp(Z_FINISH), whose first act on the
    handle is the same write: in deflate mode the output was full ([avail_out] = 0, gz_dloop writes out at Z_NO_FLUSH
    only then) and the write of [x.next .. next_out] is refused; in direct mode the write of [min(avail_in, 2^30)]
    bytes at [next_in] is refused. *)
Definition stale_ok (s : St) (g : G) : Prop :=
  (g_direct g = 0 -> s_aout (g_strm g) = 0 /\ x_next (g_x g) < s_nout (g_strm g)
                     /\ wr_refused s (g_fd g) (Z.min (s_nout (g_strm g) - x_next (g_x g)) GZ_MAXPUT)
                     /\ g_reset g = 0)
  /\ (g_direct g <> 0 -> wr_refused s (g_fd g) (Z.min (s_ain (g_strm g)) GZ_MAXPUT)).

(**     , F3 (a') (g-residue 13:07Z; TL 13:52Z,        's lps check 13:51Z): a direct-mode handle's next_in as
    gzclose_w's retry hands it to write(2): the range inside user space (lps's [access_okb]: below TASK_SIZE =
    [Lib.Mem.UTOP], 2^47), next_in being the WORD the cell holds, read as an address by [bv_unsigned]. It reads only
    the next_in cell, so a store that keeps the handle's state keeps it. gz_write's failure arm proves it from gz_rel's
    caller's-buffer clause ([Lib.Mem.bytes_at_below]). *)
Definition stale_map1 (m : mem) (file : Z) (g : G) : Prop :=
  g_direct g <> 0 -> forall w : word, bytes_at segs m (file + GZ_OFF_STRM) (le8 w) ->
  bv_unsigned w + Z.min (s_ain (g_strm g)) GZ_MAXPUT <= UTOP.

(** The word an 8-byte cell holds is determined by the memory (F3 (a'): [stale_map1] at the cell's word). *)
Lemma bytes_at_le8_inj : forall m a (w w' : word),
  bytes_at segs m a (le8 w) -> bytes_at segs m a (le8 w') -> w = w'.
Proof.
  intros m a w w' (_ & _ & H1) (_ & _ & H2).
  rewrite <- (le_bytes_to_word_le8 w), <- (le_bytes_to_word_le8 w'). f_equal.
  apply nth_error_ext. intros i.
  destruct (Nat.lt_ge_cases i 8) as [Hi|Hi].
  - rewrite <- (H1 i ltac:(rewrite length_le8; exact Hi)), <- (H2 i ltac:(rewrite length_le8; exact Hi)).
    reflexivity.
  - assert (E1 : nth_error (le8 w) i = None) by (apply nth_error_None; rewrite length_le8; lia).
    assert (E2 : nth_error (le8 w') i = None) by (apply nth_error_None; rewrite length_le8; lia).
    rewrite E1, E2. reflexivity.
Qed.

(** What a failed gz_write leaves of the input (    ): no caller buffer pending and room after the input, or the
    caller's buffer still pending (the large branch's failed round: zlib 1.3.1, CVE-2026-85091, patch 05).      on
    k1r (g-residue, 2026-11-03): that buffer is stale ([in_short]: gz_write's failure arm forgot it), so a handle
    with a caller's buffer pending is never one gz_rel relates (GZCLOSES: every error result gzclose_w takes is
    [wclose_ok]'s second or third arm). *)
Definition src_err (g : G) : Prop :=
  (src_ok g /\ room_ok g) \/ exists bs off, s_src (g_strm g) = SrcUser bs off /\ in_short g = true.

Lemma res_w_e_of : forall file r s' m' a0',
  res_w file r s' m' a0' -> res_w_e file r s' m' a0'.
Proof.
  intros file r s' m' a0' H. exact (res_w_e_of_s file r s' m' a0' (res_w_s_of file r s' m' a0' H)).
Qed.

(** gz_comp: [GzContracts.gz_comp_stmt]'s text, with its result line split by the result (               21:04Z):
    [res_w] at 0; at -1 [res_w_e], [err_set] (gz_error(Z_ERRNO)) and [comp_fin]; the seek as on
    entry either way (every caller clears a pending seek before gz_comp). The unconditional [s_ain = 0] is gone (a failed write leaves
    input pending). *)
Definition gz_comp_stmtE : Prop :=
  forall (g : G) (file flush : Z),
  0 <= flush <= Z_BLOCK -> g_mode g = GZ_WRITE -> fresh_ok g -> msg_ok g -> out_ok g -> s_ain (g_strm g) < 2 ^ 31 ->
  gzc FGz_comp (Some g) (gz_comp gops gfuel g flush) [] (fun r => Some (fst r))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       at_file (Some g) file s m a0 /\ a1 = gzw flush /\ wr_ok s (g_fd g) /\ user_src m sp file g)
    (fun r s' m' a0' => (snd r = 0 -> res_w file r s' m' a0')
                        /\ (snd r = -1 -> res_w_e file r s' m' a0' /\ err_set (g_err (fst r))
                                          /\ comp_fin flush file r s' m')
                        /\ g_seek (fst r) = g_seek g
                        /\ w_back g (fst r) /\ gz_used (fst r) = gz_used g
                        /\ (snd r = 0 \/ snd r = -1) /\ (g_size g <> 0 -> g_size (fst r) = g_size g)
                        /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ (snd r = 0 -> s_ain (g_strm (fst r)) = 0)
                        /\ g_direct (fst r) = g_direct g /\ src_keep g (fst r)
                        /\ (snd r = -1 -> flush = Z_NO_FLUSH -> g_size g <> 0 -> stale_ok s' (fst r))).

(**       [gz_comp_stmtE] without its last line (the      text), for the callers that do not need [stale_ok]. *)
Definition gz_comp_stmtE0 : Prop :=
  forall (g : G) (file flush : Z),
  0 <= flush <= Z_BLOCK -> g_mode g = GZ_WRITE -> fresh_ok g -> msg_ok g -> out_ok g -> s_ain (g_strm g) < 2 ^ 31 ->
  gzc FGz_comp (Some g) (gz_comp gops gfuel g flush) [] (fun r => Some (fst r))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       at_file (Some g) file s m a0 /\ a1 = gzw flush /\ wr_ok s (g_fd g) /\ user_src m sp file g)
    (fun r s' m' a0' => (snd r = 0 -> res_w file r s' m' a0')
                        /\ (snd r = -1 -> res_w_e file r s' m' a0' /\ err_set (g_err (fst r))
                                          /\ comp_fin flush file r s' m')
                        /\ g_seek (fst r) = g_seek g
                        /\ w_back g (fst r) /\ gz_used (fst r) = gz_used g
                        /\ (snd r = 0 \/ snd r = -1) /\ (g_size g <> 0 -> g_size (fst r) = g_size g)
                        /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ (snd r = 0 -> s_ain (g_strm (fst r)) = 0)
                        /\ g_direct (fst r) = g_direct g /\ src_keep g (fst r)).

Lemma gz_comp_stmtE_0 : gz_comp_stmtE -> gz_comp_stmtE0.
Proof.
  intros H g file flush H1 H2 H3 H4 H5 H6. specialize (H g file flush H1 H2 H3 H4 H5 H6).
  unfold gz_contract in *. eapply call_contract_mono; [| exact H].
  intros r s' m' a0' (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & _).
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4|]. split; [exact P5|].
  split; [exact P6|]. split; [exact P7|]. split; [exact P8|]. split; [exact P9|]. split; [exact P10| exact P11].
Qed.

(** zlib 1.4 DRAFT (             14:22Z; TL 14:24Z s2 item 4, a separate statement so that gz_comp_stmtE's citers
    stay put): [gz_comp_stmtE]'s text with ONE conjunct APPENDED, a gz_comp gives back at most the input it was given
    ([avail_in] only goes down: the direct loop and deflate only advance [next_in]).  1.4's gz_zero and gz_write
    count the consumed bytes as [k - avail_in] after a gz_comp, a failed one too ([n -= avail_in]), and that needs
    it.  GzP.GzCompE proves it; [gz_comp_stmtE1_E] gives back [gz_comp_stmtE]. *)
Definition gz_comp_stmtE1 : Prop :=
  forall (g : G) (file flush : Z),
  0 <= flush <= Z_BLOCK -> g_mode g = GZ_WRITE -> fresh_ok g -> msg_ok g -> out_ok g -> s_ain (g_strm g) < 2 ^ 31 ->
  gzc FGz_comp (Some g) (gz_comp gops gfuel g flush) [] (fun r => Some (fst r))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       at_file (Some g) file s m a0 /\ a1 = gzw flush /\ wr_ok s (g_fd g) /\ user_src m sp file g)
    (fun r s' m' a0' => (snd r = 0 -> res_w file r s' m' a0')
                        /\ (snd r = -1 -> res_w_e file r s' m' a0' /\ err_set (g_err (fst r))
                                          /\ comp_fin flush file r s' m')
                        /\ g_seek (fst r) = g_seek g
                        /\ w_back g (fst r) /\ gz_used (fst r) = gz_used g
                        /\ (snd r = 0 \/ snd r = -1) /\ (g_size g <> 0 -> g_size (fst r) = g_size g)
                        /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ (snd r = 0 -> s_ain (g_strm (fst r)) = 0)
                        /\ g_direct (fst r) = g_direct g /\ src_keep g (fst r)
                        /\ (snd r = -1 -> flush = Z_NO_FLUSH -> g_size g <> 0 -> stale_ok s' (fst r))
                        /\ s_ain (g_strm (fst r)) <= s_ain (g_strm g)
                        (* zlib 1.4 (A) (g-residue 17:23Z; TL 17:26Z): APPENDED.  A failed gz_comp leaves [again]
                           0: both write-failure arms set it to [blocked e], and write_spec_e's errno is not EAGAIN;
                           deflate's Z_STREAM_ERROR arm is unreachable (GzCompE l.3503-3506,              17:26Z).
                           ERRATUM a1 (             18:21Z): gz_comp's own gz_init (size 0) fails with -1 and leaves
                           [again] as on entry, with no buffers ([size] 0: gz_init_stmtE's last line), so the line
                           takes gz_zero_stmtE's form. *)
                        /\ (snd r = -1 -> g_again (fst r) = 0 \/ g_size (fst r) = 0)).

Lemma gz_comp_stmtE1_E : gz_comp_stmtE1 -> gz_comp_stmtE.
Proof.
  intros H g file flush H1 H2 H3 H4 H5 H6. specialize (H g file flush H1 H2 H3 H4 H5 H6).
  unfold gz_contract in *. eapply call_contract_mono; [| exact H].
  intros r s' m' a0' (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & _).
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4|]. split; [exact P5|].
  split; [exact P6|]. split; [exact P7|]. split; [exact P8|]. split; [exact P9|]. split; [exact P10|].
  split; [exact P11| exact P12].
Qed.

(** gz_comp at Z_FINISH on a failed write's handle (    ,         2026-11-03; for gzclose_w after an error):
    [gz_comp_stmtE] at Z_FINISH with [gzf_e] for [gzf] and nothing pending ([comp_fin]'s right side). deflate_spec
    takes a finished stream at Z_FINISH. *)
Definition gz_comp_stmtEf : Prop :=
  forall (g : G) (file : Z),
  g_mode g = GZ_WRITE -> fresh_ok g -> msg_ok g -> out_ok g -> s_ain (g_strm g) = 0 ->
  gzc FGz_comp (Some g) (gz_comp gops gfuel g Z_FINISH) [] (fun r => Some (fst r))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       gzf_e s m file (Some g) /\ a0 = wz file /\ a1 = gzw Z_FINISH /\ wr_ok s (g_fd g))
    (fun r s' m' a0' => (snd r = 0 -> res_w file r s' m' a0')
                        /\ (snd r = -1 -> res_w_e file r s' m' a0' /\ err_set (g_err (fst r))
                                          /\ comp_fin Z_FINISH file r s' m')
                        /\ g_seek (fst r) = g_seek g
                        /\ w_back g (fst r) /\ gz_used (fst r) = gz_used g
                        /\ (snd r = 0 \/ snd r = -1) /\ (g_size g <> 0 -> g_size (fst r) = g_size g)
                        /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ (snd r = 0 -> s_ain (g_strm (fst r)) = 0)
                        /\ g_direct (fst r) = g_direct g /\ src_keep g (fst r)).

(**       gz_comp at Z_FINISH on a stale handle (gz_write's failure arm; gzclose_w is the only caller on one, row 1's
    "gzfwrite fails, goto exit, gzclose"). The first act is the write gz_comp failed on, refused again ([stale_ok]), so
    -1 comes back and the stale bytes are never compressed. In direct mode that write reads the stale buffer itself:
    F3 (a') (g-residue 13:07Z; TL 13:52Z): its range is inside user space (below TASK_SIZE = [Lib.Mem.UTOP]: lps's
    [access_okb]; the refusal reads no byte of it), wherever it lies (was: mapped writable; before F3: above [sp] or
    below gz_comp's whole stack, with its bytes). next_in is the cell's WORD, as an address by [bv_unsigned]
    (13:07Z: the text over [ni : Z] asked it of [ni + 2^64] too). *)
Definition gz_comp_stmtEs : Prop :=
  forall (g : G) (file : Z),
  g_mode g = GZ_WRITE -> fresh_ok g -> msg_ok g -> out_ok g -> g_size g <> 0 -> in_short g = true ->
  s_ain (g_strm g) < 2 ^ 31 ->
  gzc FGz_comp (Some g) (gz_comp gops gfuel g Z_FINISH) [] (fun r => Some (fst r))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       gzf_e s m file (Some g) /\ a0 = wz file /\ a1 = gzw Z_FINISH /\ wr_ok s (g_fd g) /\ stale_ok s g
       /\ (g_direct g <> 0 -> forall w : word, bytes_at segs m (file + GZ_OFF_STRM) (le8 w) ->
             bv_unsigned w + Z.min (s_ain (g_strm g)) GZ_MAXPUT <= UTOP))
    (fun r s' m' a0' => snd r = -1 /\ res_w_e file r s' m' a0' /\ err_set (g_err (fst r))
                        /\ g_seek (fst r) = g_seek g /\ w_back g (fst r) /\ gz_used (fst r) = gz_used g
                        /\ g_size (fst r) = g_size g /\ x_pos (g_x (fst r)) = x_pos (g_x g)
                        /\ g_direct (fst r) = g_direct g).

(** gz_zero (     DRAFT,         22:0xZ): [GzContracts.gz_zero_stmt]'s text with [gz_comp_stmtE]'s split result line:
    [res_w] at 0 and at -1 (every gz_comp here is at Z_NO_FLUSH, so the stream stays live: [comp_fin]'s left side;
    2026-11-03), at -1 [err_set]; the seek as on entry either way (gz_seek_pending clears it before). Gone:
    [g_size g <> 0 -> snd r = 0] (a write can fail) and the unconditional [s_ain = 0] (a failed gz_comp leaves zeros
    pending in [in], from its start, with room: [w_back] still holds). *)
(* zlib 1.4 (              , frozen 2026-11-06 per         22:42Z s2 / TL 22:25Z s2; case 2 by signature): 1.4's
   gz_zero(state) has NO len argument and writes [state->skip] zeros, clearing skip on success; the ghost seek
   follows skip.  Against 1.3.1's text: [len] becomes [g_skip g] (no binder, no a1 conjunct); "seek kept" becomes
   "the ghost consistent"; the success clause adds [g_skip (fst r) = 0]. *)
Definition gz_zero_stmtE : Prop :=
  forall (g : G) (file : Z),
  0 < g_skip g < 2 ^ 63 -> g_mode g = GZ_WRITE -> x_pos (g_x g) + g_skip g <= POS_MAX -> fresh_ok g -> msg_ok g ->
  out_ok g -> src_ok g -> room_ok g ->
  gzc FGz_zero (Some g) (gz_zero gops gfuel g) [] (fun r => Some (fst r))
    (fun c s m _ a0 _ _ _ _ _ _ _ => at_file (Some g) file s m a0 /\ wr_ok s (g_fd g))
    (fun r s' m' a0' => (snd r = 0 -> res_w file r s' m' a0')
                        /\ (snd r = -1 -> res_w file r s' m' a0' /\ err_set (g_err (fst r)))
                        /\ g_seek (fst r) = (if g_skip (fst r) =? 0 then 0 else 1)
                        /\ w_back g (fst r) /\ gz_used (fst r) <= x_pos (g_x g) + g_skip g
                        /\ (snd r = 0 \/ snd r = -1) /\ g_direct (fst r) = g_direct g
                        /\ x_pos (g_x g) <= x_pos (g_x (fst r))
                        /\ (snd r = 0 -> x_pos (g_x (fst r)) = x_pos (g_x g) + g_skip g /\ g_skip (fst r) = 0)
                        /\ (g_size g <> 0 -> g_size (fst r) = g_size g)
                        /\ (snd r = 0 -> s_ain (g_strm (fst r)) = 0)
                        (* zlib 1.4 (A) (g-residue 17:23Z; TL 17:26Z): APPENDED.  A -1 from gz_comp leaves [again] 0
                           (gz_comp_stmtE1's last line); a -1 from gz_init (Z_MEM_ERROR) leaves it as on entry, with
                           no buffers ([size] 0: gz_init_stmtE's last line), so its caller can return that handle as
                           a live result (a size-0 write handle has the API invariant). *)
                        /\ (snd r = -1 -> g_again (fst r) = 0 \/ g_size (fst r) = 0)).

(** gz_write (     DRAFT): [GzContracts.gz_write_stmt]'s text, the result split: [len] (or 0 with [len] = 0) is
    [res_w]; 0 with [len <> 0] is an error: [res_w] too (Z_NO_FLUSH only: the stream stays live; 2026-11-03), once the
    buffers exist the seek cleared (gz_seek_pending ran), [err_set], and [src_err]. After an error only the mode and
    the fd are promised back besides: the large branch's loop leaves the caller's buffer pending (zlib 1.3.1,
    CVE-2026-85091, patch 05), and a failed gz_comp may leave [in]'s input past its first byte; [w_back] and the
    [in_off] clause are kept at success. *)
Definition gz_write_stmtE : Prop :=
  forall (g : G) (file Bf len : Z) (buf : list Z),
  0 <= len < 2 ^ 31 -> zlen buf = len -> Forall (fun c => 0 <= c < 256) buf -> g_mode g = GZ_WRITE ->
  gz_room (Some g) len -> fresh_ok g -> msg_ok g -> out_ok g -> src_ok g -> room_ok g ->
  gzc FGz_write (Some g) (gz_write gops gfuel g buf len) [] (fun r => Some (fst r))
    (fun c s m sp a0 a1 a2 _ _ _ _ _ =>
       at_file (Some g) file s m a0 /\ bytes_at segs m Bf (gz_bytes buf) /\ a1 = wz Bf /\ a2 = wz len
       /\ bv_unsigned sp <= Bf /\ wr_ok s (g_fd g) /\ 0 < Bf /\ Bf + len < 2 ^ 63)
    (* zlib 1.4 DRAFT (             15:2xZ; TL 14:24Z s3; for               's co-sign by md5).  1.4's gz_write
       (GzWrite.gz_write) returns [len], or after a failure 0, or [len - left] when the failure was a blocked write
       ([again] set; write_spec_e may answer EAGAIN), so the result is anywhere in [0, len]: the 1.3.1 line
       [snd r = 0 \/ snd r = len] is false at 1.4 and becomes [0 <= snd r <= len], in place.  The error side is
       [snd r <> len]: 1.4 points next_in back at [in] on every exit of the direct loop, so no caller's buffer
       outlives the call, and 1.3.1's stale-buffer clauses (res_w_s, src_err, in_short / stale_ok / stale_map1) are
       gone; a failed gz_comp inside is at Z_NO_FLUSH, so the handle is [res_w] (gz_comp_stmtE's [comp_fin] left
       side); [w_back] holds either way; and a result strictly between 0 and [len] says [again].  1.3.1's
       [g_size <> 0 -> g_seek = 0] on error is dropped: a gz_zero that fails part way leaves skip (and so the ghost
       seek) set. *)
    (fun r s' m' a0' => (snd r = len -> res_w file r s' m' a0' /\ w_back g (fst r)
                                        /\ ((s_ain (g_strm g) <> 0 -> in_off g = 0) ->
                                            s_ain (g_strm (fst r)) <> 0 -> in_off (fst r) = 0))
                        /\ (snd r <> len ->
                              res_w file r s' m' a0' /\ err_set (g_err (fst r)) /\ w_back g (fst r)
                              /\ (snd r <> 0 -> g_again (fst r) <> 0)
                              (* zlib 1.4 (A) (g-residue 17:23Z; TL 17:26Z): APPENDED, as gz_zero_stmtE's last line
                                 (gz_comp's -1 leaves again 0; gz_init's leaves size 0).  With the line before, a
                                 failure with again 0 returns 0, so the result is 0 or len unless size is 0. *)
                              /\ (g_again (fst r) = 0 \/ g_size (fst r) = 0)
                              (* zlib 1.4 (g-residue 22:16Z ask; TL 22:20Z s4): APPENDED, oerr's seek half (1.3.1's
                                 [g_size <> 0 -> g_seek = 0], weakened): after a failure the ghost seek is cleared
                                 once the buffers exist, or as on entry (gz_init failed, or gz_zero failed part way
                                 with skip still set, as it was on entry). *)
                              /\ ((g_size (fst r) <> 0 -> g_seek (fst r) = 0) \/ g_seek (fst r) = g_seek g))
                        /\ g_mode (fst r) = g_mode g /\ g_fd (fst r) = g_fd g
                        /\ gz_used (fst r) <= gz_used g + len
                        /\ 0 <= snd r <= len /\ g_direct (fst r) = g_direct g
                        /\ x_pos (g_x g) <= x_pos (g_x (fst r))).

(** gz_init with its error line (               22:20Z (ii)): [GzContracts.gz_init_stmt]'s text, and a -1 sets err
    (gz_init fails only through gz_error(Z_MEM_ERROR)). From [gz_init_stmt] by GzP.GzInitE's lifting. *)
Definition gz_init_stmtE : Prop :=
  forall (g : G) (file : Z),
  g_size g = 0 -> g_mode g = GZ_WRITE -> s_ain (g_strm g) = 0 -> s_z (g_strm g) = ZNone ->
  (g_direct g <> 0 -> b_ptr (g_out g) = None) -> msg_ok g ->
  gzc FGz_init (Some g) (gz_init gops g) [] (fun r => Some (fst r))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file (Some g) file s m a0)
    (fun r s' m' a0' => (res_w file r s' m' a0' /\ ((snd r = 0 /\ g_size (fst r) <> 0) \/ snd r = -1)
                         /\ g_fd (fst r) = g_fd g /\ g_mode (fst r) = g_mode g
                         /\ s_ain (g_strm (fst r)) = s_ain (g_strm g)
                         /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ g_seek (fst r) = g_seek g
                         /\ g_skip (fst r) = g_skip g /\ s_src (g_strm (fst r)) = s_src (g_strm g)
                         /\ g_direct (fst r) = g_direct g
                         (* zlib 1.4 P1e: APPENDED, as gz_init_stmt (GzContracts r4) *)
                         /\ size_want (fst r))
                        /\ (snd r = -1 -> err_set (g_err (fst r)) /\ g_size (fst r) = 0)).

End ContractsE.
