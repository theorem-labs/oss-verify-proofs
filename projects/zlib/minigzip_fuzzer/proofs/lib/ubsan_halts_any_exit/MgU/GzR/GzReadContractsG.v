(** * GzR.GzReadContractsG — the machine contracts of the gz read side on a GZP of ANY content (HNE-3 R0, DRAFT;
                    , 2026-11-02; gzio row 1 at alloc_forced_cfg)

    [GzR.GzReadContracts]' statements with the empty-file assumptions taken out, for the walks of HNE-3:
    - the handle invariant is [er_rd] (       's [GzM.MReadG.er_gen], md5 f2c968a3, plus Z_ERRNO, which gz_load
      sets when read fails: [GzRead.gz_load_loop]'s [inr] arm) in place of [er_api]; [api_okG] is
      [GzContracts.api_ok] with it;
    - the fd reads a file the state holds ([rd_file], a section variable: W8 (b)'s [MReadG.rd_file] at the
      instance) in place of [rd_eof];
    - gz_look is called at [how = LOOK]; gz_look and gz_fetch may fill [out], so [same_posG] drops [x.have];
    - [MgU.GzR.GzReadContracts.gz_read0_stmt] (nothing copied with [x.have = 0]) is false on a nonempty file and has no
      counterpart: gzgetc's call is [gz_read_stmt] with its own frame cell as the caller's buffer.
    These are new statements beside the empty-file ones, which (gzio's and W5's) stay as they are with their
    proofs. A caller holding the empty-file premises has these ones' ([er_api_rd], [api_okG_of]); the converse
    does not hold (the post gives [er_rd], not [er_api]). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzClose GzRel GzContracts.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section ErG.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).

(** A read handle's invariant on any file (       's [er_gen] f2c968a3, with Z_ERRNO in the error set; the byte
    range of [in] (        08:29Z, TL 08:30Z); a Z_BUF_ERROR handle is at the end of its input (pc-inflate 09:07Z item
    4: gz_decomp's "unexpected end of file" is the only Z_BUF_ERROR gz_error, at eof with avail_in = 0)). *)
Definition er_rd (g : G) : Prop :=
  g_mode g = GZ_READ ->
  (g_how g = LOOK \/ g_how g = COPY \/ g_how g = GZIP)
  (* 1.4 (S1's ASK 10 / ASK 12; lead 12:46Z and 13:10Z RULED, 2026-11-12): 1.3.1's COPY arm stored direct = 1; 1.4's
     keeps direct as gz_open set it, so COPY can be reached at direct 0 (a member, trailing garbage, gzclearerr,
     more bytes).  The arm runs on the handle gz_avail returns, whose contract says nothing of direct, so the clause
     claims no more than clause 4 does (form T).  It was [g_how g = COPY -> g_direct g = 1] at 1.3.1. *)
  /\ (g_how g = COPY -> g_direct g = -1 \/ g_direct g = 0 \/ g_direct g = 1)
  /\ (g_how g = GZIP -> g_direct g = 0 /\ exists i, s_z (g_strm g) = ZInf i)
  (* 1.4, in place (TL 06:15Z s2,        's draft for               ): a 'G' handle has direct -1 while at LOOK; the
     two clauses above confine -1 to LOOK *)
  /\ (g_direct g = -1 \/ g_direct g = 0 \/ g_direct g = 1)
  /\ (g_eof g = 0 \/ g_eof g = 1)
  /\ (g_size g = 0 -> s_ain (g_strm g) = 0 /\ g_how g = LOOK)
  /\ (s_ain (g_strm g) <> 0 ->
      exists off, s_src (g_strm g) = SrcIn off /\ 0 <= off /\ off + s_ain (g_strm g) <= g_size g)
  /\ (x_have (g_x g) <> 0 -> 0 <= x_next (g_x g) /\ x_next (g_x g) + x_have (g_x g) <= 2 * g_size g)
  /\ (g_size g = 0 \/ g_size g = g_want g) /\ 0 < g_want g < 2 ^ 30 /\ 0 <= g_fd g
  /\ (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR \/ g_err g = Z_MEM_ERROR \/ g_err g = Z_DATA_ERROR
      \/ g_err g = Z_STREAM_ERROR \/ g_err g = Z_ERRNO)
  /\ (g_size g = 0 -> s_z (g_strm g) = ZNone)
  /\ (g_size g <> 0 -> exists i, s_z (g_strm g) = ZInf i)
  /\ msg_ok g
  /\ Forall (fun c => 0 <= c < 256) (b_data (g_out g))
  /\ Forall (fun c => 0 <= c < 256) (b_data (g_in g))
  /\ (g_err g = Z_BUF_ERROR -> g_eof g = 1 /\ s_ain (g_strm g) = 0 /\ g_how g = GZIP)
  (* 1.4 (       's ask; TL 14:01Z s3 YES,                co-signs by md5): [junk] is -1 at open / rewind, 0 after a
     header or inflated output, 1 for a later member (gz_look's 'G' and second-gz_avail arms test it) *)
  /\ (g_junk g = -1 \/ g_junk g = 0 \/ g_junk g = 1)
  (* 1.4 (R), APPENDED (s2's ASK 5; lead 11:03Z YES, 2026-11-12; [GzContracts.er_api]'s slot 16 word for word): no
     stall on a read handle.  gzopen and gz_reset set again 0; on a read handle only gz_load sets it to 1, on a read
     that answers EAGAIN, and no read on a handle's fd answers EAGAIN (read_spec's appended [r <> - EAGAIN]); every
     other call keeps it (gz_error keeps again). *)
  /\ g_again g = 0.

(** Every handle [er_api] admits, [er_rd] admits (with [gz_ok]'s [0 <= x.next] and [in]'s bytes in range). *)
Lemma er_api_rd : forall g, er_api g -> gz_ok g -> Forall (fun c => 0 <= c < 256) (b_data (g_in g)) -> er_rd g.
Proof.
  intros g H Hok Hin M. pose proof Hok as (_ & [Hn0 _] & _).
  destruct (H M) as (HL & HD & HA & HE & HX & HS & HW & HF & HR & HZ0 & HZ1 & HM & HO & HJ & HB).
  (* 1.4: how is LOOK, or GZIP with direct 0 and buffers (slots 1 and 11); direct -1 / 0 / 1 (slot 2); the
     Z_BUF_ERROR clause from slots 15 and 3 *)
  assert (HD1 : g_how g = COPY -> g_direct g = -1 \/ g_direct g = 0 \/ g_direct g = 1).
  { intros _. exact HD. }
  split; [destruct HL as [L|(L & _)]; [left; exact L| right; right; exact L]|].
  split; [exact HD1|].
  split; [intros E; destruct HL as [L|(_ & D0 & Sz)]; [rewrite L in E; discriminate E|];
          split; [exact D0| exact (HZ1 Sz)]|].
  split; [exact HD|].
  split; [exact HE|].
  split; [intros S0; split; [exact HA|]; destruct HL as [L|(_ & _ & Sz)]; [exact L| contradiction]|].
  split; [intros N; contradiction|].
  split; [intros N; specialize (HX N); split; lia|].
  split; [exact HS|]. split; [exact HW|]. split; [exact HF|].
  split; [destruct HR as [R|[R|[R|R]]];
          [left| right; right; left| right; right; right; left| right; left]; exact R|].
  split; [exact HZ0|]. split; [exact HZ1|]. split; [exact HM|]. split; [exact HO|]. split; [exact Hin|].
  split; [intros E; destruct (proj1 HB E) as [E1 E2]; split; [exact E1|]; split; [exact HA| exact E2]|].
  split; [destruct HJ as [J|J]; [left| right; left]; exact J|].
  exact (proj2 HB).
Qed.

Definition gz_erG (f : option G) : Prop := forall g, f = Some g -> er_rd g.

(** [GzContracts.api_ok] with [er_rd] for [er_api]. *)
Definition api_okG (f : option G) : Prop := forall g, f = Some g -> src_ok g /\ wr_api g /\ er_rd g.

Lemma api_okG_of : forall f : option G, api_ok f -> (forall g, f = Some g -> gz_ok g) ->
  (forall g, f = Some g -> Forall (fun c => 0 <= c < 256) (b_data (g_in g))) -> api_okG f.
Proof.
  intros f H K Ki g E. destruct (H g E) as (S & W & R). split; [exact S|]. split; [exact W|].
  exact (er_api_rd g R (K g E) (Ki g E)).
Qed.

Lemma api_okG_er : forall f : option G, api_okG f -> gz_erG f.
Proof. intros f H g E. exact (proj2 (proj2 (H g E))). Qed.

(** The position, the pending seek, the skip and the fd are [g]'s ([gz_used] is); [x.have] may change. *)
Definition same_posG (g g' : G) : Prop :=
  x_pos (g_x g') = x_pos (g_x g) /\ g_seek g' = g_seek g /\ g_skip g' = g_skip g /\ g_fd g' = g_fd g.

Lemma same_posG_used : forall g g' : G, same_posG g g' -> gz_used g' = gz_used g.
Proof. intros g g' (E1 & E2 & E3 & _). unfold gz_used. rewrite E1, E2, E3. reflexivity. Qed.

(** A gz_avail / gz_look / gz_fetch result: 0 with the buffers allocated, or -1 with a fatal error. *)
Definition look_resG (r : G * Z) : Prop :=
  (snd r = 0 -> g_size (fst r) <> 0) /\ (snd r = -1 -> g_err (fst r) <> Z_OK /\ g_err (fst r) <> Z_BUF_ERROR).

(** What a loop of rounds (gz_fetch's) needs of a round that returns 0 (        11:18Z / 11:20Z / 12:13Z,
    11:27Z): from err Z_OK or Z_BUF_ERROR, err stays there ([err_keep]); gz_avail leaves nothing to read only at the
    end of the file, x.have as it was ([avail_stop]); gz_look leaves how at LOOK only at the end of the input
    ([look_stop]: gz_avail found nothing, or the trailing-garbage arm), and leaves how at GZIP with nothing in [out]
    ([look_gzip]: only its raw-copy arm sets x.have, and that arm sets how to COPY). *)
Definition err_keep (g g' : G) (rc : Z) : Prop :=
  (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> rc = 0 -> g_err g' = Z_OK \/ g_err g' = Z_BUF_ERROR.
(** [err_keep] for gz_decomp (        13:01Z (e)): its Z_BUF_ERROR arm's gz_error may fail to allocate the message
    and leave Z_MEM_ERROR, but only at the end of the input. *)
Definition err_keep' (g g' : G) (rc : Z) : Prop :=
  (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> rc = 0 ->
  g_err g' = Z_OK \/ g_err g' = Z_BUF_ERROR \/ (g_eof g' = 1 /\ s_ain (g_strm g') = 0).
Definition avail_stop (g g' : G) (rc : Z) : Prop :=
  rc = 0 -> x_have (g_x g') = x_have (g_x g) /\ (s_ain (g_strm g') = 0 -> g_eof g' = 1).
Definition look_stop (g' : G) (rc : Z) : Prop :=
  rc = 0 -> g_how g' = LOOK -> x_have (g_x g') = 0 /\ g_eof g' = 1 /\ s_ain (g_strm g') = 0.
Definition look_gzip (g' : G) (rc : Z) : Prop := rc = 0 -> g_how g' = GZIP -> x_have (g_x g') = 0.
(** gz_avail leaves [out], next_out / avail_out and how alone (        12:59Z / 14:11Z (d): gz_decomp's loop calls
    inflate with the same next_out / avail_out after it, and its Z_BUF_ERROR arm needs how = GZIP). *)
Definition avail_keep (g g' : G) : Prop :=
  g_out g' = g_out g /\ s_nout (g_strm g') = s_nout (g_strm g) /\ s_aout (g_strm g') = s_aout (g_strm g)
  /\ g_how g' = g_how g.
(** At the end of the file gz_avail reads nothing (               15:5xZ, for [gz_decomp_stmt2AGe]: gz_decomp's
    "unexpected end of file" arm at entry). *)
Definition avail_eof (g g' : G) : Prop :=
  g_eof g = 1 -> g_eof g' = 1 /\ s_ain (g_strm g') = s_ain (g_strm g).

End ErG.

Section ReadContractsG.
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
(** The file behind [fd] is one the state holds (any content). *)
Variable rd_file : St -> Z -> Prop.

Local Notation gzc := (gz_contract segs pc_of stack_of dblocks iblocks env frame).
Local Notation atf := (at_file segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation gzh := (gzf segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rfile := (res_file segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rsame := (res_same segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** A cell of a frame pushed below an [env]'s stack pointer is the caller's own memory for a call at the lower stack
    pointer (          15:23Z, R8: gzgetc hands a cell of its own frame to gz_read). The instances' clients hold it
    by their first disjunct ([MgU.GzInst.GzEnv.gclient]: [sp <= A /\ A + n <= cl_B c], with [sp <= cl_B c] from
    [genv]; [GzAInst.GzEnvA.gclientA] the same at USTACK_TOP). Separate from [GzEnvLaws.client_laws], so that its
    users are unaffected. *)
Definition law_client_below : Prop :=
  forall c s m O sp tp lo (sp' : word) E n,
  env c s m O sp tp lo -> bv_unsigned sp' <= E -> E + n <= bv_unsigned sp -> client c s sp' E n.

(** [law_client_below] with the pushed frame at or above the env's low bound (               18:5xZ): gzio's W clients
    ([MgU.GzInst.GzEnvW.gclientW], [GzAInst.GzEnvAW.gclientAW]) also ask a client range to miss the locale / TLS cells,
    which lie below [lo]; with no lower bound on [sp'] the range could reach them, so [law_client_below] does not hold
    there.  Callers take this form ([lo <= sp'] is the pushed frame's stack bound). *)
Definition law_client_belowL : Prop :=
  forall c s m O sp tp lo (sp' : word) E n,
  env c s m O sp tp lo -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= E -> E + n <= bv_unsigned sp ->
  client c s sp' E n.

(** A client range never meets the callee's stack [lo, sp) (        19:09Z, G3 (a)): at every instance a client range
    is at or above sp, or one of the caller's heap blocks / statics / fake frames, all below [lo]. *)
Definition law_client_off_stack : Prop :=
  forall c s m O sp tp lo E n,
  env c s m O sp tp lo -> client c s sp E n -> bv_unsigned sp <= E \/ E + n <= lo.

(** A read handle's fd reads a held file. *)
Definition rd_okG (f : option G) (s : St) : Prop :=
  forall g, f = Some g -> g_mode g = GZ_READ -> rd_file s (g_fd g).

(** The handle after the call: at [file] if it survives, the invariant, its fd still on a held file. *)
Definition rd_afterG (file : Z) (f' : option G) (s' : St) (m' : mem) : Prop :=
  match f' with Some _ => gzh s' m' file f' | None => True end /\ gz_erG f' /\ rd_okG f' s'.

(** [GzContracts.res_api] with [api_okG]. *)
Definition rapiG (f : option G) (k file : Z) (r : option G * Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  rfile file r s' m' a0' /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ gz_step f (fst r) k /\ api_okG (fst r).

(** The caller's buffer [Bf] of [n] bytes, as [MgU.GzR.GzReadContracts.rd_buf]. *)
Definition rd_bufG (c : Cl) (s : St) (m : mem) (sp : word) (Bf n : Z) : Prop :=
  0 < Bf /\ Bf + n < 2 ^ 63 /\ client c s sp Bf n
  /\ exists bs : list byte, Z.of_nat (length bs) = n /\ u8arr segs m Bf bs.

Definition rd_arrG (m : mem) (Bf n : Z) : Prop :=
  exists bs : list byte, Z.of_nat (length bs) = n /\ u8arr segs m Bf bs.

(* ------------------------------------------------------------------------- *)
(* The API                                                                   *)
(* ------------------------------------------------------------------------- *)

Definition gzread_stmtG : Prop :=
  forall (f : option G) (file Bf len : Z),
  0 <= len < 2 ^ 31 -> api_okG f -> gz_room f len ->
  gzc FGzread f (gzread gops gfuel f len) [(Bf, Bf + len)] (fun r => fst (fst r))
    (fun c s m sp a0 a1 a2 _ _ _ _ _ => atf f file s m a0 /\ a1 = wz Bf /\ a2 = wz len /\ rd_bufG c s m sp Bf len
                                        /\ rd_okG f s)
    (fun r s' m' a0' => rapiG f len file (fst r) s' m' a0' /\ rd_okG (fst (fst r)) s'
                        /\ bytes_at segs m' Bf (gz_bytes (snd r)) /\ rd_arrG m' Bf len).

Definition gzfread_stmtG : Prop :=
  forall (f : option G) (file Bf size nitems : Z),
  0 <= size < 2 ^ 31 -> 0 <= nitems < 2 ^ 31 -> size * nitems < 2 ^ 31 -> api_okG f -> gz_room f (size * nitems) ->
  gzc FGzfread f (gzfread gops gfuel size nitems f) [(Bf, Bf + size * nitems)] (fun r => fst (fst r))
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ => a0 = wz Bf /\ a1 = wz size /\ a2 = wz nitems /\ atf f file s m a3
                                         /\ rd_bufG c s m sp Bf (size * nitems) /\ rd_okG f s)
    (fun r s' m' a0' => rapiG f (size * nitems) file (fst r) s' m' a0' /\ rd_okG (fst (fst r)) s'
                        /\ bytes_at segs m' Bf (gz_bytes (snd r)) /\ rd_arrG m' Bf (size * nitems)).

Definition gzgetc_at_stmtG (fn : gz_fn) : Prop :=
  forall (f : option G) (file : Z),
  api_okG f -> gz_room f 1 ->
  gzc fn f (gzgetc gops gfuel f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ => atf f file s m a0 /\ rd_okG f s)
    (fun r s' m' a0' => rapiG f 1 file r s' m' a0' /\ rd_okG (fst r) s').

Definition gzgetc_stmtG : Prop := gzgetc_at_stmtG FGzgetc.
Definition gzgetc__stmtG : Prop := gzgetc_at_stmtG FGzgetc_.

Definition gzungetc_stmtG : Prop :=
  forall (f : option G) (file c : Z),
  in_int c -> api_okG f -> gz_room f 0 -> (forall g, f = Some g -> - POS_MAX < x_pos (g_x g)) ->
  gzc FGzungetc f (gzungetc gops gfuel c f) [] fst
    (fun _ s m _ a0 a1 _ _ _ _ _ _ => a0 = gzw c /\ atf f file s m a1 /\ rd_okG f s)
    (fun r s' m' a0' => rapiG f 0 file r s' m' a0' /\ rd_okG (fst r) s').

Definition gzgets_stmtG : Prop :=
  forall (f : option G) (file Bf len : Z),
  in_int len -> api_okG f -> gz_room f (Z.max len 0) ->
  gzc FGzgets f (gzgets gops gfuel f len) [(Bf, Bf + Z.max len 0)] fst
    (fun c s m sp a0 a1 a2 _ _ _ _ _ => atf f file s m a0 /\ a1 = wz Bf /\ a2 = gzw len
                                        /\ rd_bufG c s m sp Bf (Z.max len 0) /\ rd_okG f s)
    (fun r s' m' a0' => match fst r with Some _ => gzh s' m' file (fst r) | None => True end
                        /\ gz_step f (fst r) (Z.max len 0) /\ api_okG (fst r) /\ rd_okG (fst r) s'
                        /\ match snd r with
                           | None => a0' = wz 0
                           | Some bs => a0' = wz Bf /\ bytes_at segs m' Bf (gz_bytes (bs ++ [0]))
                           end
                        /\ rd_arrG m' Bf (Z.max len 0)).

Definition gzdirect_stmtG : Prop :=
  forall (f : option G) (file : Z),
  api_okG f ->
  gzc FGzdirect f (gzdirect gops gfuel f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ => atf f file s m a0 /\ rd_okG f s)
    (fun r s' m' a0' => rapiG f 0 file r s' m' a0' /\ rd_okG (fst r) s').

(**     (        15:22Z item 2): gzoffset, gzeof, gzerror and gzclearerr, each [GzContracts]' text word for word with
    [api_okG] for [api_ok]. *)
Definition gzoffset_stmtG : Prop :=
  forall (f : option G) (file : Z),
  api_okG f ->
  gzc FGzoffset f (gzoffset gops f) [] (fun _ => f)
    (fun _ s m _ a0 _ _ _ _ _ _ _ => atf f file s m a0)
    (rsame f file).

Definition gzeof_stmtG : Prop :=
  forall (f : option G) (file : Z),
  api_okG f ->
  gzc FGzeof f (gret gops (gzeof f)) [] (fun _ => f)
    (fun _ s m _ a0 _ _ _ _ _ _ _ => atf f file s m a0)
    (rsame f file).

Definition gzerror_stmtG : Prop :=
  forall (f : option G) (file E : Z),
  api_okG f ->
  gzc FGzerror f (gret gops (gzerror f)) (if E =? 0 then [] else [(E, E + 4)]) (fun _ => f)
    (fun c s m sp a0 a1 _ _ _ _ _ _ => atf f file s m a0 /\ a1 = wz E
                               /\ (E <> 0 -> client c s sp E 4 /\ exists v, rw_cells segs m E [C4 v]))
    (fun r s' m' a0' =>
       gzh s' m' file f
       /\ match snd r with
          | Some e => E <> 0 -> rw_cells segs m' E [C4 (gzw e)]
          | None => E <> 0 -> exists v, rw_cells segs m' E [C4 v]
          end
       /\ match fst r with
          | None => a0' = wz 0
          | Some bs => exists P, a0' = wz P /\ bytes_at segs m' P (gz_bytes (bs ++ [0]))
          end).

Definition gzclearerr_stmtG : Prop :=
  forall (f : option G) (file : Z),
  api_okG f ->
  gzc FGzclearerr f (gzclearerr gops f) [] (fun r => r)
    (fun _ s m _ a0 _ _ _ _ _ _ _ => atf f file s m a0)
    (fun r s' m' _ => gzh s' m' file r /\ gz_step f r 0 /\ api_okG r).

Definition gzclose_r_stmtG : Prop :=
  forall (f : option G) (file : Z),
  api_okG f ->
  gzc FGzclose_r f (gzclose_r gops f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ => atf f file s m a0 /\ rd_okG f s)
    (fun r s' m' a0' => a0' = gzw (snd r) /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ rd_afterG file (fst r) s' m'
                        /\ (forall g, f = Some g -> g_mode g = GZ_READ -> fst r = None)).

Definition c4G_ok : Prop :=
  gzread_stmtG /\ gzfread_stmtG /\ gzgetc_stmtG /\ gzgetc__stmtG /\ gzungetc_stmtG /\ gzgets_stmtG
  /\ gzdirect_stmtG /\ gzclose_r_stmtG.

(* ------------------------------------------------------------------------- *)
(* The internal functions                                                    *)
(* ------------------------------------------------------------------------- *)

Definition rd_liveG (g : G) (file : Z) (s : St) (m : mem) (a0 : word) : Prop :=
  atf (Some g) file s m a0 /\ g_mode g = GZ_READ /\ gz_erG (Some g) /\ rd_okG (Some g) s.

Definition rd_resG (file : Z) (r : G * Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  a0' = gzw (snd r) /\ (snd r = 0 \/ snd r = -1) /\ g_mode (fst r) = GZ_READ
  /\ rd_afterG file (Some (fst r)) s' m'.

Definition rd_posG (g : G) (file : Z) (r : G * Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  rd_resG file r s' m' a0' /\ same_posG g (fst r) /\ look_resG r.

(** gz_avail(state), called once the buffers exist. *)
Definition gz_avail_stmtG : Prop :=
  forall (g : G) (file : Z),
  g_size g <> 0 ->
  gzc FGz_avail (Some g) (gz_avail gops gfuel g) [] (fun r => Some (fst r))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rd_liveG g file s m a0)
    (* gz_avail leaves the stream state alone (        10:47Z: gz_look's window premise needs it) *)
    (fun r s' m' a0' => rd_posG g file r s' m' a0' /\ s_z (g_strm (fst r)) = s_z (g_strm g)
                        /\ err_keep g (fst r) (snd r) /\ avail_stop g (fst r) (snd r)).

(** The z_stream's next_out and avail_out words. *)
Definition zs_out_cells (no ao : Z) : list cell := [C8 (wz no); C4 (wz ao)].

(** gz_avail as gz_decomp calls it (        12:59Z / 14:11Z (d)): gz_decomp has set next_out / avail_out, and gz_avail
    writes neither, nor [out], s_nout, s_aout or how. [gz_avail_stmtG] with those two words in the pre and kept in
    the post, plus [avail_keep]. *)
Definition gz_avail_stmtGd : Prop :=
  forall (g : G) (file no ao : Z),
  g_size g <> 0 ->
  gzc FGz_avail (Some g) (gz_avail gops gfuel g) [] (fun r => Some (fst r))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rd_liveG g file s m a0
                                     /\ rw_cells segs m (file + GZ_OFF_STRM + 24) (zs_out_cells no ao))
    (fun r s' m' a0' => rd_posG g file r s' m' a0' /\ s_z (g_strm (fst r)) = s_z (g_strm g)
                        /\ err_keep g (fst r) (snd r) /\ avail_stop g (fst r) (snd r) /\ avail_keep g (fst r)
                        /\ rw_cells segs m' (file + GZ_OFF_STRM + 24) (zs_out_cells no ao)).

(** gz_look(state), called with [how = LOOK] and [x.have = 0]. *)
Definition gz_look_stmtG : Prop :=
  forall (g : G) (file : Z),
  g_how g = LOOK -> x_have (g_x g) = 0 ->
  gzc FGz_look (Some g) (gz_look gops gfuel g) [] (fun r => Some (fst r))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rd_liveG g file s m a0) (rd_posG g file).

(** gz_fetch(state), called with [x.have = 0]. *)
Definition gz_fetch_stmtG : Prop :=
  forall (g : G) (file : Z),
  x_have (g_x g) = 0 ->
  gzc FGz_fetch (Some g) (gz_fetch gops gfuel g) [] (fun r => Some (fst r))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rd_liveG g file s m a0) (rd_posG g file).

(** gz_decomp(state), called at [how = GZIP] with next_out / avail_out set by the caller (C sets them before each
    call; [GzRel.gz_fields] pins them only for a compressing write): the window of [avail_out] >= 1 bytes at [Bo]
    is [out] at [next_out] ([user = false]: gz_fetch's call; what it writes is the handle's [out] after) or the
    caller's buffer ([user = true]: gz_read's direct branch; the bytes produced are at [Bo] after). *)
Definition gz_decomp_stmtG : Prop :=
  forall (g : G) (file Bo : Z) (user : bool),
  g_how g = GZIP -> 0 < s_aout (g_strm g) < 2 ^ 31 ->
  gzc FGz_decomp (Some g) (gz_decomp gops gfuel g user)
    (if user then [(Bo, Bo + s_aout (g_strm g))] else []) (fun r => Some (fst (fst r)))
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       rd_liveG g file s m a0
       /\ rw_cells segs m (file + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz (s_aout (g_strm g)))]
       /\ (user = false -> exists p, b_ptr (g_out g) = Some p /\ Bo = addr p + s_nout (g_strm g)
                                     /\ 0 <= s_nout (g_strm g) /\ s_nout (g_strm g) + s_aout (g_strm g) <= 2 * g_size g)
       /\ (user = true -> rd_bufG c s m sp Bo (s_aout (g_strm g))))
    (fun r s' m' a0' =>
       a0' = gzw (snd r) /\ (snd r = 0 \/ snd r = -1) /\ g_mode (fst (fst r)) = GZ_READ
       /\ (user = false -> rd_afterG file (Some (fst (fst r))) s' m')
       (* user = true (        12:51Z (c), option (i)): C leaves x.next in the caller's buffer, which the relation's
          x.next line cannot hold while x.have <> 0; gz_read stores x.have = 0 right after, and then it holds. So:
          the x.have word, and the relation for x.have = 0 on any memory that differs from m' only there. *)
       /\ (user = true -> bytes_at segs m' file (le4 (wz (x_have (g_x (fst (fst r))))))
                          /\ forall m'' : mem,
                             (forall a : word, bv_unsigned a < file \/ file + 4 <= bv_unsigned a -> m'' a = m' a) ->
                             bytes_at segs m'' file (le4 (wz 0)) ->
                             rd_afterG file (Some (set_have 0 (fst (fst r)))) s' m'')
       /\ same_posG g (fst (fst r))
       /\ (user = true -> bytes_at segs m' Bo (gz_bytes (snd (fst r))) /\ rd_arrG m' Bo (s_aout (g_strm g)))
       (* gz_fetch passes the result on (        09:56Z) *)
       /\ look_resG (fst (fst r), snd r)
       (* the bytes delivered to the caller's buffer, as x.have counts them (        11:32Z) *)
       /\ (user = true -> snd r = 0 -> x_have (g_x (fst (fst r))) = zlen (snd (fst r))
                                      /\ zlen (snd (fst r)) <= s_aout (g_strm g))).

(** [gz_decomp_stmtG] for gz_read's direct arm (        15:39Z / 15:41Z; a NEW form, so R4's proofs over
    [gz_decomp_stmtG] stay green, TL 15:43Z): the x.have word WRITABLE ([rw_cells], for gz_read's store of 0; it
    gives the old [bytes_at] by [rw_cells_bytes_at]), and at -1 the relation as is (C leaves x.have / x.next
    alone there, and gz_read returns at once). Otherwise [gz_decomp_stmtG]'s text word for word. *)
Definition gz_decomp_stmtGr : Prop :=
  forall (g : G) (file Bo : Z) (user : bool),
  g_how g = GZIP -> 0 < s_aout (g_strm g) < 2 ^ 31 ->
  gzc FGz_decomp (Some g) (gz_decomp gops gfuel g user)
    (if user then [(Bo, Bo + s_aout (g_strm g))] else []) (fun r => Some (fst (fst r)))
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       rd_liveG g file s m a0
       /\ rw_cells segs m (file + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz (s_aout (g_strm g)))]
       /\ (user = false -> exists p, b_ptr (g_out g) = Some p /\ Bo = addr p + s_nout (g_strm g)
                                     /\ 0 <= s_nout (g_strm g) /\ s_nout (g_strm g) + s_aout (g_strm g) <= 2 * g_size g)
       /\ (user = true -> rd_bufG c s m sp Bo (s_aout (g_strm g))))
    (fun r s' m' a0' =>
       a0' = gzw (snd r) /\ (snd r = 0 \/ snd r = -1) /\ g_mode (fst (fst r)) = GZ_READ
       /\ (user = false -> rd_afterG file (Some (fst (fst r))) s' m')
       /\ (user = true -> rw_cells segs m' file [C4 (wz (x_have (g_x (fst (fst r)))))]
                          /\ forall m'' : mem,
                             (forall a : word, bv_unsigned a < file \/ file + 4 <= bv_unsigned a -> m'' a = m' a) ->
                             bytes_at segs m'' file (le4 (wz 0)) ->
                             rd_afterG file (Some (set_have 0 (fst (fst r)))) s' m'')
       /\ same_posG g (fst (fst r))
       /\ (user = true -> bytes_at segs m' Bo (gz_bytes (snd (fst r))) /\ rd_arrG m' Bo (s_aout (g_strm g)))
       /\ look_resG (fst (fst r), snd r)
       /\ (user = true -> snd r = 0 -> x_have (g_x (fst (fst r))) = zlen (snd (fst r))
                                      /\ zlen (snd (fst r)) <= s_aout (g_strm g))
       /\ (user = true -> snd r = -1 -> rd_afterG file (Some (fst (fst r))) s' m')).

(** gz_read(state, buf, len), [len] below 2^31: the bytes at [buf], their number in a0. *)
Definition gz_read_stmtG : Prop :=
  forall (g : G) (file Bf len : Z),
  0 <= len < 2 ^ 31 -> gz_room (Some g) len ->
  gzc FGz_read (Some g) (gz_read gops gfuel g len) [(Bf, Bf + len)] (fun r => Some (fst r))
    (fun c s m sp a0 a1 a2 _ _ _ _ _ => rd_liveG g file s m a0 /\ a1 = wz Bf /\ a2 = wz len /\ rd_bufG c s m sp Bf len)
    (fun r s' m' a0' => a0' = wz (zlen (snd r)) /\ rd_afterG file (Some (fst r)) s' m'
                        /\ bytes_at segs m' Bf (gz_bytes (snd r))
                        /\ g_mode (fst r) = GZ_READ /\ gz_used (fst r) <= gz_used g + len /\ zlen (snd r) <= len
                        /\ rd_arrG m' Bf len /\ g_fd (fst r) = g_fd g /\ x_pos (g_x g) <= x_pos (g_x (fst r))).

End ReadContractsG.

(* ------------------------------------------------------------------------- *)
(* The plain read forms with the caller's buffer outside the image (GN)      *)
(* ------------------------------------------------------------------------- *)

(**        's GzR/GzReadContractsGNr (R5), moved into R0 at    's assembly (       , 2026-11-03; TL 00:10Z item 1 (a)),
    word for word: gz_read's direct GZIP arm calls gz_decomp at user = true on a window of the caller's buffer, and
    plain gz_decomp takes that buffer outside the image (       's GzR/GzReadContractsGN [buf_offimg]), so plain
    gz_read / gzread / gzfread take [rd_offimgN Bf n] after the [gz_room] premise.  The old forms give the new ones
    ([*_stmtGN_of]). *)

Definition rd_offimgN (Bf n : Z) : Prop := Bf + n <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= Bf.

Section ReadContractsGNr.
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
Local Notation atf := (at_file segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rd_liveG := (MgU.GzR.GzReadContractsG.rd_liveG segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).
Local Notation rd_afterG := (MgU.GzR.GzReadContractsG.rd_afterG segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).
Local Notation rd_bufG := (MgU.GzR.GzReadContractsG.rd_bufG segs client).
Local Notation rd_arrG := (MgU.GzR.GzReadContractsG.rd_arrG segs).
Local Notation rd_okG := (MgU.GzR.GzReadContractsG.rd_okG rd_file).
Local Notation rapiG := (MgU.GzR.GzReadContractsG.rapiG segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

Definition gz_read_stmtGN : Prop :=
  forall (g : G) (file Bf len : Z),
  0 <= len < 2 ^ 31 -> gz_room (Some g) len -> rd_offimgN Bf len ->
  gzc FGz_read (Some g) (gz_read gops gfuel g len) [(Bf, Bf + len)] (fun r => Some (fst r))
    (fun c s m sp a0 a1 a2 _ _ _ _ _ => rd_liveG g file s m a0 /\ a1 = wz Bf /\ a2 = wz len /\ rd_bufG c s m sp Bf len)
    (fun r s' m' a0' => a0' = wz (zlen (snd r)) /\ rd_afterG file (Some (fst r)) s' m'
                        /\ bytes_at segs m' Bf (gz_bytes (snd r))
                        /\ g_mode (fst r) = GZ_READ /\ gz_used (fst r) <= gz_used g + len /\ zlen (snd r) <= len
                        /\ rd_arrG m' Bf len /\ g_fd (fst r) = g_fd g /\ x_pos (g_x g) <= x_pos (g_x (fst r))).

Definition gzread_stmtGN : Prop :=
  forall (f : option G) (file Bf len : Z),
  0 <= len < 2 ^ 31 -> api_okG f -> gz_room f len -> rd_offimgN Bf len ->
  gzc FGzread f (gzread gops gfuel f len) [(Bf, Bf + len)] (fun r => fst (fst r))
    (fun c s m sp a0 a1 a2 _ _ _ _ _ => atf f file s m a0 /\ a1 = wz Bf /\ a2 = wz len /\ rd_bufG c s m sp Bf len
                                        /\ rd_okG f s)
    (fun r s' m' a0' => rapiG f len file (fst r) s' m' a0' /\ rd_okG (fst (fst r)) s'
                        /\ bytes_at segs m' Bf (gz_bytes (snd r)) /\ rd_arrG m' Bf len).

Definition gzfread_stmtGN : Prop :=
  forall (f : option G) (file Bf size nitems : Z),
  0 <= size < 2 ^ 31 -> 0 <= nitems < 2 ^ 31 -> size * nitems < 2 ^ 31 -> api_okG f -> gz_room f (size * nitems) ->
  rd_offimgN Bf (size * nitems) ->
  gzc FGzfread f (gzfread gops gfuel size nitems f) [(Bf, Bf + size * nitems)] (fun r => fst (fst r))
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ => a0 = wz Bf /\ a1 = wz size /\ a2 = wz nitems /\ atf f file s m a3
                                         /\ rd_bufG c s m sp Bf (size * nitems) /\ rd_okG f s)
    (fun r s' m' a0' => rapiG f (size * nitems) file (fst r) s' m' a0' /\ rd_okG (fst (fst r)) s'
                        /\ bytes_at segs m' Bf (gz_bytes (snd r)) /\ rd_arrG m' Bf (size * nitems)).

(** The old forms give the new ones (the premise is extra). *)
Lemma gz_read_stmtGN_of :
  gz_read_stmtG segs gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client
    rd_file -> gz_read_stmtGN.
Proof. intros H g file Bf len E1 E2 _. exact (H g file Bf len E1 E2). Qed.

Lemma gzread_stmtGN_of :
  gzread_stmtG segs gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client
    rd_file -> gzread_stmtGN.
Proof. intros H f file Bf len E1 E2 E3 _. exact (H f file Bf len E1 E2 E3). Qed.

Lemma gzfread_stmtGN_of :
  gzfread_stmtG segs gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client
    rd_file -> gzfread_stmtGN.
Proof. intros H f file Bf size nitems E1 E2 E3 E4 E5 _. exact (H f file Bf size nitems E1 E2 E3 E4 E5). Qed.

End ReadContractsGNr.
