(** * MgEq.MgCanon — S3: minigzip_fuzzer's canonical trace function (       , 2026-11-03; TL 19:53Z item 3,        's
      S1 MgEqStmt e3007285, plan                        )

    gzio's GzEq/GzCanon in minigzip's form, over S2's reference call ([MgRef.mg_ref_call]):
    - the driver is gzio's (usage; cannot open; read error; the input bound; the two header checks), except that
      minigzip's link wraps the driver's own open too (       's MgH/MgMainModel): it opens [seal argv[1]], and the
      message still names argv[1].  That open is a refusable node (MgRefuse's [fs_refusable_c] at NOpen), so on
      that path it reads the word's FIRST letter ([Some _] = refused: "cannot open"); on this model the
      name resolves from the working folder, and an unrefused open takes MgRefuse's principal answer
      ([open_class_mg]: a file's bytes, a folder, /dev/null, /dev/urandom, or no descriptor);
    - then 1-4 calls of the patched LLVMFuzzerTestOneInput (cfg & 3, plus 1), each from where the last one left the
      fd table, the file system and the word.  A call's own writes (stderr: perror, error(), "can't gzopen") are its
      log; the adapter's line per call ("0\n" / "-1\n") goes to stdout: the first line reaches fd 1 at once (the
      first stdout write asks TIOCGWINSZ, lps answers no tty, musl writes and turns to full buffering), lines 2..n as
      one chunk at the exit (       's                      , TL 21:25Z item 4);
    - the exit code: 0, or 78 when a call returned anything but 0 or -1, or 0 when bit 15 of the config word asks for
      the allocation count (the plain top counts none); the file system in the exit event is the last call's.
    [ctrace_of] is S1's [ctrace_of]; it is [None] only where a call of the reference is ([ctrace_of_None]).  NEW. *)

From Stdlib Require Import ZArith List Lia Bool String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Nodes RelSpecF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes GzioHarness MuslSealMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgRef.
Import ListNotations.
Open Scope Z_scope.

(** The driver's messages (gzio's GzCanon, word for word). *)
Definition msg_usage (argv0 : list Z) : list Z := str "usage: " ++ argv0 ++ str " INPUT" ++ [10].
Definition msg_cannot_open (path : list Z) : list Z := str "cli: cannot open " ++ path ++ [10].
Definition msg_read_error (path : list Z) : list Z := str "cli: read error on " ++ path ++ [10].
Definition msg_too_big : list Z := str "cli: input >= 67108864 bytes, refused" ++ [10].
Definition msg_short_hdr : list Z := str "cli: input shorter than header" ++ [10].
Definition msg_cfg_overrun : list Z := str "cli: config_len overruns input" ++ [10].

(** The input file's header: the config word, its length field, the calls, the payload (gzio's GzCanon). *)
Definition cfg_word (data : list Z) : Z := znth data 0 + znth data 1 * 256.
Definition cfg_len (data : list Z) : Z := Z.land (cfg_word data) 0x7fff.
Definition cfg_calls (data : list Z) : nat :=
  let cfg := if 0 <? cfg_len data then znth data 2 else 0 in
  Z.to_nat (Z.land cfg 3 + 1).
Definition payload_of (data : list Z) : list Z := skipn (Z.to_nat (6 + cfg_len data)) data.

Definition bad_of (rcs : list Z) : bool := existsb (fun r => negb ((r =? 0) || (r =? -1))) rcs.
Definition exit_of (data rcs : list Z) : Z :=
  if Z.testbit (cfg_word data) 15 then 0 else if bad_of rcs then 78 else 0.

(** lps's three standard channels: the fd table when the harness starts (the driver closed its input). *)
Definition fds_std : list (word * FdEntry) :=
  [ (Z_to_bv 64 0, FdChannel (Z_to_bv 64 0));
    (Z_to_bv 64 1, FdChannel (Z_to_bv 64 1));
    (Z_to_bv 64 2, FdChannel (Z_to_bv 64 2)) ].

(** What the driver's open of [seal argv[1]] finds: no descriptor ("cannot open"), a folder (its read answers
    EISDIR: "read error"), a file's bytes (/dev/null's: none), or /dev/urandom ([OMBig]: its reads never end, so
    the input reaches the bound).  On the model of [fs_lookup] alone this was [OMFail | OMDir | OMFile]. *)
Inductive oclassM : Type := OMFail | OMDir | OMFile (data : list byte) | OMBig.

(** The driver's open: the read open of the sealed name ([Lib.Nodes.nstep] at NOpen), at the standard channels. *)
Definition drv_node (path : list Z) : node := NOpen (seal (map (Z_to_bv 8) path)).

(** The walk's resolution of the sealed name from [cwd] ([RelSpecF.ores_of] at word 0). *)
Definition drv_res (path : list Z) (cwd : Fs.path) (fs : Fs) : Fs.Resolved :=
  Fs.wr_res (Fs.resolve_res (oword_md 0) fs cwd (seal (map (Z_to_bv 8) path))).

(** What a descriptor on a resolved entry reads ([Decode.open_ent_dev]'s entries). *)
Definition res_class (fs : Fs) (r : Fs.Resolved) : oclassM :=
  match r with
  | Fs.RFound _ Fs.EDir => OMDir
  | Fs.RFound _ (Fs.EFile ino) => OMFile (fs_ino_data fs ino)
  | Fs.RFound _ (Fs.EDev Fs.DevNull) => OMFile []
  | Fs.RFound _ (Fs.EDev Fs.DevUrandom) => OMBig
  | _ => OMFail
  end.

(** The class of the open's PRINCIPAL answer (MgRefuse's [prin_c]): the resolved entry where the answer is a
    descriptor, else no descriptor. *)
Definition open_class_mg (path : list Z) (cwd : Fs.path) (fs : Fs) : oclassM :=
  match prin_c fds_std fs cwd (drv_node path) with
  | PrOk => res_class fs (drv_res path cwd fs)
  | _ => OMFail
  end.

(** The driver's open with the word: where the open is refusable (MgRefuse's [fs_refusable_c]; on #2049 the walk's
    -ENOMEM makes it so) it reads the first letter: [Some _] = refused ("cannot open"), else the principal answer. *)
Definition driver_open (path : list Z) (cwd : Fs.path) (fs : Fs) (w : rword) : oclassM * rword :=
  if fs_refusable_c fds_std fs cwd (drv_node path) then
    match w with
    | Some _ :: w' => (OMFail, w')
    | _ => (open_class_mg path cwd fs, tl w)
    end
  else (open_class_mg path cwd fs, w).

Section Canon.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

Local Notation call := (mg_ref_call strerror vsnprintf gfuel).

(** [n] calls in a row: their results, their writes in order, and where the last one leaves fds / fs / the word. *)
Fixpoint mg_calls (d : list Z) (n : nat) (fds : list (word * FdEntry)) (fs : Fs) (w : rword)
    : option (list Z * list (Z * list Z) * list (word * FdEntry) * Fs * rword) :=
  match n with
  | O => Some ([], [], fds, fs, w)
  | S n' =>
      match call d fds fs w with
      | Some (r, outs, fds1, fs1, w1) =>
          match mg_calls d n' fds1 fs1 w1 with
          | Some (rs, outs2, fds2, fs2, w2) => Some (r :: rs, outs ++ outs2, fds2, fs2, w2)
          | None => None
          end
      | None => None
      end
  end.

(** The first call's line reaches fd 1 at once (musl's first stdout write does the TIOCGWINSZ ioctl, then writes and
    switches to full buffering: Spec/Stdio's [stdout_emit_first_*]); lines 2..n reach it at the exit (       's
                          fix; TL 21:25Z item 4).  [cfg_calls] is at least 1, so the first call is split off; with
    one call the last chunk is [(1, [])], whose events are []. *)
Definition file_traceM (data : list Z) (fs : Fs) (w : rword) : option ctraceM :=
  let len := zlength data in
  if 67108864 <=? len then Some (mkCTM [(2, msg_too_big)] 2 fs)
  else if len <? 6 then Some (mkCTM [(2, msg_short_hdr)] 2 fs)
  else if len <? 6 + cfg_len data then Some (mkCTM [(2, msg_cfg_overrun)] 2 fs)
  else match call (payload_of data) fds_std fs w with
       | Some (r1, outs1, fds1, fs1, w1) =>
           match mg_calls (payload_of data) (Nat.pred (cfg_calls data)) fds1 fs1 w1 with
           | Some (rs, outs2, _, fs', _) =>
               Some (mkCTM (outs1 ++ [(1, dec_line r1)] ++ outs2 ++ [(1, concat (map dec_line rs))])
                           (exit_of data (r1 :: rs)) fs')
           | None => None
           end
       | None => None
       end.

(** S1's [ctrace_of]: argv, the working folder, file system, word. *)
Definition ctrace_of (argv : list (list Z)) (cwd : Fs.path) (fs : Fs) (w : rword) : option ctraceM :=
  if negb (Z.of_nat (length argv) =? 2) then Some (mkCTM [(2, msg_usage (nth 0 argv []))] 2 fs)
  else
    let path := nth 1 argv [] in
    match driver_open path cwd fs w with
    | (OMFail, _) => Some (mkCTM [(2, msg_cannot_open path)] 2 fs)
    | (OMDir, _) => Some (mkCTM [(2, msg_read_error path)] 2 fs)
    | (OMFile data, w1) => file_traceM (map bv_unsigned data) fs w1
    | (OMBig, _) => Some (mkCTM [(2, msg_too_big)] 2 fs)
    end.

(** The trace function is undefined only where one of the reference's calls is. *)
Lemma ctrace_of_None : forall argv cwd fs w, ctrace_of argv cwd fs w = None ->
  exists d n w1, mg_calls d n fds_std fs w1 = None.
Proof.
  intros argv cwd fs w H. unfold ctrace_of in H.
  destruct (negb (Z.of_nat (length argv) =? 2)); [discriminate H|].
  destruct (driver_open (nth 1 argv []) cwd fs w) as [[| |data|] w1]; try discriminate H.
  unfold file_traceM in H. cbv zeta in H.
  destruct (67108864 <=? _); [discriminate H|]. destruct (_ <? 6); [discriminate H|].
  destruct (_ <? 6 + _); [discriminate H|].
  exists (payload_of (map bv_unsigned data)), (S (Nat.pred (cfg_calls (map bv_unsigned data)))), w1.
  cbn [mg_calls].
  destruct (call (payload_of (map bv_unsigned data)) fds_std fs w1) as [[[[[r1 outs1] fds1] fs1] w2]|];
    [| reflexivity].
  destruct (mg_calls _ _ fds1 fs1 w2) as [[[[[rcs outs] fds'] fs'] w3]|] eqn:E; [discriminate H| reflexivity].
Qed.

End Canon.
