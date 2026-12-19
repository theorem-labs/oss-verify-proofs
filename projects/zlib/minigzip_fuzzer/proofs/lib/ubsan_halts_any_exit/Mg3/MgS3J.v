(** * Mg3.MgS3J — S3's round-trip hypothesis from J2's top (       , minigzip S3, 2026-11-03)

    Mg3.MgS3T's [RT] (an ended S5 session is a gzip stream R1 reads back as its input) is J2's top
    ([J2Top.S5Sess.j2_top_s5f],             , closed) plus two facts J2 does not give:
    - [OUTB]: the session's output is at most 4294967290 bytes (J2's own output-bound premise) and is bytes;
    - [R2L]: a gzip stream RT's inflater decodes to [x] meets R1's three R2 premises for [x] ([fmagic], [r2_fit],
      [istep_fit]; R2, pc-inflate), and inflate's progress [istep_prog] (TD_gzread's loop measure,         14:03Z;
      pc-inflate's D).
    [rt_of_j2 : OUTB -> R2L -> RT_stmt].  [td_fuzz_one_j2]: S3's top with [RT] replaced by [OUTB] and [R2L].  Union twin: env95 (            ) with S3's files; [fin_tail] is
    Mg3.MgWClose's, the same text as J2Top.S5Sess's ([fin_tail_j2]). NEW.

            2026-11-03 23:2xZ (TL 23:01Z item 1, pc-inflate 22:57Z, the R2L amendment): [zr_inflate .. = Some x] allows
    bytes after the trailer, where [r2_fit]'s END clause is false, and B3 asks for CM 8 / FLG 0.  So [R2L] is now two
    parts: [R2J2] (            's: an ended session's output is consumed WHOLE by RT's one inflate call, which returns
    Z_STREAM_END with the session's input, and starts 31 139 8 0) and [R2RT] (pc-inflate's: R1's premises for such a
    stream).  The init pair is stated by its equation, so no R2 file enters the statement.  [rt_of_j2] no longer uses
    J2Top.S5Sess.j2_top_s5f; [R2L] keeps its name, so its users do not change. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling RelSpec RelSpecF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_qz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzLib GzRead GzClose GzWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
(*        2026-11-12: GzInst.GzOblMg (the machine-side gz obligations) left this list for GzInst.GzOpsMg, the one
   text of its closure used here ([gr_opsMg]; MgT/TdInst's list has it too): with GzOblMg this text and the TD
   chain above it (MgT/TdInst, MgTG/TdOutB, MgP) waited on every gz walk *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg GzOpsMg GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgS5Sess MgS5Call MgGzLemmas
  MgWSess MgWWrite MgWFirst MgWClose MgWFail MgWFail2 MgWOpen MgWHok MgWFrame MgRFile MgRInv MgStdioF MgStdioR
  MgS3TD MgS3U MgS3C MgS3T MgKpFs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk Inflate Codec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require ZRepro.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2Top Require S5Top S5Sess.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Module RB := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel.Base.
Module RC := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel.Chunk.
Module RI := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel.Inflate.
Module RCo := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel.Codec.

Lemma fin_tail_j2 : forall ops, fin_tail ops -> S5Sess.fin_tail ops.
Proof. induction ops as [|o os IH]; cbn; [trivial|]. intros [H1 H2]. split; [exact H1| exact (IH H2)]. Qed.

(** J2's output bound for minigzip's sessions, and the output's bytes. *)
Definition OUTB : Prop :=
  forall (Gj : N -> Z -> Z) (lv st : Z) (ops : list s5op) (xe : deflate_state) (u codes outs : list Z),
    0 <= lv <= 9 -> 0 <= st <= Z_FIXED ->
    Forall S5Top.s5_op_ok ops -> fin_tail ops ->
    s5_run (dinitG2_of Gj cs0 lv st) [] ops = (xe, u, codes, outs) ->
    last codes Z_OK = Z_STREAM_END ->
    zlen (s5_fed ops) <= MG_MAXSIZE ->
    zlen outs <= 4294967290 /\ Forall (fun b => 0 <= b < 256) outs.

(** J2 (            ): an ended session's output is one gzip member with no header record, which RT's one inflate
    call at windowBits 31 consumes WHOLE, returning Z_STREAM_END with the session's input. *)
Definition R2J2 : Prop :=
  forall (Gj : N -> Z -> Z) (lv st : Z) (ops : list s5op) (xe : deflate_state) (u codes outs : list Z),
    0 <= lv <= 9 -> 0 <= st <= Z_FIXED ->
    Forall S5Top.s5_op_ok ops -> fin_tail ops ->
    s5_run (dinitG2_of Gj cs0 lv st) [] ops = (xe, u, codes, outs) ->
    last codes Z_OK = Z_STREAM_END ->
    zlen (s5_fed ops) <= MG_MAXSIZE ->
    exists z s s' z',
      RI.inflateInit2 RCo.z_fresh RCo.state_fresh 31 = Some (z, s)
      /\ ZRepro.zr_inf_call RB.Z_NO_FLUSH s z outs (RC.zlen (s5_fed ops))
         = Some (RB.Z_STREAM_END, RC.zlen outs, s', z', s5_fed ops)
      /\ firstn 4 outs = [31; 139; 8; 0].

(** R2 (pc-inflate): a stream RT's one inflate call consumes whole and decodes to [x] meets R1's premises for [x]. *)
Definition R2RT : Prop :=
  forall (F x : list Z) z s s' z',
    RI.inflateInit2 RCo.z_fresh RCo.state_fresh 31 = Some (z, s) ->
    ZRepro.zr_inf_call RB.Z_NO_FLUSH s z F (RC.zlen x) = Some (RB.Z_STREAM_END, RC.zlen F, s', z', x) ->
    firstn 4 F = [31; 139; 8; 0] -> zlen x <= MG_MAXSIZE -> zlen F <= 4294967290 ->
    Forall (fun b => 0 <= b < 256) F ->
    fmagic F /\ (F <> [] -> r2_fit F x) /\ (F <> [] -> istep_fit F) /\ (F <> [] -> istep_prog F).

(** The round trip's two halves (the name its users take). *)
Definition R2L : Prop := R2J2 /\ R2RT.

(** Mg3.MgS3T's [RT], word for word. *)
Definition RT_stmt : Prop :=
  forall (Gj : N -> Z -> Z) (lv st : Z) (ops : list s5op) (xe : deflate_state) (u codes outs : list Z),
    0 <= lv <= 9 -> 0 <= st <= Z_FIXED ->
    Forall (fun o => bytes_ok (op_extra o) /\ 0 < op_ao o < 2 ^ 31 /\ (op_flush o = Z_NO_FLUSH \/ op_flush o = Z_FINISH))
      ops ->
    fin_tail ops ->
    s5_run (dinitG2_of Gj cs0 lv st) [] ops = (xe, u, codes, outs) ->
    last codes Z_OK = Z_STREAM_END ->
    zlen (s5_fed ops) <= MG_MAXSIZE ->
    zlen outs <= 4294967290 /\ Forall (fun b => 0 <= b < 256) outs
    /\ fmagic outs /\ (outs <> [] -> r2_fit outs (s5_fed ops)) /\ (outs <> [] -> istep_fit outs)
    /\ (outs <> [] -> istep_prog outs).

Theorem rt_of_j2 : OUTB -> R2L -> RT_stmt.
Proof.
  intros OB [RJ RR] Gj lv st ops xe u codes outs Hlv Hst Hok Hft Hrun Hlast Hcap.
  assert (Hok' : Forall S5Top.s5_op_ok ops) by exact Hok.
  destruct (OB Gj lv st ops xe u codes outs Hlv Hst Hok' Hft Hrun Hlast Hcap) as (HoL & HoB).
  destruct (RJ Gj lv st ops xe u codes outs Hlv Hst Hok' Hft Hrun Hlast Hcap) as (z & s & s' & z' & Hini & Hcall & H4).
  destruct (RR outs (s5_fed ops) z s s' z' Hini Hcall H4 Hcap HoL HoB) as (FM & Hr2 & His & Hpg).
  split; [exact HoL|]. split; [exact HoB|]. split; [exact FM|]. split; [exact Hr2|]. split; [exact His| exact Hpg].
Qed.

(** ** S3's top with J2 in *)

Section S3J.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable strerror : Z -> list Z.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Variable T : TDOI.
Local Notation TDO := (tdo T).
Local Notation pIN := (bytes_of (sealZ IN_NAME)).
Local Notation pOUT := (bytes_of (sealZ OUT_NAME)).
Local Notation fb f := (fst (mf_ptr f)).
Hypothesis SE : forall e, zlen (strerror e) < 2 ^ 62.
Variable hblk : G -> list bptr.
Local Notation ob := (oblk hblk).

(*         (B6, 2026-11-03): S5's Z_FINISH facts in session form (Mg3/MgWClose's FIN1T / FIN2T; Mg3/MgS3Fin
   discharges them); carried onto this file by          *)
Hypothesis FIN1 : FIN1T.
Hypothesis FIN2 : FIN2T.
Hypothesis OB : OUTB.
Hypothesis R2 : R2L.

(** ** The callees' TD facts (each FILE by the inode it holds; the opens and unlinks at IN_NAME and OUT_NAME) *)

Hypothesis TD_gzread : forall (F x : list Z) (i : Fs.ino) (g : G) (s0 : GSt) (fd off : Z) (R : list Z),
  zlen F <= 4294967290 -> fmagic F -> (F <> [] -> r2_fit F x) -> (F <> [] -> istep_fit F) -> (F <> [] -> istep_prog F) ->
  rfile s0 fd i F off -> fd_rangeb fd = true -> rph fd F x g off R ->
  TDO (hblk g) (fun s => s = s0) (gzread gops gfuel (Some g) MG_BUFLENW) (fun r => ob (fst (fst r))) (fun _ _ => True).
Hypothesis TD_fread : forall (f : mfile) (s0 : GSt) (p : Fs.ino) (F : list Z) (pos : Z),
  rfF s0 f p F pos -> fd_rangeb (mf_fd f) = true ->
  TDO [] (fun s => s = s0) (mg_fread f MG_BUFLEN) (fun _ => []) (fun _ _ => True).
Hypothesis TD_fwrite : forall (f : mfile) (s0 : GSt) (i : Fs.ino) (C bs : list Z),
  wfF s0 f i C -> fd_rangeb (mf_fd f) = true -> zlen bs <= 0x7ffff000 - FBUFSIZ ->
  TDO [] (fun s => s = s0) (mg_fwrite f bs) (fun _ => []) (fun _ _ => True).
Hypothesis TD_gzwrite : forall (g : G) (s0 : GSt) (iW : Fs.ino) (lv st : Z) (fed bs : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> WP iW lv st g s0 fed -> bytes_ok bs -> 0 < zlen bs < 2 ^ 31 ->
  zlen fed + zlen bs <= MG_MAXSIZE ->
  TDO (hblk g) (fun s => s = s0) (gzwrite gops gfuel (Some g) bs (zlen bs)) (fun r => ob (fst r)) (fun _ _ => True).
Hypothesis TD_error : forall (msg : option (list Z)) (s0 : GSt), (forall l, msg = Some l -> zlen l < 2 ^ 62) ->
  TDO [] (fun s => s = s0) (mg_error msg) (fun _ => []) (fun _ _ => True).
Hypothesis TD_stderr : forall (ps : list (list Z)) (s0 : GSt), Forall (fun p => zlen p < 2 ^ 62) ps ->
  TDO [] (fun s => s = s0) (stderr_fprintf ps) (fun _ => []) (fun _ _ => True).
Hypothesis TD_perror : forall (msg : list Z) (e : Z) (s0 : GSt), zlen msg < 2 ^ 62 -> zlen (strerror e) < 2 ^ 62 ->
  TDO [] (fun s => s = s0) (mg_perror strerror msg e) (fun _ => []) (fun _ _ => True).
(** lps closes a fd it gave: a FILE's close answers 0, gzclose's close removes the fd; both free their blocks. *)
Hypothesis TD_fclose_w : forall (f : mfile) (s0 : GSt) (i : Fs.ino) (C : list Z),
  wfF s0 f i C -> fd_rangeb (mf_fd f) = true ->
  TDO [fb f] (fun s => s = s0) (mg_fclose f) (fun _ => []) (fun r _ => r = 0).
Hypothesis TD_fclose_r : forall (f : mfile) (s0 : GSt) (p : Fs.ino) (F : list Z) (pos : Z),
  rfF s0 f p F pos -> fd_rangeb (mf_fd f) = true -> mf_buf f = [] ->
  TDO [fb f] (fun s => s = s0) (mg_fclose f) (fun _ => []) (fun r _ => r = 0).
Hypothesis TD_gzclose_r : forall (g : G) (s0 : GSt),
  g_mode g = GZ_READ -> fd_rangeb (g_fd g) = true -> rzok g ->
  TDO (hblk g) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
      (fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None).
Hypothesis TD_gzclose_w : forall (g : G) (s0 : GSt) (iW : Fs.ino) (lv st : Z) (fed : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> bytes_ok fed -> WP iW lv st g s0 fed -> zlen fed <= MG_MAXSIZE ->
  TDO (hblk g) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
      (fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None).
(** The opens: defined; a fd an open gives is in lps's range and its block is the caller's; a failed fopen leaves
    no fd.  A write open and gzopen take [nolive_but k0 s0 p] (no live fd but [k0] holds a file), from which the
    instance reads the free lowest fd the #2049 hub asks for.  A read open takes the name's read binding to be a
    file or nothing (so the fd it may give holds a file); gzopen "rb" takes a file holding bytes (fewer
    than 2 ^ 62), and gzopen for writing a mode that parses to a write mode (Mg3.MgWOpen's [wmode_ok]). *)
Hypothesis TD_gzopen_r : forall (s0 : GSt), nolive s0 pOUT ->
  (forall e fs', open_target (gs_fs s0) pOUT 0 = Some (e, fs') ->
     exists i F, e = FdFile i (Z_to_bv 64 0) /\ fs_ino_data (gs_fs s0) i = gz_bytes F /\ zlen F < 2 ^ 62
                 /\ Forall (fun b => 0 <= b < 256) F) ->
  TDO [] (fun s => s = s0) (gzopen gops OUT_NAME [114; 98]) ob
      (fun r _ => forall g, r = Some g -> fd_rangeb (g_fd g) = true).
Hypothesis TD_gzopen_w : forall (s0 : GSt) (k0 : word) (mode : list Z) (pm : gzmode),
  parse_mode mode mode0 = Some pm -> wmode_ok pm -> nolive_but k0 s0 pOUT ->
  TDO [] (fun s => s = s0) (gzopen gops OUT_NAME mode) ob
      (fun r _ => forall g, r = Some g -> fd_rangeb (g_fd g) = true).
Hypothesis TD_fopen_r : forall (s0 : GSt), nolive s0 pIN ->
  (forall e fs', open_target (gs_fs s0) pIN 0 = Some (e, fs') -> exists i, e = FdFile i (Z_to_bv 64 0)) ->
  TDO [] (fun s => s = s0) (mg_fopen (sealZ IN_NAME) false) (fun r => match r with inl f => [fb f] | inr _ => [] end)
      (fun r s => (forall f, r = inl f -> fd_rangeb (mf_fd f) = true)
                  /\ (forall e, r = inr e -> forall k, fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k)).
Hypothesis TD_fopen_w : forall (s0 : GSt) (k0 : word), nolive_but k0 s0 pIN ->
  TDO [] (fun s => s = s0) (mg_fopen (sealZ IN_NAME) true) (fun r => match r with inl f => [fb f] | inr _ => [] end)
      (fun r s => (forall f, r = inl f -> fd_rangeb (mf_fd f) = true)
                  /\ (forall e, r = inr e -> forall k, fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k)).
(** The unlinks: names that are some of the names before, every file still named keeps its bytes; IN_NAME's (at
    forced_only) also removes the name its read open bound, and keeps "/" and "/tmp". *)
Hypothesis TD_unlink_in : forall (s0 : GSt), nolive s0 pIN -> KpFs (gs_fs s0) ->
  TDO [] (fun s => s = s0) (g_unlinkatW (sealZ IN_NAME) 0) (fun _ => [])
      (fun _ s => (forall q e, fs_lookup (gs_fs s) q = Some e -> fs_lookup (gs_fs s0) q = Some e)
                  /\ (forall q j, fs_lookup (gs_fs s) q = Some (EFile j) -> fs_ino_data (gs_fs s) j = fs_ino_data (gs_fs s0) j)
                  /\ (forall i, open_target (gs_fs s0) pIN 0 = Some (FdFile i (Z_to_bv 64 0), gs_fs s0) ->
                      open_target (gs_fs s) pIN 0 = None)
                  /\ fs_lookup (gs_fs s) root = fs_lookup (gs_fs s0) root
                  /\ fs_lookup (gs_fs s) tmp_dir = fs_lookup (gs_fs s0) tmp_dir).
Hypothesis TD_unlink_out : forall (s0 : GSt), nolive s0 pOUT ->
  TDO [] (fun s => s = s0) (g_unlinkatW (sealZ OUT_NAME) 0) (fun _ => [])
      (fun _ s => (forall q e, fs_lookup (gs_fs s) q = Some e -> fs_lookup (gs_fs s0) q = Some e)
                  /\ (forall q j, fs_lookup (gs_fs s) q = Some (EFile j) -> fs_ino_data (gs_fs s) j = fs_ino_data (gs_fs s0) j)).

Theorem td_fuzz_one_j2 : forall d : list Z, bytes_ok d ->
  TDO [] (fun s => nolive s pIN /\ nolive s pOUT /\ KpFs (gs_fs s)) (mg_fuzz_one gops gfuel strerror d)
      (fun _ => []) (fun r _ => r = 0).
Proof.
  exact (td_fuzz_one vsnprintf gfuel strerror T SE hblk FIN1 FIN2 (rt_of_j2 OB R2) TD_gzread TD_fread TD_fwrite
           TD_gzwrite TD_error TD_stderr TD_perror TD_fclose_w TD_fclose_r TD_gzclose_r TD_gzclose_w TD_gzopen_r
           TD_gzopen_w TD_fopen_r TD_fopen_w TD_unlink_in TD_unlink_out).
Qed.

(** The same, ending with no live fd holding a file (Mg3.MgS3T's [td_fuzz_one_nl]). *)
Theorem td_fuzz_one_j2_nl : forall d : list Z, bytes_ok d ->
  TDO [] (fun s => nolive s pIN /\ nolive s pOUT /\ KpFs (gs_fs s)) (mg_fuzz_one gops gfuel strerror d)
      (fun _ => []) (fun r s => r = 0 /\ nolive s pIN).
Proof.
  exact (td_fuzz_one_nl vsnprintf gfuel strerror T SE hblk FIN1 FIN2 (rt_of_j2 OB R2) TD_gzread TD_fread TD_fwrite
           TD_gzwrite TD_error TD_stderr TD_perror TD_fclose_w TD_fclose_r TD_gzclose_r TD_gzclose_w TD_gzopen_r
           TD_gzopen_w TD_fopen_r TD_fopen_w TD_unlink_in TD_unlink_out).
Qed.

End S3J.
