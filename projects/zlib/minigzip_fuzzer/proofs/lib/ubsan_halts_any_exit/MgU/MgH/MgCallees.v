(** * MgH.MgCallees — minigzip S2 (       ): the harness's stdio callees as calls at the gz layer's env.
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)

    Every callee the harness walk meets is a [call_contract usegs genvW gframeW]: the gz layer's env (GzEnvW) with
    the blocks the call owns in [O] and every other live block of the harness in the client's list [cl_LB]
    (MgEnvKit's [cl_add] / [genvW_split] move blocks between the two).  The gz calls are S1's (GzOblMg /
    GzOblMgE); the stdio ones are stated here and bridged from        's raw statements (MgS: Fopen, Fwrite, ...), so the walks do not
    wait on those bridges.

    A FILE is GzStdioMg's [mfile]; its block is [(mf_ptr f, FILE_BLOCK)] and its address [gaddr (mf_ptr f)].  The
    open-file list holds at most one FILE at a time in this harness ([ofl_cells m h], h = 0 or that FILE).  stderr is
    the static FILE at RSTDERR (P/Layout: 0x307e8, the value of musl's [stderr] at 0x2f6f0, read through the GOT
    slot 0x2f740); fprintf may change its fields, so the error calls frame it ([MG_STDERR_IV]).  [s0] in each
    statement names the state at the call, so the result can say what the call keeps of the files ([rd_keepW]). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells ZBridge Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocTree.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fdopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fwrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fclose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** The FILE's block and address. *)
Definition mf_blk (f : mfile) : list (gptr * Z) := [(mf_ptr f, FILE_BLOCK)].
Definition mf_addr (f : mfile) : Z := gaddr (mf_ptr f).

(** stderr's FILE, the interval error() may change. *)
Definition MG_STDERR_IV : list (Z * Z) := [(RSTDERR, RSTDERR + 232)].

(** The format strings and literal messages in rodata (cand0003). *)
Definition FMT_ERROR : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x21f)%Z).          (* "%s: %s\n" *)
Definition MSG_FWRITE : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x530)%Z).         (* "failed fwrite" *)
Definition MSG_FCLOSE : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x53e)%Z).         (* "failed fclose" *)
Definition MSG_GZCLOSE : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x2f0)%Z).        (* "failed gzclose" *)

(** stderr with wend = wpos = wbase = W: fresh (W = 0) or after a write (W = buf);        's MgS/FwriteE
    [stderr_wfileE] word for word.  perror needs it (each of its bytes is one write), so the harness carries it
    (        11:57Z). *)
Definition stderr_wfileE (m : mem) : Prop :=
  exists (flags mode : word) (W : Z) (tail : list byte),
    rw_cells usegs m RSTDERR (file_cells flags W W W F_STDIO_WRITE (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z) 0 2 mode 0xffffffff tail)
    /\ Z.land (bv_unsigned flags) 40 = 0
    /\ (W = 0 \/ W = (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z)).

Lemma stderr_wfileE_wfile0 : forall m, stderr_wfileE m -> stderr_wfile0 m.
Proof.
  intros m (flags & mode & W & tail & H & FL & HW). exists flags, mode, W, W, tail.
  split; [exact H|]. split; [exact FL|]. destruct HW as [-> | ->].
  - split; [left; reflexivity | lia].
  - split; [right; split; reflexivity | lia].
Qed.

Lemma stderr_wfileE_wfile : forall m, stderr_wfileE m -> stderr_wfile m.
Proof. intros m H. apply stderr_wfile0_wfile, stderr_wfileE_wfile0, H. Qed.

(** A FILE's lock:        's MgS/Lock [lock_ok] word for word.  The word is -1 (no locking), or 0 with the FILE
    8-aligned and the main thread's tid cell at tp - 168 (musl's __lockfile stores the tid there). *)
Definition lock_okH (m : mem) (tp : word) (Fp lk : Z) : Prop :=
  lk = -1 \/ (lk = 0 /\ Fp mod 8 = 0 /\
              exists tid, rw_cells usegs m (bv_unsigned tp + -168) [C4 (wz tid)] /\ 0 < tid < 2 ^ 30).

(** The main thread's tid cell (set by musl's __init_tp): what [lock_okH] needs of memory at lock 0. *)
Definition tid_cell (m : mem) : Prop :=
  exists tid, rw_cells usegs m (RATP - 168) [C4 (wz tid)] /\ 0 < tid < 2 ^ 30.

Lemma lock_okH_of : forall m Fp lk, (lk = -1 \/ lk = 0) -> Fp mod 8 = 0 -> tid_cell m -> lock_okH m (wz RATP) Fp lk.
Proof.
  intros m Fp lk [-> | ->] HA (tid & Ht & Hr); [left; reflexivity|]. right. split; [reflexivity|]. split; [exact HA|].
  exists tid. rewrite unsigned_lit by (unfold RATP; lia). replace (RATP + -168) with (RATP - 168) by lia.
  split; [exact Ht| exact Hr].
Qed.

(** A handle's message as error() can print it (       's msg_short, route (a'), with the values): at most 79
    bytes, each in 1..255. *)
Definition msg_okZ {ptr DS IS : Type} (g : gzst ptr DS IS) : Prop :=
  forall p bs, g_msg g = Some (p, bs) -> zlen bs <= 79 /\ Forall (fun c => 0 < c < 256) bs.

Lemma cstr_nonzero : forall bs, Forall (fun c => 0 < c < 256) bs -> cstr bs = bs.
Proof.
  induction bs as [|x bs IH]; intros H; [reflexivity|]. inversion H as [|x' bs' Hx Hbs]; subst.
  cbn [cstr]. replace (x =? 0) with false by (symmetry; apply Z.eqb_neq; lia). f_equal. exact (IH Hbs).
Qed.

Section MgC.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** The stack fprintf needs (       's statement will fix it). *)
Variable stk_fprintf : Z.

(** fwrite(buf, 1, |bs|, f) on a write FILE. *)
Definition mgc_fwrite : Prop :=
  forall (f : mfile) (Bf : Z) (bs : list Z) (s0 : GSt),
  mf_wr f = true -> 3 <= mf_fd f < 2 ^ 31 -> zlen (mf_buf f) + zlen bs <= 2 ^ 26 ->
  call_contract usegs genvW gframeW (symaddr Symbols.Ubsan.s_fwrite) FWRITE_STACK (mf_blk f) (mg_fwrite f bs) [] [] (fun _ => mf_blk f)
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ =>
       s = s0 /\ wfile_st m (mf_addr f) (mf_fd f) (-1) (mf_buf f)
       /\ bytes_at usegs m Bf (to_bytes bs) /\ gclientW c s sp Bf (zlen bs) /\ 0 < Bf
       /\ a0 = wz Bf /\ a1 = wz 1 /\ a2 = wz (zlen bs) /\ a3 = wz (mf_addr f))
    (fun r s' m' a0' =>
       a0' = wz (fst r) /\ fst r = zlen bs /\ snd r = mf_with_buf (mf_buf (snd r)) f
       /\ wfile_st m' (mf_addr f) (mf_fd f) (-1) (mf_buf (snd r)) /\ rd_keepW s0 s').

(** The lock-generic forms (       's FwriteL / FcloseL): the FILE's lock word [lk] with [lock_okH]. *)
Definition mgc_fwriteL : Prop :=
  forall (f : mfile) (Bf : Z) (bs : list Z) (s0 : GSt) (lk : Z),
  mf_wr f = true -> 3 <= mf_fd f < 2 ^ 31 -> zlen (mf_buf f) + zlen bs <= 2 ^ 26 ->
  call_contract usegs genvW gframeW (symaddr Symbols.Ubsan.s_fwrite) FWRITE_STACK (mf_blk f) (mg_fwrite f bs) [] [] (fun _ => mf_blk f)
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ =>
       s = s0 /\ wfile_st m (mf_addr f) (mf_fd f) lk (mf_buf f) /\ lock_okH m (wz RATP) (mf_addr f) lk
       /\ bytes_at usegs m Bf (to_bytes bs) /\ gclientW c s sp Bf (zlen bs) /\ 0 < Bf
       /\ a0 = wz Bf /\ a1 = wz 1 /\ a2 = wz (zlen bs) /\ a3 = wz (mf_addr f))
    (fun r s' m' a0' =>
       a0' = wz (fst r) /\ fst r = zlen bs /\ snd r = mf_with_buf (mf_buf (snd r)) f
       /\ wfile_st m' (mf_addr f) (mf_fd f) lk (mf_buf (snd r)) /\ rd_keepW s0 s').

Definition mgc_fclose_wL : Prop :=
  forall (f : mfile) (s0 : GSt) (lk : Z),
  mf_wr f = true -> 3 <= mf_fd f < 2 ^ 31 ->
  call_contract usegs genvW gframeW (symaddr Symbols.Ubsan.s_fclose) FCLOSE_STACK (mf_blk f) (mg_fclose f) [(OFL_HEAD, OFL_HEAD + 8)] []
    (fun _ => [])
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       s = s0 /\ wfile_st m (mf_addr f) (mf_fd f) lk (mf_buf f) /\ lock_okH m (wz RATP) (mf_addr f) lk
       /\ rblock_range (mf_addr f) FILE_BLOCK /\ ofl_cells m (mf_addr f) /\ a0 = wz (mf_addr f))
    (fun r s' m' a0' => a0' = wz r /\ (r = 0 \/ r = -1) /\ ofl_cells m' 0 /\ rd_keepW s0 s').

(** fclose(f) on a write FILE, the only open one: the block is freed, the open-file list empty. *)
Definition mgc_fclose_w : Prop :=
  forall (f : mfile) (s0 : GSt),
  mf_wr f = true -> 3 <= mf_fd f < 2 ^ 31 ->
  call_contract usegs genvW gframeW (symaddr Symbols.Ubsan.s_fclose) FCLOSE_STACK (mf_blk f) (mg_fclose f) [(OFL_HEAD, OFL_HEAD + 8)] []
    (fun _ => [])
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       s = s0 /\ wfile_st m (mf_addr f) (mf_fd f) (-1) (mf_buf f) /\ rblock_range (mf_addr f) FILE_BLOCK
       /\ ofl_cells m (mf_addr f) /\ a0 = wz (mf_addr f))
    (fun r s' m' a0' => a0' = wz r /\ (r = 0 \/ r = -1) /\ ofl_cells m' 0 /\ rd_keepW s0 s').

(** error(msg) = fprintf(stderr, "%s: %s\n", prog (NULL), msg): a message is a C string at [P] (bytes up to a 0;
    the model prints [cstr]); NULL prints "(null)". *)
Definition msg_at (m : mem) (msg : option (list Z)) (a3 : word) : Prop :=
  match msg with
  | Some bs => exists P, a3 = wz P /\ bytes_at usegs m P (to_bytes (bs ++ [0]))
  | None => a3 = wz 0
  end.

Definition mgc_error : Prop :=
  forall (msg : option (list Z)) (s0 : GSt),
  call_contract usegs genvW gframeW (symaddr Symbols.Ubsan.s_fprintf) stk_fprintf [] (mg_error msg) MG_STDERR_IV [] (fun _ => [])
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ =>
       s = s0 /\ stderr_wfile m /\ a0 = wz RSTDERR /\ a1 = wz FMT_ERROR /\ a2 = wz 0 /\ msg_at m msg a3)
    (fun _ s' m' _ => stderr_wfileE m' /\ rd_keepW s0 s').

(** The error() shape        's raw fprintf meets (       , 2026-11-03 17:2xZ): the message as printf's %s reads
    it.  Its printed bytes ([cstr]) are in 1..255 and fewer than 2^24; the bytes after its NUL up to the next 8-byte
    boundary are readable (musl's strlen reads the aligned word); the string with them lies outside fprintf's stack
    window [q - stk, q) and outside stderr's FILE.  [mgc_error]'s [msg_at] gives none of that. *)
Definition msg_atS (m : mem) (q stk : Z) (msg : option (list Z)) (a3 : word) : Prop :=
  match msg with
  | Some bs =>
      exists (P : Z) (sl : list byte), a3 = wz P
      /\ bytes_at usegs m P (to_bytes (cstr bs ++ [0]) ++ sl)
      /\ Forall (fun c => 0 < c < 256) (cstr bs) /\ zlen (cstr bs) < 2 ^ 24
      /\ (- (P + zlen (cstr bs) + 1)) mod 8 <= Z.of_nat (length sl) /\ 0 < P
      /\ (P + zlen (cstr bs) + 1 + Z.of_nat (length sl) <= q - stk \/ q <= P)
      /\ (P + zlen (cstr bs) + 1 + Z.of_nat (length sl) <= RSTDERR \/ RSTDERR + 232 <= P)
  | None => a3 = wz 0
  end.

Definition mgc_errorS : Prop :=
  forall (msg : option (list Z)) (s0 : GSt),
  call_contract usegs genvW gframeW (symaddr Symbols.Ubsan.s_fprintf) stk_fprintf [] (mg_error msg) MG_STDERR_IV [] (fun _ => [])
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ =>
       s = s0 /\ stderr_wfile m /\ a0 = wz RSTDERR /\ a1 = wz FMT_ERROR /\ a2 = wz 0
       /\ msg_atS m (bv_unsigned sp) stk_fprintf msg a3)
    (fun _ s' m' _ => stderr_wfileE m' /\ rd_keepW s0 s').

(** The read side, over [rf m f] = a read FILE [f] in memory (       's MgS/FreadL [rfile_st] at the FILE's address,
    fd, some lock word lk, buffer and eof, with [lock_okH m (wz RATP) (mf_addr f) lk] (road A); a parameter here so
    that the walks do not wait on it; the walks need it to read only the FILE block and the tid cell) and the stacks        's
    statements fix. *)
Variable rf : mem -> mfile -> Prop.
Variables stk_fread stk_ferror stk_fclose_r : Z.

(** fread(buf, 1, n, f): the bytes read at the front of buf (the rest junk), the FILE after. *)
Definition mgc_fread : Prop :=
  forall (f : mfile) (D n : Z) (s0 : GSt),
  3 <= mf_fd f < 2 ^ 31 -> mf_wr f = false -> 1 <= n <= 2 ^ 26 ->
  call_contract usegs genvW gframeW (symaddr Symbols.Ubsan.s_fread) stk_fread (mf_blk f) (mg_fread f n) [(D, D + n)] [] (fun _ => mf_blk f)
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ =>
       s = s0 /\ rf m f /\ Forall (fun x => 0 <= x < 256) (mf_buf f)
       /\ (exists jd, rw_cells usegs m D [CB (Z.to_nat n) jd])
       /\ bv_unsigned sp <= D /\ D + n <= 0x800000000000 /\ D + n <= cl_B c
       /\ a0 = wz D /\ a1 = wz 1 /\ a2 = wz n /\ a3 = wz (mf_addr f))
    (fun r s' m' a0' =>
       a0' = wz (zlen (fst r)) /\ zlen (fst r) <= n
       /\ (exists jd, rw_cells usegs m' D [CB (length (fst r)) (to_bytes (fst r)); CB (Z.to_nat n - length (fst r)) jd])
       /\ mf_ptr (snd r) = mf_ptr f /\ mf_fd (snd r) = mf_fd f /\ mf_wr (snd r) = mf_wr f
       /\ rf m' (snd r) /\ rd_keepW s0 s'
       /\ Forall (fun x => 0 <= x < 256) (fst r) /\ Forall (fun x => 0 <= x < 256) (mf_buf (snd r))).

(** ferror(f): 0 (a read FILE the model has never has F_ERR); not a model step ([mret 0]). *)
Definition mgc_ferror : Prop :=
  forall (f : mfile),
  call_contract usegs genvW gframeW (symaddr Symbols.Ubsan.s__IO_ferror_unlocked) stk_ferror (mf_blk f) (mret 0) [] [] (fun _ => mf_blk f)
    (fun c s m sp a0 _ _ _ _ _ _ _ => rf m f /\ a0 = wz (mf_addr f))
    (fun _ s' m' a0' => a0' = wz 0 /\ rf m' f).

(** fclose(f) on a read FILE, the only open one. *)
Definition mgc_fclose_r : Prop :=
  forall (f : mfile) (s0 : GSt),
  mf_wr f = false -> 3 <= mf_fd f < 2 ^ 31 ->
  call_contract usegs genvW gframeW (symaddr Symbols.Ubsan.s_fclose) stk_fclose_r (mf_blk f) (mg_fclose f) [(OFL_HEAD, OFL_HEAD + 8)] []
    (fun _ => [])
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       s = s0 /\ rf m f /\ rblock_range (mf_addr f) FILE_BLOCK /\ ofl_cells m (mf_addr f) /\ a0 = wz (mf_addr f))
    (fun r s' m' a0' => a0' = wz r /\ (r = 0 \/ r = -1) /\ ofl_cells m' 0 /\ rd_keepW s0 s').

End MgC.
