(** * MgH.MgCallees2 — minigzip S2 (       ): the callees file_compress adds to MgCallees', as calls at the gz
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    layer's env (genvW), stated here so the walk does not wait on their bridges.

    - snprintf(D, 1024, "%s%s", P1, P2) into the caller's frame, both strings in rodata (not a model step: the model
      writes the name as a constant);
    - fopen(P, "rb") at the sealed name (       's MgS/Fopen [fopen_stmt] is the raw statement);
    - perror(P) with errno [e];
    - fprintf(stderr, "%s: can't gzopen %s\n", prog, D), prog NULL;
    - unlink(P),    's __wrap_unlink (       's MgS/Unlink).
    The read FILE ([rf], as in MgCallees) and errno ([errno_is]:        's [rw_cells m (errno_addr tp) [C4 ev]] with
    [ev32 ev = e]) stay predicates until        's lock-generic statements are fixed.  errno and the open-file list
    head are statics the caller keeps unless a call names them ([ERRNO_IV], [OFL_IV]). *)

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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fdopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fwrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fclose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** More literals in rodata (cand0003). *)
Definition FMT_SS : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x67)%Z).             (* "%s%s" *)
Definition STR_DOTGZ : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x28b)%Z).          (* ".gz" *)
Definition STR_RB : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x2ed)%Z).             (* "rb" *)
Definition FMT_CANT : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x23e)%Z).           (* "%s: can't gzopen %s\n" *)
Definition STR_IN : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x49b)%Z).
Definition FMT_S : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x28f)%Z).              (* "%s" *)
Definition STR_WB : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x6c)%Z).             (* "wb" *)
Definition STR_OUT : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0xe6)%Z).

(** errno's cell and the open-file list head: statics a call may change only when it names them. *)
Definition ERRNO_IV : list (Z * Z) := [(RERRNO, RERRNO + 4)].
Definition OFL_IV : list (Z * Z) := [(OFL_HEAD, OFL_HEAD + 8)].

(** A C string in rodata. *)
Definition ro_str (P : Z) (bs : list Z) : Prop :=
  ro_bytes usegs P (to_bytes (bs ++ [0])) /\ Forall (fun c => 0 < c < 256) bs.

(** The rodata bytes after a string's NUL up to the next 8-byte boundary (musl's strlen reads them;        's fopen
    statement asks them), and the string with them inside the image below the globals' top. *)
Definition ro_slack (P : Z) (bs : list Z) : Prop :=
  exists sl, ro_bytes usegs (P + zlen bs + 1) sl /\ (- (P + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
             /\ 1 <= P /\ P + zlen bs + 1 + Z.of_nat (length sl) <= (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z).

Section MgC2.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable rf : mem -> mfile -> Prop.
Variable errno_is : mem -> Z -> Prop.
Variable strerror : Z -> list Z.
Variables stk_snprintf stk_fopen stk_perror stk_fprintf stk_unlink : Z.

(** (2026-11-03 17:5xZ: the strings carry their rodata slack, the buffer lies below the client's top, the text fits
    musl's snprintf statement's 80-byte cap (P/F_printf_iface SN_CAP).)
    snprintf(D, 1024, "%s%s", P1, P2): the count in a0, the text and its NUL at D, the rest of D's 1024 bytes
    junk.  No effect on the model. *)
Definition mgc_snprintf_ss : Prop :=
  forall (D P1 P2 : Z) (bs1 bs2 : list Z) (s0 : GSt),
  zlen bs1 + zlen bs2 <= 80 ->
  call_contract usegs genvW gframeW (symaddr Symbols.Ubsan.s_snprintf) stk_snprintf [] (mret (zlen bs1 + zlen bs2)) [(D, D + 1024)] []
    (fun _ => [])
    (fun c s m sp a0 a1 a2 a3 a4 _ _ _ =>
       s = s0 /\ (exists j, rw_cells usegs m D [CB 1024 j]) /\ bv_unsigned sp <= D /\ D + 1024 <= cl_B c
       /\ a0 = wz D /\ a1 = wz 1024
       /\ a2 = wz FMT_SS /\ ro_str P1 bs1 /\ ro_slack P1 bs1 /\ a3 = wz P1 /\ ro_str P2 bs2 /\ ro_slack P2 bs2
       /\ a4 = wz P2)
    (fun r s' m' a0' =>
       a0' = wz r
       /\ exists j, rw_cells usegs m' D [CB (length (bs1 ++ bs2 ++ [0])) (to_bytes (bs1 ++ bs2 ++ [0]));
                                         CB (1024 - length (bs1 ++ bs2 ++ [0])) j]).

(** fopen(P, "rb") at the sealed name: a read FILE (its block now owned), or NULL with errno [e].  The open-file list
    is empty before (the harness keeps at most one FILE open). *)
Definition mgc_fopen_r : Prop :=
  forall (path : list Z) (P : Z) (s0 : GSt),
  zlen path < 32 ->
  call_contract usegs genvW gframeW (symaddr Symbols.Ubsan.s_fopen) stk_fopen [] (mg_fopen (sealZ path) false) (OFL_IV ++ ERRNO_IV) []
    (fun r => match r with inl f => mf_blk f | inr _ => [] end)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       s = s0 /\ ro_str P path /\ ro_slack P path /\ a0 = wz P /\ a1 = wz STR_RB /\ ofl_cells m 0 /\ tid_cell m)
    (fun r s' m' a0' =>
       match r with
       | inl f => a0' = wz (mf_addr f) /\ rf m' f /\ mf_wr f = false /\ mf_buf f = [] /\ 3 <= mf_fd f < 2 ^ 31
                  /\ rblock_range (mf_addr f) FILE_BLOCK /\ ofl_cells m' (mf_addr f)
       | inr e => a0' = wz 0 /\ errno_is m' e /\ ofl_cells m' 0
       end).

(** perror(P) with errno [e]: stderr's FILE may change; it needs and keeps [stderr_wfileE] (        11:57Z). *)
Definition mgc_perror : Prop :=
  forall (path : list Z) (P e : Z) (s0 : GSt),
  zlen path < 32 ->
  call_contract usegs genvW gframeW (symaddr Symbols.Ubsan.s_perror) stk_perror [] (mg_perror strerror path e) MG_STDERR_IV [] (fun _ => [])
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       s = s0 /\ stderr_wfileE m /\ errno_is m e /\ ro_str P path /\ ro_slack P path /\ a0 = wz P)
    (fun _ s' m' _ => stderr_wfileE m').

(** fprintf(stderr, "%s: can't gzopen %s\n", prog, D), prog NULL, the name at D in the caller's frame (with at least
    7 bytes after its NUL there: musl's strlen reads up to the next 8-byte boundary) or in rodata (with its slack). *)
Definition mgc_cant_gzopen : Prop :=
  forall (name : list Z) (D : Z) (s0 : GSt),
  zlen name < 32 ->
  call_contract usegs genvW gframeW (symaddr Symbols.Ubsan.s_fprintf) stk_fprintf [] (stderr_fprintf (pieces_cant_gzopen name)) MG_STDERR_IV []
    (fun _ => [])
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ =>
       s = s0 /\ stderr_wfile m /\ a0 = wz RSTDERR /\ a1 = wz FMT_CANT /\ a2 = wz 0
       /\ Forall (fun c => 0 < c < 256) name
       /\ ((bv_unsigned sp <= D /\ exists sl, bytes_at usegs m D (to_bytes (name ++ [0]) ++ sl) /\ (7 <= length sl)%nat)
           \/ (ro_str D name /\ ro_slack D name))
       /\ a3 = wz D)
    (fun _ s' m' _ => stderr_wfileE m').

(** snprintf(D, 1024, "%s", P) into [D] in the caller's frame, the string in rodata: the count in a0, the text and its
    NUL at D, the rest junk.  No effect on the model. *)
Definition mgc_snprintf_s : Prop :=
  forall (D P : Z) (bs : list Z) (s0 : GSt),
  zlen bs <= 80 ->
  call_contract usegs genvW gframeW (symaddr Symbols.Ubsan.s_snprintf) stk_snprintf [] (mret (zlen bs)) [(D, D + 1024)] [] (fun _ => [])
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ =>
       s = s0 /\ (exists j, rw_cells usegs m D [CB 1024 j]) /\ bv_unsigned sp <= D /\ D + 1024 <= cl_B c
       /\ a0 = wz D /\ a1 = wz 1024
       /\ a2 = wz FMT_S /\ ro_str P bs /\ ro_slack P bs /\ a3 = wz P)
    (fun r s' m' a0' =>
       a0' = wz r
       /\ exists j, rw_cells usegs m' D [CB (length (bs ++ [0])) (to_bytes (bs ++ [0]));
                                         CB (1024 - length (bs ++ [0])) j]).

(** strcmp(P1, P2) on two rodata strings: 0 exactly when they are equal.  No effect on the model. *)
Variable stk_strcmp : Z.
Definition mgc_strcmp : Prop :=
  forall (P1 P2 : Z) (bs1 bs2 : list Z) (s0 : GSt),
  call_contract usegs genvW gframeW (symaddr Symbols.Ubsan.s_strcmp) stk_strcmp [] (mret tt) [] [] (fun _ => [])
    (fun c s m sp a0 a1 _ _ _ _ _ _ => s = s0 /\ ro_str P1 bs1 /\ a0 = wz P1 /\ ro_str P2 bs2 /\ a1 = wz P2
       /\ 0 <= P1 /\ P1 + zlen bs1 + 1 <= 2 ^ 64 /\ 0 <= P2 /\ P2 + zlen bs2 + 1 <= 2 ^ 64)
    (fun _ s' m' a0' => exists r, a0' = wz r /\ (r = 0 <-> bs1 = bs2)).

(** fopen(P, "wb") at the sealed name, the path a C string in the caller's frame: a fresh write FILE (its block now
    owned; the lock word -1 or 0, the FILE 8-aligned as malloc returns it), or NULL with errno [e]. *)
Definition mgc_fopen_w : Prop :=
  forall (path : list Z) (P : Z) (s0 : GSt),
  zlen path < 32 ->
  call_contract usegs genvW gframeW (symaddr Symbols.Ubsan.s_fopen) stk_fopen [] (mg_fopen (sealZ path) true) (OFL_IV ++ ERRNO_IV) []
    (fun r => match r with inl f => mf_blk f | inr _ => [] end)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       s = s0 /\ bytes_at usegs m P (to_bytes (path ++ [0])) /\ Forall (fun c => 0 < c < 256) path
       /\ (exists sl, bytes_at usegs m (P + zlen path + 1) sl /\ (- (P + zlen path + 1)) mod 8 <= Z.of_nat (length sl))
       /\ bv_unsigned sp <= P /\ a0 = wz P /\ a1 = wz STR_WB /\ ofl_cells m 0)
    (fun r s' m' a0' =>
       match r with
       | inl f => a0' = wz (mf_addr f) /\ mf_wr f = true /\ mf_buf f = [] /\ 3 <= mf_fd f < 2 ^ 31
                  /\ rblock_range (mf_addr f) FILE_BLOCK /\ ofl_cells m' (mf_addr f) /\ mf_addr f mod 8 = 0
                  /\ exists lk, (lk = -1 \/ lk = 0) /\ wfile_st m' (mf_addr f) (mf_fd f) lk []
       | inr e => a0' = wz 0 /\ errno_is m' e /\ ofl_cells m' 0
       end).

(** unlink(P): unlinkat's result in a0; errno may change.  The entry is musl's unlink (MgS/Unlink): the release links no __wrap_unlink (mgz-w 2026-11-19). *)
Definition mgc_unlink : Prop :=
  forall (path : list Z) (P : Z) (s0 : GSt),
  zlen path < 32 ->
  call_contract usegs genvW gframeW (symaddr Symbols.Ubsan.s_unlink) stk_unlink [] (mg_unlink path) ERRNO_IV [] (fun _ => [])
    (fun c s m sp a0 _ _ _ _ _ _ _ => s = s0 /\ ro_str P path /\ ro_slack P path /\ a0 = wz P)
    (fun r s' m' a0' => a0' = wz (if r =? 0 then 0 else -1)).

End MgC2.
