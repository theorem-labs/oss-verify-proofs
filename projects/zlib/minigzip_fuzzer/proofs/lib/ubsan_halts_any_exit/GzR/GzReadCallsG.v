(** * GzR.GzReadCallsG — the callees the read side calls on a NONEMPTY GZP (HNE-3 R0, DRAFT;               ,
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
      2026-11-02; gzio row 1 at alloc_forced_cfg)

    [GzR.GzReadCalls]' [read_eof_spec] says read() on the empty file returns 0. On a GZP of any content the read
    side also calls inflate and inflateReset, and inflateEnd sees a window. In [GzContracts.call_contract]'s shape,
    over the same abstract [env] / [frame]:
    - [read_spec]: read(fd, buf, n) on a fd that reads a held file ([rd_file], W8 (b)'s [MReadG.rd_file] at the
      instance): on success the model's [gsys_read] count in a0 and its bytes at [buf], the rest of [buf] as it was;
      on failure -1 in a0 and the errno in [errno_at] (musl's __syscall_ret). [buf] lies in an allocation the gz
      layer owns ([in] / [out]: no client write) or is the caller's (gz_read's direct reads: a client write);
    - [errno_spec], [strerror_spec]: __errno_location and strerror, which gz_load's read-error arm calls
      (gz_error(state, Z_ERRNO, zstrerror()));
    - [ireset_spec]: inflateReset(strm) (gz_look's GZIP arm): the model's [gi_reset], nothing allocated;
    - [inflate_spec]: inflate(strm, Z_NO_FLUSH) (gz_decomp): [deflate_spec]'s shape for the model's [gi_inflate],
      which may allocate (the window, on the first output:        's H1a), so the owned list grows by the state's
      new blocks; the output window is [out] (owned) or the caller's buffer (gz_read's direct GZIP branch);
      strm->msg is NULL or a C string with the model's message bytes (gz_decomp hands it to gz_error).
    [GzR.GzReadCalls]' [iend_spec] already takes any state's blocks ([iblocks i], window included) and is reused.
    [inflate_spec] is the callee shape pc-inflate confirmed (06:05Z item 3). At the instance, [zri m S i] must imply
    the Part D carrier of [i]'s inflate state (is_head = 0, WCL, is_wbits <= 15; gz_look's inflateInit2(31) never
    sets a header, so is_head = 0 holds on gzio) and the post's [zri m' S i'] must give it back, so that HNE-2 can
    discharge [inflate_spec] from a Part D style statement. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadCalls.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** gzio's plain link: inflate, inflateReset (port/reloc/gzio/gzio.nm); musl's __errno_location and strerror. *)
Definition GZC_INFLATE : Z := (symaddr Symbols.Plain.s_inflate).
Definition GZC_INFLATERESET : Z := (symaddr Symbols.Plain.s_inflateReset).
Definition GZC_ERRNO : Z := (symaddr Symbols.Plain.s____errno_location).
Definition GZC_STRERROR : Z := (symaddr Symbols.Plain.s_strerror).

Section ReadCallsG.
Variable segs : list Segment.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Variables (read_stack reset_stack inflate_stack errno_stack strerror_stack : Z).
Variable addr : ptr -> Z.
Variable zri : mem -> Z -> IS -> Prop.
Variables (i_tin i_tout : IS -> Z).
Variable iblocks : IS -> list (ptr * Z).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
(** The fd reads a file the state holds (any content). *)
Variable rd_file : St -> Z -> Prop.
(** The thread's errno holds [e] (musl: the cell at tp - 164, [__errno_location]). *)
Variable errno_at : St -> mem -> Z -> Prop.

Local Notation call := (call_contract segs env frame).
Local Notation ret := (gret gops).

(** Where a callee writes [n] bytes at [B]: inside an allocation the gz layer owns (no client write), or in the
    caller's own bytes (a client write, [X]). *)
Definition dst_ok (O : list (ptr * Z)) (X : list (Z * Z)) (B n : Z) : Prop :=
  (X = [] /\ owned_in addr O [(B, B + n)]) \/ X = [(B, B + n)].

(** read(fd, buf, n), [n] below 2^31 (gz_load asks at most [GZ_MAXPUT]), against the model's raw result [r]. On
    success ([0 <= r]) a0 = r, the [r] bytes read (each in 0..255) at the front of [buf] and the rest of [buf] as it
    was. On failure
    musl's wrapper (read tail-calls __syscall_ret, 0x22474) stores the errno [- r] and returns -1; [buf] as it was. *)
Definition read_spec : Prop :=
  forall (O : list (ptr * Z)) (X Kx : list (Z * Z)) (fd Bf : Z) (w : list Z),
  0 <= fd < 2 ^ 31 -> zlen w < 2 ^ 31 -> dst_ok O X Bf (zlen w) -> disj_all [(Bf, Bf + zlen w)] Kx ->
  call GZC_READ read_stack O (gsys_read gops fd (zlen w)) X Kx (fun _ => O)
    (fun c s m sp a0 a1 a2 _ _ _ _ _ =>
       rd_file s fd /\ u8arr segs m Bf (gz_bytes w) /\ a0 = wz fd /\ a1 = wz Bf /\ a2 = wz (zlen w)
       /\ kx_off addr O sp Kx /\ (X = [] \/ client c s sp Bf (zlen w)))
    (fun r s' m' a0' =>
       a0' = gzw (if fst r <? 0 then -1 else fst r) /\ rd_file s' fd /\ - 4095 <= fst r < 2 ^ 63
       /\ (0 <= fst r -> fst r = zlen (snd r) /\ fst r <= zlen w /\ u8arr segs m' Bf (gz_bytes (lput w 0 (snd r)))
                         /\ Forall (fun c => 0 <= c < 256) (snd r))
       /\ (fst r < 0 -> errno_at s' m' (- fst r) /\ u8arr segs m' Bf (gz_bytes w)
                        (* zlib 1.4 (R) (        2026-11-07, the read twin of (A)'s write_spec_e line): no -EAGAIN,
                           so a failed read never sets 1.4's [again] (GzRead.gz_load_loop: blocked e).  lps has no
                           blocking and no O_NONBLOCK; the instance discharges this conjunct by mmap-port's node
                           lemma (GzioNodesNB), never a premise of a top.  APPENDED, so destructs that end in [_]
                           absorb it. *)
                        /\ fst r <> - EAGAIN)).

(** __errno_location() (gz_load's read-error arm): a0 points at the errno cell, which holds [e]; nothing written. *)
Definition errno_spec : Prop :=
  forall (O : list (ptr * Z)) (Kx : list (Z * Z)) (e : Z),
  call GZC_ERRNO errno_stack O (ret tt) [] Kx (fun _ => O)
    (fun _ s m _ _ _ _ _ _ _ _ _ => errno_at s m e)
    (fun _ s' m' a0' => exists P, a0' = wz P /\ rw_cells segs m' P [C4 (wz e)] /\ errno_at s' m' e).

(** strerror(e) for an errno [e]: a0 points at the model's text, a C string in rodata of at most 46 bytes, with the
    slack musl's strlen reads past its NUL: [GzContracts.gz_error_stmt]'s message precondition, so gz_load can pass it
    to gz_error. *)
Definition strerror_spec : Prop :=
  forall (O : list (ptr * Z)) (Kx : list (Z * Z)) (e : Z),
  0 < e < 4096 ->
  call GZC_STRERROR strerror_stack O (ret tt) [] Kx (fun _ => O)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz e)
    (fun _ _ m' a0' => exists M, a0' = wz M
       /\ cstr segs m' M (gstrerror gops e) /\ ro_bytes segs M (gz_bytes (gstrerror gops e ++ [0]))
       /\ zlen (gstrerror gops e) <= 46
       /\ exists sl, ro_bytes segs (M + zlen (gstrerror gops e) + 1) sl
                     /\ (- (M + zlen (gstrerror gops e) + 1)) mod 8 <= Z.of_nat (length sl)
                     /\ M + zlen (gstrerror gops e) + 1 + Z.of_nat (length sl) <= 2 ^ 64).

(** inflateReset(strm): Z_OK; the state is the model's reset, nothing allocated or freed, the totals the reset
    state's, next / avail as they were. *)
Definition ireset_spec : Prop :=
  forall (O : list (ptr * Z)) (S ni ai no ao : Z) (i : IS) (p1 p2 : list byte) (Kx : list (Z * Z)),
  disj_all ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) Kx ->
  owned_in addr (O ++ iblocks i) [(S, S + ZSTREAM_SIZE)] -> 0 < S ->
  call GZC_INFLATERESET reset_stack (O ++ iblocks i) (ret (gi_reset gops i)) [] Kx (fun _ => O ++ iblocks i)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ =>
       rw_cells segs m S (zs_head ni ai (i_tin i) no ao (i_tout i) p1 p2) /\ zri m S i /\ a0 = wz S
       /\ kx_off addr (O ++ iblocks i) sp Kx)
    (fun i' _ m' a0' =>
       a0' = gzw Z_OK /\ iblocks i' = iblocks i
       /\ (exists p1' p2', rw_cells segs m' S (zs_head ni ai (i_tin i') no ao (i_tout i') p1' p2'))
       /\ zri m' S i').

(** The state's own footprint: the stream's private 64 bytes and the state's blocks. *)
Definition istate_fp (S : Z) (i : IS) : list (Z * Z) :=
  (S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i).

(** inflate(strm, Z_NO_FLUSH) with [inb] (avail_in bytes) readable at next_in [ni] and the [zlen w] >= 1 bytes
    [w] of the output window at next_out [no] writable. The model's [(i', used, outb, rc, msg)]: [rc] in a0, next /
    avail moved by [used] / [zlen outb], [outb] at the front of the window, the rest of it as it was; the state's
    blocks grown by fresh ones ([nb]: the window, on the first output); strm->msg NULL or a C string with [msg]'s
    bytes. *)
(** The codes inflate() returns (        14:41Z (h)): gz_decomp treats four as errors and goes on at the others. *)
Definition inflate_rcs (rc : Z) : Prop :=
  rc = Z_OK \/ rc = Z_STREAM_END \/ rc = Z_NEED_DICT \/ rc = Z_BUF_ERROR \/ rc = Z_STREAM_ERROR \/ rc = Z_DATA_ERROR
  \/ rc = Z_MEM_ERROR.

Definition inflate_spec : Prop :=
  forall (O : list (ptr * Z)) (X Kx : list (Z * Z)) (S ni no : Z) (i : IS) (inb w : list Z) (p1 p2 : list byte),
  0 < zlen w < 2 ^ 31 -> zlen inb < 2 ^ 31 ->
  (inb = [] \/ ni + zlen inb <= no \/ no + zlen w <= ni) ->
  dst_ok (O ++ iblocks i) X no (zlen w) ->
  disj_all ((S, S + ZSTREAM_PUB) :: (no, no + zlen w) :: istate_fp S i) Kx ->
  owned_in addr (O ++ iblocks i) ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) no (zlen w) ->
  call GZC_INFLATE inflate_stack (O ++ iblocks i) (gi_inflate gops i inb (zlen w)) X Kx
    (fun r => O ++ iblocks (fst (fst (fst (fst r)))))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       rw_cells segs m S (zs_head ni (zlen inb) (i_tin i) no (zlen w) (i_tout i) p1 p2)
       /\ zri m S i /\ bytes_at segs m ni (gz_bytes inb) /\ u8arr segs m no (gz_bytes w)
       /\ a0 = wz S /\ a1 = gzw Z_NO_FLUSH
       /\ (inb = [] \/ owned_in addr (O ++ iblocks i) [(ni, ni + zlen inb)])
       /\ kx_off addr (O ++ iblocks i) sp Kx /\ (X = [] \/ client c s sp no (zlen w)))
    (fun r _ m' a0' =>
       let '(i', used, outb, rc, msg) := r in
       a0' = gzw rc /\ in_int rc /\ inflate_rcs rc /\ 0 <= used <= zlen inb /\ zlen outb <= zlen w
       /\ (exists p1' p2', rw_cells segs m' S (zs_head (ni + used) (zlen inb - used) (i_tin i')
                                                       (no + zlen outb) (zlen w - zlen outb) (i_tout i') p1' p2'))
       /\ u8arr segs m' no (gz_bytes (lput w 0 outb)) /\ Forall (fun c => 0 <= c < 256) outb
       /\ zri m' S i'
       /\ (exists nb, iblocks i' = iblocks i ++ nb
                      /\ ivs_disjoint (fp_of addr nb)
                      /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr nb)
                      /\ Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv)
                                                  (fp_of addr (O ++ iblocks i)))
                                (fp_of addr nb))
       /\ match msg with
          | None => rw_cells segs m' (S + ZSTREAM_PUB) [C8 (wz 0)]
          | Some bs => exists P, rw_cells segs m' (S + ZSTREAM_PUB) [C8 (wz P)] /\ cstr segs m' P bs
                        (* gz_error's message premises (        13:02Z (g)): inflate's messages are literals *)
                        /\ ro_bytes segs P (gz_bytes (bs ++ [0])) /\ zlen bs <= 46
                        /\ exists sl, ro_bytes segs (P + zlen bs + 1) sl /\ (- (P + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                                      /\ P + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64
          end).

(** [inflate_spec] with pc-inflate's G1-G3 (19:12Z;         19:09Z) and        's G5 + client bounds (19:29Z: zlen inb + 4 < 2^31; a client output has 0 < no and no + zlen w < 2^63): the input is never empty at inflate's call, lies in an
    owned block apart from the stream and the state's blocks, and a client output buffer is outside the image
    [0x10000, 0x3f000) (gzio's driver passes stack arrays).  [inflate_spec] stays:        's gz_decomp proofs use it. *)
Definition inflate_specN : Prop :=
  forall (O : list (ptr * Z)) (X Kx : list (Z * Z)) (S ni no : Z) (i : IS) (inb w : list Z) (p1 p2 : list byte),
  0 < zlen w < 2 ^ 31 -> zlen inb + 4 < 2 ^ 31 ->
  (ni + zlen inb <= no \/ no + zlen w <= ni) ->
  (X <> [] -> no + zlen w <= 0x10000 \/ (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= no) ->
  dst_ok (O ++ iblocks i) X no (zlen w) ->
  disj_all ((S, S + ZSTREAM_PUB) :: (no, no + zlen w) :: istate_fp S i) Kx ->
  owned_in addr (O ++ iblocks i) ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) no (zlen w) ->
  call GZC_INFLATE inflate_stack (O ++ iblocks i) (gi_inflate gops i inb (zlen w)) X Kx
    (fun r => O ++ iblocks (fst (fst (fst (fst r)))))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       rw_cells segs m S (zs_head ni (zlen inb) (i_tin i) no (zlen w) (i_tout i) p1 p2)
       /\ zri m S i /\ bytes_at segs m ni (gz_bytes inb) /\ u8arr segs m no (gz_bytes w)
       /\ a0 = wz S /\ a1 = gzw Z_NO_FLUSH
       /\ owned_in addr (O ++ iblocks i) [(ni, ni + zlen inb)]
       /\ disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) ni (zlen inb)
       /\ kx_off addr (O ++ iblocks i) sp Kx /\ (X = [] \/ (client c s sp no (zlen w) /\ 0 < no /\ no + zlen w < 2 ^ 63)))
    (fun r _ m' a0' =>
       let '(i', used, outb, rc, msg) := r in
       a0' = gzw rc /\ in_int rc /\ inflate_rcs rc /\ 0 <= used <= zlen inb /\ zlen outb <= zlen w
       /\ (exists p1' p2', rw_cells segs m' S (zs_head (ni + used) (zlen inb - used) (i_tin i')
                                                       (no + zlen outb) (zlen w - zlen outb) (i_tout i') p1' p2'))
       /\ u8arr segs m' no (gz_bytes (lput w 0 outb)) /\ Forall (fun c => 0 <= c < 256) outb
       /\ zri m' S i'
       /\ (exists nb, iblocks i' = iblocks i ++ nb
                      /\ ivs_disjoint (fp_of addr nb)
                      /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr nb)
                      /\ Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv)
                                                  (fp_of addr (O ++ iblocks i)))
                                (fp_of addr nb))
       /\ match msg with
          | None => rw_cells segs m' (S + ZSTREAM_PUB) [C8 (wz 0)]
          | Some bs => exists P, rw_cells segs m' (S + ZSTREAM_PUB) [C8 (wz P)] /\ cstr segs m' P bs
                        (* gz_error's message premises (        13:02Z (g)): inflate's messages are literals *)
                        /\ ro_bytes segs P (gz_bytes (bs ++ [0])) /\ zlen bs <= 46
                        /\ exists sl, ro_bytes segs (P + zlen bs + 1) sl /\ (- (P + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                                      /\ P + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64
          end).

Definition read_calls_gen_ok : Prop := read_spec /\ ireset_spec /\ inflate_spec.

End ReadCallsG.

(** inflateInit2 with the stream 8-aligned, and the heap below 2^47 (        18:50Z, TL 18:52Z): zri at init asks
    both (IRepS.isk_invS).
    - [iinit2_specS] is [GzReadCalls.iinit2_spec] word for word plus [S mod 8 = 0], as the ASan iinit2_specA has.
      gz_look discharges it from law_owned_align (gz_state is 16-aligned) and the stream's constant offset in it.
      [iinit2_spec] stays as it is: GzI.IBridge proves it and GzR.PLook / PLookG take it.
    - [law_heap_top]: every owned block ends at or below 2^47 (at the instance: mallocng's [rblock_range] puts it
      under [alloc_ceiling] < 2^47).  A separate definition, not a GzEnvLaws field, so nothing that uses
      [GzEnvLaws.env_laws] changes. *)
Section Init2S.
Variable segs : list Segment.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Variable init2_stack : Z.
Variable addr : ptr -> Z.
Variable zri : mem -> Z -> IS -> Prop.
Variables (i_tin i_tout : IS -> Z).
Variable iblocks : IS -> list (ptr * Z).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

Local Notation call := (call_contract segs env frame).

Definition iinit2_specS : Prop :=
  forall (O : list (ptr * Z)) (S ni ai ti no ao to : Z) (p1 p2 : list byte)
         (jmsg jstate : word) (jrest : list byte) (Kx : list (Z * Z)),
  disj_all [(S, S + ZSTREAM_SIZE)] Kx -> owned_in addr O [(S, S + ZSTREAM_SIZE)] -> 0 < S -> S mod 8 = 0 ->
  call GZC_INFLATEINIT2_ init2_stack O (gi_init2 gops) [] Kx
    (fun r => match r with inl i => O ++ iblocks i | inr _ => O end)
    (fun _ _ m sp a0 a1 a2 a3 _ _ _ _ =>
       rw_cells segs m S (zs_head ni ai ti no ao to p1 p2
                          ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest])
       /\ a0 = wz S /\ a1 = wz 31 /\ a2 = wz GZC_ZVERSION /\ a3 = wz ZSTREAM_SIZE /\ kx_off addr O sp Kx)
    (fun r _ m' a0' =>
       match r with
       | inl i =>
           a0' = gzw Z_OK /\ i_tin i = 0 /\ i_tout i = 0
           /\ (exists p1' p2', rw_cells segs m' S (zs_head ni ai 0 no ao 0 p1' p2'))
           /\ zri m' S i
           /\ ivs_disjoint (fp_of addr (iblocks i))
           /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (iblocks i))
           /\ Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) (fp_of addr O))
                     (fp_of addr (iblocks i))
       | inr rc =>
           a0' = gzw rc /\ rc = Z_MEM_ERROR
           /\ rw_cells segs m' S (zs_head ni ai ti no ao to p1 p2)
           /\ (exists j, rw_cells segs m' (S + ZSTREAM_PUB) [CB 64 j])
       end).

Definition law_heap_top : Prop :=
  forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= 2 ^ 47) (fp_of addr O).

End Init2S.
