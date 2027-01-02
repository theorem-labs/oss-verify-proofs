(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtMProg — M1: compress_roundtrip_full_fuzzer.c as a MONADIC program, generic over its effects
      (              ,           ;           s1). SIGNATURE r1, for agreement by file with           's
      fuzz_one_rt_stmt (M2) and pc-inflate (Z2Inst's inflate half). DEFINITIONS ONLY.
      r1 (      ; r0 =         ): [e_read] takes the harness buffer (rbuf / ebuf) and [mfile_loop] takes rbuf, since
      the Spec instance's read node names the buffer's address; the Spec instance answers abort and fuel by the Unr
      leaf (note         lps does not model abort's tgkill).
      r2 (          ,           ;           s2): [mfile_loop]'s counters wrap as the C keeps them (unsigned long
      dk: the step slot is d[(dk mod 2^64) mod nd], as RtLoop r2's istep; uLong total: total += got mod 2^64), so a
      file the lps state never ends runs the same in model and machine.  Memory mode is unchanged.
      r3 (          ,           ;           on the input total): [mfile_loop] aborts before a deflate_step whose
      piece would take the running total past 2^63 - 1 bytes.  The file-mode deflate contract asks the stream's
      input total below 2^64 (RtM2ZDefs r9), and M2 sees no file size, so this guard is where its bound comes from:
      M2 claims nothing past it, and the tie (RtMFoS.mfile_loop_f: total <= off1, and fs_read refuses past
      2^63 - 1, Linux's s_maxbytes) shows the real instance never reaches it.

    RtLoop is the harness's PURE model: the zlib calls a [zops] record, the file system an oracle [rt_fs], every
    abort a constructor. The machine side (M2: an implM of the harness at LLVMFuzzerTestOneInput, gzio's
    fuzz_one_gz_stmt shape) needs the same program in a MONAD whose effects are the binary's: every malloc / free
    (they are brk / mmap nodes), the harness's open / read / close, and abort. Here, gzio-style (GzH/GzioHarness
    over gz_ops):
    - [rt_eff M ptr]: the monad (ret / bind / unr for fuel), abort, malloc / free, open / read / close;
    - [rt_zc M ptr]: the zlib calls in M, each with the allocator effects zlib makes through the harness's
      rt_zalloc / rt_zfree (deflateInit2's five blocks, inflateInit2's state, inflate's lazy window: Z2Inst's
      grant, the End calls' frees), and compress2 / uncompress2 with zlib's own allocator (malloc / free);
    - [rt_fuzz_one e z fuel d : M Z]: LLVMFuzzerTestOneInput, RtLoop's functions with the effects in the C's order:
      rt_xmalloc / free of comp, out, cbuf, obuf, path, rbuf, ebuf; the two opens of the bare name, the reads of
      fd1 (deflate's input) and fd2 (the comparison), the closes; abort at every rt_check / abort of the C.
    What is NOT here (next steps of M1, priced after the agreement):
    - the instances: the Spec monad's ([Monad.M St], malloc / free as Prog.raw_malloc / raw_free, open / read /
      close as msys nodes, abort and fuel as the Unr leaf) for M2, and a pure oracle instance for the tie;
    - the tie theorem: at the oracle instance, rt_fuzz_one returns 0 with rtl_entry's fs trace exactly when
      [rtl_entry zo fs fuel d = ROk tr], zo being the zlib calls' pure view at the run's allocator returns
      (Z2Inst.zo2 at p / junk / grant, as RT_MODEL quantifies);
    - the node-tree facts at forced_only (the Spec instance's tree uses only forced-only nodes, and its allocator
      never refuses within the rows' budget). NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
Import ListNotations.
Local Open Scope Z_scope.

(** ** 1. The effects *)

Record rt_eff (M : Type -> Type) (ptr : Type) : Type := mkEff {
  e_ret : forall A, A -> M A;
  e_bind : forall A B, M A -> (A -> M B) -> M B;
  (** the fuel ran out (RtLoop's RNoFuel) *)
  e_unr : forall A, M A;
  (** abort(): the process ends by SIGABRT *)
  e_abort : forall A, M A;
  (** malloc(n), n >= 1 (rt_xmalloc / rt_zalloc ask malloc(n ? n : 1)); None = NULL *)
  e_malloc : Z -> M (option ptr);
  e_free : ptr -> M unit;
  (** open(path, O_RDONLY) of the bare name's bytes: the descriptor, or a negative result *)
  e_open : list Z -> M Z;
  (** read(fd, buf, want) into the harness buffer [buf] (rbuf for fd1, ebuf for fd2): the bytes read (got >= 0), or
      None (got < 0).  r1 (      ): the buffer is an argument, since the Spec instance read node names its address *)
  e_read : Z -> ptr -> Z -> M (option (list Z));
  (** close(fd); its result is ignored ((void)close) *)
  e_close : Z -> M unit;
  (** fstat(fd, &st) and the harness's test of it: true when fstat answered 0 and st_mode names a regular file
      (S_ISREG) *)
  e_fstat : Z -> M bool;
  (** getcwd(buf, 2) and the harness's test of it: true when getcwd answered NULL with errno ERANGE (the working
      directory is longer than "/"), the one case in which the harness opens the name "sys" or "proc" *)
  e_getcwd : M bool
}.
Arguments e_ret {M ptr} _ {A}.
Arguments e_bind {M ptr} _ {A B}.
Arguments e_unr {M ptr} _ {A}.
Arguments e_abort {M ptr} _ {A}.
Arguments e_malloc {M ptr}.
Arguments e_free {M ptr}.
Arguments e_open {M ptr}.
Arguments e_read {M ptr}.
Arguments e_close {M ptr}.
Arguments e_fstat {M ptr}.
Arguments e_getcwd {M ptr}.

(** ** 2. The zlib calls in M (RtLoop.zops's calls, with their allocator effects) *)

Record rt_zc (M : Type -> Type) (ptr : Type) : Type := mkZc {
  zDS : Type;
  zIS : Type;
  (** deflateInit2(level, Z_DEFLATED, windowBits, memLevel, strategy), zalloc = rt_zalloc: the code, the stream *)
  zc_dinit : Z -> Z -> Z -> Z -> M (Z * zDS)%type;
  (** deflate(flush) with this unread input and this room: the code, the stream, bytes taken, bytes written *)
  zc_dcall : zDS -> list Z -> Z -> Z -> M (Z * zDS * Z * list Z)%type;
  (** deflateEnd: the code (its zfrees) *)
  zc_dend : zDS -> M Z;
  zc_dtin : zDS -> Z;
  zc_dtout : zDS -> Z;
  (** inflateInit2(windowBits), zalloc = rt_zalloc *)
  zc_iinit : Z -> M (Z * zIS)%type;
  (** inflate(flush) with this unread input and this room (its window's zalloc on the first leave that asks) *)
  zc_icall : zIS -> list Z -> Z -> Z -> M (Z * zIS * Z * list Z)%type;
  zc_iend : zIS -> M Z;
  zc_itin : zIS -> Z;
  zc_itout : zIS -> Z;
  (** compressBound (pure) *)
  zc_bound : Z -> Z;
  (** compress2(dest of this room, source, level), zlib's own allocator: the code and the bytes written *)
  zc_compress2 : list Z -> Z -> Z -> M (Z * list Z)%type;
  (** uncompress2(dest of this room, source): the code, the bytes written, the source bytes used *)
  zc_uncompress2 : list Z -> Z -> M (Z * list Z * Z)%type
}.
Arguments zDS {M ptr}.
Arguments zIS {M ptr}.
Arguments zc_dinit {M ptr}.
Arguments zc_dcall {M ptr}.
Arguments zc_dend {M ptr}.
Arguments zc_dtin {M ptr}.
Arguments zc_dtout {M ptr}.
Arguments zc_iinit {M ptr}.
Arguments zc_icall {M ptr}.
Arguments zc_iend {M ptr}.
Arguments zc_itin {M ptr}.
Arguments zc_itout {M ptr}.
Arguments zc_bound {M ptr}.
Arguments zc_compress2 {M ptr}.
Arguments zc_uncompress2 {M ptr}.

(** ** 3. The program *)

(** the names the harness opens only away from the root: "sys" and "proc" *)
Definition rt_sysproc (name : list Z) : bool := leqb name [115; 121; 115] || leqb name [112; 114; 111; 99].

Section Prog.
Context {M : Type -> Type} {ptr : Type}.
Variable e : rt_eff M ptr.
Variable z : rt_zc M ptr.

Local Notation ret := (e_ret e).
Local Notation abort := (e_abort e).
Local Notation unr := (e_unr e).
Local Notation "x <- m ;; k" := (e_bind e m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "' p <- m ;; k" := (e_bind e m (fun x => match x with p => k end))
  (at level 61, p pattern, m at next level, right associativity).
Local Notation "m ;;; k" := (e_bind e m (fun _ => k)) (at level 61, right associativity).

(** rt_xmalloc: malloc(n ? n : 1), abort on NULL *)
Definition xmalloc (n : Z) : M ptr :=
  p <- e_malloc e (if n =? 0 then 1 else n) ;;
  match p with Some q => ret q | None => abort end.

(** rt_check *)
Definition mchk (r a b c : Z) : M unit := if (r =? a) || (r =? b) || (r =? c) then ret tt else abort.

(** What inflate's bytes are checked against: the data and the offset reached (whole-file mode), or the second
    descriptor, its buffer, and its bytes not yet compared (streaming-file mode). Right after run_init the C has
    exp = NULL and efd = -1: MWhole [] 0. *)
Inductive msrc : Type := MWhole (exp : list Z) (off : Z) | MFile (fd : Z) (ebuf : ptr) (buf : list Z).

Record mrun : Type := mkMRun {
  m_ds : zDS z; m_is : zIS z;
  m_din : list Z; m_iin : list Z; m_ik : nat; m_end : bool;
  m_es : msrc;
  m_cbuf : ptr; m_obuf : ptr }.

Definition mset_din (r : mrun) (x : list Z) : mrun :=
  mkMRun (m_ds r) (m_is r) x (m_iin r) (m_ik r) (m_end r) (m_es r) (m_cbuf r) (m_obuf r).
Definition mset_iin (r : mrun) (x : list Z) : mrun :=
  mkMRun (m_ds r) (m_is r) (m_din r) x (m_ik r) (m_end r) (m_es r) (m_cbuf r) (m_obuf r).
Definition mset_es (r : mrun) (s : msrc) : mrun :=
  mkMRun (m_ds r) (m_is r) (m_din r) (m_iin r) (m_ik r) (m_end r) s (m_cbuf r) (m_obuf r).
Definition mset_ds_din (r : mrun) (d : zDS z) (x : list Z) : mrun :=
  mkMRun d (m_is r) x (m_iin r) (m_ik r) (m_end r) (m_es r) (m_cbuf r) (m_obuf r).

Section Plan.
Variable pl : rt_plan.

(** expect, streaming-file arm: read fd2 in pieces of at most RT_PIECE_MAX and compare; false = RT_STOP *)
Fixpoint mexpect_file (fuel : nat) (r : mrun) (q : list Z) : M (bool * mrun)%type :=
  match fuel with
  | O => unr
  | S fuel' =>
      match q with
      | [] => ret (true, r)
      | _ :: _ =>
          match m_es r with
          | MWhole _ _ => ret (true, r)
          | MFile fd eb buf =>
              match buf with
              | [] =>
                  got <- e_read e fd eb (Z.min (rlen q) RT_PIECE_MAX) ;;
                  match got with
                  | None => ret (false, r)
                  | Some bs => if rlen bs =? 0 then abort else mexpect_file fuel' (mset_es r (MFile fd eb bs)) q
                  end
              | _ :: _ =>
                  let m := Nat.min (length buf) (length q) in
                  if leqb (firstn m q) (firstn m buf)
                  then mexpect_file fuel' (mset_es r (MFile fd eb (skipn m buf))) (skipn m q)
                  else abort
              end
          end
      end
  end.

Definition mexpect (fuel : nat) (r : mrun) (q : list Z) : M (bool * mrun)%type :=
  match m_es r with
  | MWhole exp off =>
      if rlen exp - off <? rlen q then abort
      else if leqb q (firstn (length q) (skipn (Z.to_nat off) exp)) then ret (true, mset_es r (MWhole exp (off + rlen q)))
      else abort
  | MFile _ _ _ => mexpect_file fuel r q
  end.

(** inflate_call: (go, moved, run) *)
Definition minflate_call (fuel : nat) (r : mrun) : M (bool * bool * mrun)%type :=
  let st := istep pl (m_ik r) in
  '(rc, is1, used, outb) <- zc_icall z (m_is r) (m_iin r) (st_out st) (st_flush st) ;;
  mchk rc RZ_OK RZ_BUF_ERROR RZ_STREAM_END ;;;
  let r1 := mkMRun (m_ds r) is1 (m_din r) (skipn (Z.to_nat used) (m_iin r)) (S (m_ik r))
                   (m_end r || (rc =? RZ_STREAM_END)) (m_es r) (m_cbuf r) (m_obuf r) in
  let moved := negb (rlen outb =? 0) || negb (used =? 0) in
  '(go, r2) <- mexpect fuel r1 outb ;;
  ret (go, moved, r2).

Fixpoint minflate_feed (fuel : nat) (r : mrun) (rest : list Z) (stall : Z) (last : bool) : M (bool * mrun)%type :=
  match fuel with
  | O => unr
  | S fuel' =>
      let '(r, rest) :=
        match m_iin r, rest with
        | [], _ :: _ =>
            let piece := Z.min (st_in (istep pl (m_ik r))) (rlen rest) in
            (mset_iin r (firstn (Z.to_nat piece) rest), skipn (Z.to_nat piece) rest)
        | _, _ => (r, rest)
        end in
      if is_nil (m_iin r) && is_nil rest && (negb last || m_end r) then ret (true, r)
      else if m_end r then abort
      else
        '(go, moved, r') <- minflate_call fuel' r ;;
        if negb go then ret (false, r')
        else
          let stall' := if moved then 0 else stall + 1 in
          if RT_STALL_MAX <? stall' then abort else minflate_feed fuel' r' rest stall' last
  end.

Fixpoint minflate_drain (fuel : nat) (r : mrun) (stall : Z) : M (bool * mrun)%type :=
  match fuel with
  | O => unr
  | S fuel' =>
      if zc_itout z (m_is r) <? zc_dtin z (m_ds r) then
        if m_end r then abort
        else
          '(go, moved, r') <- minflate_call fuel' r ;;
          if negb go then ret (false, r')
          else
            let stall' := if moved then 0 else stall + 1 in
            if RT_STALL_MAX <? stall' then abort else minflate_drain fuel' r' stall'
      else if zc_itout z (m_is r) =? zc_dtin z (m_ds r) then ret (true, r)
      else abort
  end.

Fixpoint mdloop (fuel : nat) (r : mrun) (fl room stall : Z) : M (dexit * mrun)%type :=
  match fuel with
  | O => unr
  | S fuel' =>
      '(rc, ds1, used, made) <- zc_dcall z (m_ds r) (m_din r) room fl ;;
      mchk rc RZ_OK RZ_BUF_ERROR (if fl =? RZ_FINISH then RZ_STREAM_END else RZ_OK) ;;;
      let full := rlen made =? room in
      let moved := negb (rlen made =? 0) || negb (used =? 0) in
      let r1 := mset_ds_din r ds1 (skipn (Z.to_nat used) (m_din r)) in
      '(go, r2) <- minflate_feed fuel' r1 made 0 (rc =? RZ_STREAM_END) ;;
      if negb go then ret (DXStop, r2)
      else if rc =? RZ_STREAM_END then ret (DXEnd, r2)
      else if negb (fl =? RZ_FINISH) && is_nil (m_din r2) && negb full then ret (DXBreak, r2)
      else
        let stall' := if moved then 0 else stall + 1 in
        if RT_STALL_MAX <? stall' then abort else mdloop fuel' r2 fl room stall'
  end.

Definition mdeflate_step (fuel : nat) (r : mrun) (p : list Z) (fl room : Z) : M (bool * mrun)%type :=
  '(x, r') <- mdloop fuel (mset_din r p) fl (droom fl room) 0 ;;
  match x with
  | DXStop => ret (false, r')
  | DXEnd => ret (true, r')
  | DXBreak =>
      if (fl =? RZ_PARTIAL_FLUSH) || (fl =? RZ_SYNC_FLUSH) || (fl =? RZ_FULL_FLUSH) then minflate_drain fuel r' 0
      else ret (true, r')
  end.

Definition mstream_done (r : mrun) (total : Z) : M unit :=
  if negb (m_end r) then abort
  else if negb ((zc_dtin z (m_ds r) =? total) && (zc_itout z (m_is r) =? total)
                && (zc_itin z (m_is r) =? zc_dtout z (m_ds r))) then abort
  else if negb (is_nil (m_iin r)) then abort
  else ret tt.

(** run_init: deflateInit2, inflateInit2, cbuf, obuf *)
Definition mrun_init : M mrun :=
  let s := p_set pl in
  '(dret, ds0) <- zc_dinit z (s_level s) (s_wbits s) (s_mem s) (s_strategy s) ;;
  mchk dret RZ_OK RZ_OK RZ_OK ;;;
  '(iret, is0) <- zc_iinit z (s_iwbits s) ;;
  mchk iret RZ_OK RZ_OK RZ_OK ;;;
  cb <- xmalloc RT_PIECE_MAX ;;
  ob <- xmalloc RT_PIECE_MAX ;;
  ret (mkMRun ds0 is0 [] [] 0%nat false (MWhole [] 0) cb ob).

(** run_end: deflateEnd, inflateEnd, free cbuf / obuf *)
Definition mrun_end (r : mrun) (finished : bool) : M unit :=
  dret <- zc_dend z (m_ds r) ;;
  (if finished then mchk dret RZ_OK RZ_OK RZ_OK else mchk dret RZ_OK RZ_DATA_ERROR RZ_DATA_ERROR) ;;;
  iret <- zc_iend z (m_is r) ;;
  mchk iret RZ_OK RZ_OK RZ_OK ;;;
  e_free e (m_cbuf r) ;;;
  e_free e (m_obuf r).

Definition moneshot (data : list Z) : M unit :=
  let n := rlen data in
  if RT_INPUT_CAP <? n then ret tt else
  let bound := zc_bound z n in
  comp <- xmalloc bound ;;
  '(cret, cb) <- zc_compress2 z data bound (s_level (p_set pl)) ;;
  mchk cret RZ_OK RZ_OK RZ_OK ;;;
  out <- xmalloc n ;;
  '(uret, outb, slen) <- zc_uncompress2 z cb n ;;
  mchk uret RZ_OK RZ_OK RZ_OK ;;;
  if negb ((rlen outb =? n) && (slen =? rlen cb)) then abort
  else if negb ((n =? 0) || leqb outb data) then abort
  else e_free e out ;;; e_free e comp.

Fixpoint mmem_loop (fuel : nat) (r : mrun) (data : list Z) (off : Z) (dk : nat) (finished : bool)
    : M (mrun * nat * bool)%type :=
  match fuel with
  | O => unr
  | S fuel' =>
      let n := rlen data in
      if off <? n then
        let st := dstep pl dk in
        let piece := Z.min (n - off) (st_in st) in
        let fl := if p_finlast pl && (off + piece =? n) then RZ_FINISH else st_flush st in
        '(_, r') <- mdeflate_step fuel' r (firstn (Z.to_nat piece) (skipn (Z.to_nat off) data)) fl (st_out st) ;;
        mmem_loop fuel' r' data (off + piece) (S dk) (finished || (fl =? RZ_FINISH))
      else ret (r, dk, finished)
  end.

Definition mstream_mem (fuel : nat) (data : list Z) : M unit :=
  r0 <- mrun_init ;;
  '(r1, dk, finished) <- mmem_loop fuel (mset_es r0 (MWhole data 0)) data 0 0%nat false ;;
  r2 <- (if finished then ret r1
         else '(_, r) <- mdeflate_step fuel r1 [] RZ_FINISH (st_out (dstep pl dk)) ;; ret r) ;;
  mstream_done r2 (rlen data) ;;;
  (match m_es r2 with
   | MWhole _ off => if off =? rlen data then ret tt else abort
   | MFile _ _ _ => ret tt
   end) ;;;
  mrun_end r2 true.

(** stream_file's for loop over fd1: (go, run, total) *)
Fixpoint mfile_loop (fuel : nat) (r : mrun) (fd1 : Z) (rbuf : ptr) (total : Z) (dk : nat) : M (bool * mrun * Z)%type :=
  match fuel with
  | O => unr
  | S fuel' =>
      let st := dstep pl (Z.to_nat (Z.of_nat dk mod 2 ^ 64)) in
      got <- e_read e fd1 rbuf (st_in st) ;;
      match got with
      | None => ret (false, r, total)
      | Some bs =>
          if rlen bs =? 0 then
            '(go, r2) <- mdeflate_step fuel' r [] RZ_FINISH (st_out st) ;; ret (go, r2, total)
          else if 2 ^ 63 - 1 <? total + rlen bs then abort
          else
            '(go, r2) <- mdeflate_step fuel' r bs (st_flush st) (st_out st) ;;
            if go then mfile_loop fuel' r2 fd1 rbuf ((total + rlen bs) mod 2 ^ 64) (S dk)
            else ret (false, r2, (total + rlen bs) mod 2 ^ 64)
      end
  end.

Definition mfile_tail (r : mrun) (total : Z) : M (bool * mrun)%type :=
  mstream_done r total ;;;
  match m_es r with
  | MFile fd eb buf =>
      if negb (is_nil buf) then abort
      else
        got <- e_read e fd eb RT_PIECE_MAX ;;
        match got with
        | Some bs => if 0 <? rlen bs then abort else ret (true, r)
        | None => ret (true, r)
        end
  | MWhole _ _ => ret (true, r)
  end.

(** The harness's file pass: the name checks (no '/', no NUL); the names "sys" and "proc" only when getcwd(buf, 2)
    fails with ERANGE (the working directory is not the root, so the name does not reach /sys or /proc); the path
    copy; open, fstat with the S_ISREG test, open again, the path's free, fstat again; then the run. *)
Definition mstream_file (fuel : nat) (name : list Z) : M unit :=
  if (rlen name =? 0) || existsb (Z.eqb 47) name || existsb (Z.eqb 0) name then ret tt else
  cw <- (if rt_sysproc name then e_getcwd e else ret true) ;;
  if negb cw then ret tt else
  path <- xmalloc (rlen name + 1) ;;
  fd1 <- e_open e name ;;
  if fd1 <? 0 then e_free e path else
  st1 <- e_fstat e fd1 ;;
  if negb st1 then (e_close e fd1 ;;; e_free e path) else
  fd2 <- e_open e name ;;
  e_free e path ;;;
  if fd2 <? 0 then e_close e fd1 else
  st2 <- e_fstat e fd2 ;;
  if negb st2 then (e_close e fd1 ;;; e_close e fd2) else
  r0 <- mrun_init ;;
  rbuf <- xmalloc RT_PIECE_MAX ;;
  eb <- xmalloc RT_PIECE_MAX ;;
  '(go, r1, total) <- mfile_loop fuel (mset_es r0 (MFile fd2 eb [])) fd1 rbuf 0 0%nat ;;
  '(finished, r2) <- (if go then mfile_tail r1 total else ret (false, r1)) ;;
  mrun_end r2 finished ;;;
  e_free e rbuf ;;;
  e_free e eb ;;;
  e_close e fd1 ;;;
  e_close e fd2.
End Plan.

(** LLVMFuzzerTestOneInput(data, size): 0 *)
Definition rt_fuzz_one (fuel : nat) (d : list Z) : M Z :=
  let '(pl, rest) := plan_decode d in
  (if p_file pl then mstream_file pl fuel rest
   else moneshot pl rest ;;; mstream_mem pl fuel rest) ;;;
  ret 0.
End Prog.

(** ** 4. The oracle instance and the tie (STATED; M1's first theorem)

    A pure instance of the effects: RtLoop's own reading. The state counts the fs calls (RtLoop's oracle index
    [r_k]), records them (its trace, newest first), and keeps each descriptor's offset; malloc never refuses
    (the forced-only reading); abort and fuel are RtLoop's RAb / RNoFuel; the zlib calls are a [zops]'s, with
    no allocator effect (their allocations are the Spec instance's business, where Z2Inst.zo2's p / junk / grant
    are the run's returns). Descriptors are numbered by open order, 1 and 2, as RtLoop's events are. *)
Section Oracle.
Variable ptr : Type.
Variable p0 : ptr.
Variable fs : rt_fs.

Record ost : Type := mkOst { o_k : nat; o_tr : list rt_ev; o_nopen : Z; o_off1 : Z; o_off2 : Z }.

Definition OM (A : Type) : Type := ost -> rres (A * ost).

Definition om_bind {A B} (m : OM A) (f : A -> OM B) : OM B :=
  fun s => match m s with ROk (a, s') => f a s' | RAb x => RAb x | RNoFuel => RNoFuel end.

Definition om_open (name : list Z) : OM Z := fun s =>
  let w := o_nopen s + 1 in
  if fs_open fs (o_k s)
  then ROk (w, mkOst (S (o_k s)) (EvOpen w true :: o_tr s) w (o_off1 s) (o_off2 s))
  else ROk (-1, mkOst (S (o_k s)) (EvOpen w false :: o_tr s) w (o_off1 s) (o_off2 s)).

Definition om_read (fd : Z) (_ : ptr) (want : Z) : OM (option (list Z)) := fun s =>
  let off := if fd =? 1 then o_off1 s else o_off2 s in
  match fs_read fs (o_k s) off want with
  | None => ROk (None, mkOst (S (o_k s)) (EvRead fd want (-1) :: o_tr s) (o_nopen s) (o_off1 s) (o_off2 s))
  | Some bs =>
      let s' := mkOst (S (o_k s)) (EvRead fd want (rlen bs) :: o_tr s) (o_nopen s)
                      (if fd =? 1 then o_off1 s + rlen bs else o_off1 s)
                      (if fd =? 1 then o_off2 s else o_off2 s + rlen bs) in
      ROk (Some bs, s')
  end.

Definition om_close (fd : Z) : OM unit := fun s =>
  ROk (tt, mkOst (o_k s) (EvClose fd :: o_tr s) (o_nopen s) (o_off1 s) (o_off2 s)).

Definition om_eff : rt_eff OM ptr :=
  mkEff OM ptr
    (fun _ a s => ROk (a, s))
    (fun _ _ m f => om_bind m f)
    (fun _ _ => RNoFuel)
    (fun _ _ => RAb A1_compress2)
    (fun _ s => ROk (Some p0, s))
    (fun _ s => ROk (tt, s))
    om_open om_read om_close
    (* fstat: a regular file of the oracle is regular; getcwd: the harness goes on *)
    (fun _ s => ROk (match fs_file fs with RFReg _ => true | _ => false end, s))
    (fun s => ROk (true, s)).

Definition om_zc (zo : zops) : rt_zc OM ptr :=
  mkZc OM ptr (DS zo) (IS zo)
    (fun a b c d s => ROk (d_init zo a b c d, s))
    (fun st inb room fl s => ROk (d_call zo st inb room fl, s))
    (fun st s => ROk (d_end zo st, s))
    (d_tin zo) (d_tout zo)
    (fun w s => ROk (i_init zo w, s))
    (fun st inb room fl s => ROk (i_call zo st inb room fl, s))
    (fun st s => ROk (i_end zo st, s))
    (i_tin zo) (i_tout zo)
    (c_bound zo)
    (fun src room lv s => ROk (c_compress2 zo src room lv, s))
    (fun src room s => ROk (c_uncompress2 zo src room, s)).

Definition om_init : ost := mkOst 0 [] 0 0 0.
End Oracle.

(** THE TIE (to prove): at the oracle instance, the monadic harness returns 0 with RtLoop's fs trace whenever
    RtLoop's model answers ROk, at the same fuel. (The converse direction, an abort of either is an abort of the
    other, is the same induction.)  NOT USED by any proof: since the harness's v6 file pass (the getcwd and fstat
    tests above) the monadic file pass returns early on a file that is not regular, where RtLoop's stream_file
    still runs its loop, so the tie holds as stated only for the oracle's regular files and the memory mode. *)
Definition RT_TIE : Prop :=
  forall (ptr : Type) (p0 : ptr) (zo : zops) (fs : rt_fs) (fuel : nat) (d : list Z) (tr : list rt_ev),
    rtl_entry zo fs fuel d = ROk tr ->
    exists s', rt_fuzz_one (om_eff ptr p0 fs) (om_zc ptr zo) fuel d om_init = ROk (0, s') /\ o_tr s' = tr.
