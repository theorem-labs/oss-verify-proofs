(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtMSpec — M1: the Spec instance of the harness program (              ,           ;           s1).
      DRAFT r0, DEFINITIONS ONLY, for agreement by file with            (M2, RtFuzzStmt), pc-inflate (the inflate
      half, Z2Inst) and the M2-callees owner.

    [rt_prog_s fuel d := rt_fuzz_one reff (rzc_spec cu u2win) fuel d : Monad.M PState Z] is the program M2 refines
    (                  (a)-(d),                      ):
    - St is Spec/Prog's PState (the heap through raw_malloc / raw_free);
    - open / read / close are msys nodes on lps's descriptors (NOpen / NRead / NClose with Decode's dec_open /
      dec_read / dec_close); the read node names the harness buffer's address ([gaddr]: the address carried in the gptr);
    - abort and the fuel's end are the Unr leaf (lps does not model abort's tgkill; M1's forced_only facts show
      the leaf unreachable on every input the halting top covers);
    - the zlib calls: zlib 1.3.1's allocator effects through the harness's rt_zalloc (malloc(n ? n : 1), abort on
      NULL) and the pure answers of       's RT zops (DhRt's deflate half; the inflate half at the run's own state
      block, junk and window grant: I3Init.iW and I4bRun.zstep, Z2Inst's z2_ii / z2_ic at those values; the junk of
      a fresh block is an [mpick], which the refinement names from the machine's memory, implM_pick):
      - deflateInit2: the state (5968 at zlib 1.4, this rt14 copy), the window (2 w_size), prev (2 w_size), head
        (2 hash_size), pending (4 lit_bufsize), in deflate.c's order; deflateEnd frees pending, head, prev, window,
        state;
      - inflateInit2: the state (7176 at zlib 1.4, spec/zmodel/InflateState) and its junk; a bad windowBits frees it again (inflateInit2_ after
        inflateReset2's refusal); inflate: the window (1 << wbits) and its junk at the first call that asks
        (zstep's [inflate_p] leave answer); inflateEnd frees the window if any, then the state;
      - compress2 / uncompress2: zlib's own allocator (zcalloc = malloc(items * size); NULL is Z_MEM_ERROR, which
        the harness's rt_check turns into abort): compress2 is deflateInit at windowBits 15 / memLevel 8 (the five
        blocks, all four after the state attempted, as deflateInit2_ does) and deflateEnd; uncompress2 is the state,
        the 32768-byte window when its run asks ([u2win]), and inflateEnd. Their answers are the pure compress2 of
        DhRt and the parameter [cu] (Z2Cu.z2_cu at the instance; pc-inflate's lemma: junk-independent).
    Open for agreement: [u2win] (from uncompress2_m's allocation log in HarnessKit, pc-inflate's Z2Cu) and whether
    the deflate blocks need picks (the pure deflate model reads no junk). NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Uapi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState
  ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.DhRt
  Core.ZL2.D4dLoop Core.ZL2.D5Compress2 Core.ZL2.I3Init Core.ZL2.I4bRun Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D4d14 Core.ZL2.RtDeflate14.   (* [14] *)
Import ListNotations.
Local Open Scope Z_scope.

(** The harness pointer is GzSt's gptr (                  s3;                      ): Spec/Prog's block and the
    machine address, which malloc picks (GzSt.g_malloc) and the refinement names from the machine. *)
Definition gptr : Type := (Prog.bptr * Z)%type.
Definition gaddr (p : gptr) : Z := snd p.

Section Spec.
Context {CE__ : Ceiling}.
Local Notation St := Prog.PState.
Local Notation MP := (@Monad.M St).
Import Monad.
Local Open Scope mspec_scope.
Local Notation ret := Monad.mret.

(** ** 1. The effects *)

(** malloc(n): Prog's block, then its address, picked; free(p): Prog's free of the block *)
Definition g_malloc_s (n : Z) : MP (option gptr) :=
  r <- Prog.raw_malloc n ;;
  match r with None => ret None | Some b => bs <- Monad.mpick 1 ;; ret (Some (b, hd 0 bs)) end.
Definition g_free_s (p : gptr) : MP unit := Prog.raw_free (fst p).

(** open(name, O_RDONLY): the descriptor, or -1 on an error, as the C function answers (musl's open at         ends
    in __syscall_ret: -1, the errno in errno; r1,           ,                     cure (a)). The harness reads only
    the sign. *)
Definition s_open (name : list Z) : MP Z :=
  a <- Monad.msys (NOpen (map (Z_to_bv 8) name)) dec_open ;;
  ret (match a with SVal v => v | SErr _ => -1 end).

(** read(fd, buf, want) into the harness buffer at its address *)
Definition s_read (fd : Z) (buf : gptr) (want : Z) : MP (option (list Z)) :=
  a <- Monad.msys (NRead fd (gaddr buf) want) (dec_read (gaddr buf) want) ;;
  ret (match a with RdData bs => Some (map bv_unsigned bs) | RdErr _ => None end).

(** (void)close(fd) *)
Definition s_close (fd : Z) : MP unit := _ <- Monad.msys (NClose fd) dec_close ;; ret tt.

(** fstat(fd, &st) and the S_ISREG test: musl's fstat is fstatat(fd, "", st, AT_EMPTY_PATH), whose fstat syscall
    writes the kernel's struct stat into a buffer on fstatat's own stack ([kb], picked: the refinement names it
    from the machine) and copies the members out; st_mode keeps its value.  A refusal answers false; a delivered
    struct stat answers Uapi.stat_is_reg.  EBADF does not decode: musl's fstatat answers it with more syscalls
    (fcntl, then fstatat with AT_EMPTY_PATH, then the /proc/self/fd name), and the harness's descriptors are open. *)
Definition dec_fstat_rt (kb : Z) (rsp : resp) : option bool :=
  match rsp with
  | LinuxProcessSemantics.LinuxProcessSem.State.mkEffectU r [] [] [] [] [] =>
      match errno_of r with
      | Some e => if e =? LinuxProcessSemantics.LinuxProcessSem.State.EBADF then None else Some false
      | None => None
      end
  | LinuxProcessSemantics.LinuxProcessSem.State.mkEffectU r [(a, bs)] [] [] [] [] =>
      if bv_eqb a (Z_to_bv 64 kb) && (bv_unsigned r =? 0) && (Z.of_nat (length bs) =? 128)
      then Some (Uapi.stat_is_reg bs) else None
  | _ => None
  end.

(**         (                     , Fix B): the picked buffer, kept in fstat's access range.  Every fstat arm of
    lps first tests [access_okb] of the buffer: out of the range the answer is -EFAULT, in it the delivery, so two
    junk picks of different classes would answer differently.  The machine's buffer (fstatat's own frame) is in the
    range, and [fstat_kb] keeps an in-range pick ([fstat_kb_id]); an out-of-range pick moves to buffer 0. *)
Definition fstat_kb (kb : list Z) : Z :=
  if LinuxProcessSemantics.LinuxProcessSem.State.access_okb (Z_to_bv 64 (hd 0 kb)) Uapi.STAT_SIZE then hd 0 kb else 0.

Lemma fstat_kb_ok : forall kb,
  LinuxProcessSemantics.LinuxProcessSem.State.access_okb (Z_to_bv 64 (fstat_kb kb)) Uapi.STAT_SIZE = true.
Proof.
  intros kb. unfold fstat_kb.
  destruct (LinuxProcessSemantics.LinuxProcessSem.State.access_okb (Z_to_bv 64 (hd 0 kb)) Uapi.STAT_SIZE) eqn:E;
    [exact E| vm_compute; reflexivity].
Qed.

Lemma fstat_kb_id : forall b,
  LinuxProcessSemantics.LinuxProcessSem.State.access_okb (Z_to_bv 64 b) Uapi.STAT_SIZE = true -> fstat_kb (b :: nil) = b.
Proof. intros b H. unfold fstat_kb. cbn [hd]. rewrite H. reflexivity. Qed.

Definition s_fstat (fd : Z) : MP bool :=
  kb <- Monad.mpick 1 ;;
  a <- Monad.msys (NFstat fd (fstat_kb kb)) (dec_fstat_rt (fstat_kb kb)) ;;
  ret a.

(** getcwd(buf, 2) and the harness's errno test: true exactly when the syscall refused with ERANGE (musl's getcwd
    then answers NULL with errno ERANGE).  Any other refusal, and any delivered string, sends the harness home.
    The buffer [buf] (the harness's frame) is picked: the refinement names it from the machine.  The answers that
    decode are read's at the buffer and the size (Lib/Decode's [dec_read buf 2]): a refusal, or the string's bytes
    written at the buffer, at most 2, with their count as the result. *)
Definition dec_getcwd_rt (buf : Z) (rsp : resp) : option bool :=
  match dec_read buf 2 rsp with
  | Some (RdErr e) => Some (e =? LinuxProcessSemantics.LinuxProcessSem.State.ERANGE)
  | Some (RdData _) => Some false
  | None => None
  end.

Definition s_getcwd : MP bool :=
  buf <- Monad.mpick 1 ;;
  a <- Monad.msys (NGetcwd (hd 0 buf) 2) (dec_getcwd_rt (hd 0 buf)) ;;
  ret a.

Definition reff : rt_eff MP gptr :=
  mkEff MP gptr (fun _ a => ret a) (fun _ _ m f => Monad.mbind m f) (fun _ => Monad.munr) (fun _ => Monad.munr)
        g_malloc_s g_free_s s_open s_read s_close s_fstat s_getcwd.

(** ** 2. The zlib calls *)

(** rt_zalloc(items, size) with n = items * size: malloc(n ? n : 1), abort on NULL *)
Definition zalloc_s (n : Z) : MP gptr :=
  p <- g_malloc_s (if n =? 0 then 1 else n) ;;
  match p with Some q => ret q | None => Monad.munr end.

(** zcalloc(items, size) = malloc(items * size) (zutil.c, sizeof(uInt) > 2) *)
Definition zcalloc_s (n : Z) : MP (option gptr) := g_malloc_s n.

Definition try_free_s (p : option gptr) : MP unit := match p with Some q => g_free_s q | None => ret tt end.

(** deflateInit2_'s windowBits after the format and the 8 -> 9 rule (deflate.c 1.3.1) *)
Definition wb9 (wb : Z) : Z :=
  let w := if wb <? 0 then - wb else if 15 <? wb then wb - 16 else wb in if w =? 8 then 9 else w.

(** sizeof(deflate_state): 5968 at zlib 1.4 (the rt14 tree; 1.3.1 had 5952; 1.4 adds bi_used and slid and moves
    high_water to 5952; spec/zmodel/DeflateState.SIZEOF_deflate_state says the same). rt14 copy only,           s1. *)
Definition SIZEOF_deflate_state : Z := 5968.

(** the five blocks of deflateInit2 at windowBits [wb] and memLevel [ml], in deflate.c's order *)
Definition dsizes (wb ml : Z) : Z * Z * Z * Z * Z :=
  (SIZEOF_deflate_state, 2 * 2 ^ wb9 wb, 2 * 2 ^ wb9 wb, 2 * 2 ^ (ml + 7), 4 * 2 ^ (ml + 6)).

Definition dblk : Type := (gptr * gptr * gptr * gptr * gptr)%type.

Definition dalloc_s (wb ml : Z) : MP dblk :=
  let '(n0, n1, n2, n3, n4) := dsizes wb ml in
  b0 <- zalloc_s n0 ;; b1 <- zalloc_s n1 ;; b2 <- zalloc_s n2 ;; b3 <- zalloc_s n3 ;; b4 <- zalloc_s n4 ;;
  ret (b0, b1, b2, b3, b4).

(** deflateEnd's frees: pending, head, prev, window, state *)
Definition dfree_s (b : dblk) : MP unit :=
  let '(b0, b1, b2, b3, b4) := b in
  g_free_s b4 ;;; g_free_s b3 ;;; g_free_s b2 ;;; g_free_s b1 ;;; g_free_s b0.

(** I3Init.iwb_ok as a test (Z2Inst.iwb_okb's text) *)
Definition iwb_okb (iwb : Z) : bool :=
  (iwb =? 0) || ((8 <=? iwb) && (iwb <=? 15)) || (iwb =? 16) || ((24 <=? iwb) && (iwb <=? 31))
  || ((-15 <=? iwb) && (iwb <=? -8)) || (iwb =? 32) || ((40 <=? iwb) && (iwb <=? 47)).

(** the window this inflate call asks for, if any (zstep's first leave, with no window yet) *)
Definition iask (i : istate gptr) (inb : list Z) (ao fl : Z) : option Z :=
  if negb (izc_ok inb ao) then None
  else match ii_w i with
       | Some _ => None
       | None => snd (inflate_p ivar_ref None (ii_x i) (izc i inb ao) fl)
       end.

(** Z2Inst.z2_ic's answer at a given grant *)
Definition ic_at (i : istate gptr) (inb : list Z) (ao : Z) (a : option (gptr * list Z)) (fl : Z)
    : Z * istate gptr * Z * list Z :=
  let '(i1, used, outb, rc, _) := zstep ivar_ref i inb ao a fl in (rc, i1, used, outb).

Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

Definition rzc_spec : rt_zc MP gptr :=
  mkZc MP gptr (option dblk * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.DSt)
    (istate gptr)
    (* deflateInit2 *)
    (fun lv wb ml stg =>
       let r := rt_dinit lv wb ml stg in
       if fst r =? RZ_OK then b <- dalloc_s wb ml ;; ret (RZ_OK, (Some b, snd r))
       else ret (fst r, (None, snd r)))
    (* deflate *)
    (fun st inb room fl =>
       (* [14] zlib 1.4: the deflate call is the 1.4 RT twin (D4d14.rt_dcall14 over RtDeflate14.deflate) *)
       let '(rc, s', used, outb) := D4d14.rt_dcall14 RtDeflate14.deflate (snd st) inb room fl in ret (rc, (fst st, s'), used, outb))
    (* deflateEnd *)
    (fun st => (match fst st with Some b => dfree_s b | None => ret tt end) ;;; ret (rt_dend (snd st)))
    (fun st => rt_dtin (snd st)) (fun st => rt_dtout (snd st))
    (* inflateInit2 *)
    (fun iwb =>
       p <- zalloc_s SIZEOF_inflate_state ;; j <- Monad.mpick SIZEOF_inflate_state ;;
       if iwb_okb iwb then ret (RZ_OK, iW j p iwb)
       else g_free_s p ;;; ret (-2, iW j p iwb))
    (* inflate *)
    (fun i inb ao fl =>
       match iask i inb ao fl with
       | Some n => w <- zalloc_s n ;; wj <- Monad.mpick n ;; ret (ic_at i inb ao (Some (w, wj)) fl)
       | None => ret (ic_at i inb ao None fl)
       end)
    (* inflateEnd *)
    (fun i => try_free_s (ii_w i) ;;; g_free_s (ii_s i) ;;; ret RZ_OK)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzI.IRealS.i_tin gptr)
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzI.IRealS.i_tout gptr)
    rt_cbound
    (* compress2: deflateInit(level) at 15 / 8, zlib's allocator, deflateEnd *)
    (fun src room lv =>
       (* deflateInit2_ refuses a bad level (after Z_DEFAULT_COMPRESSION -> 6) before it allocates *)
       if negb (lv =? -1) && ((lv <? 0) || (9 <? lv)) then ret (rt_compress2 src room lv) else
       b0 <- zcalloc_s SIZEOF_deflate_state ;;
       match b0 with
       | None => ret (-4, [])
       | Some p0 =>
           let '(_, n1, n2, n3, n4) := dsizes 15 8 in
           b1 <- zcalloc_s n1 ;; b2 <- zcalloc_s n2 ;; b3 <- zcalloc_s n3 ;; b4 <- zcalloc_s n4 ;;
           match b1, b2, b3, b4 with
           | Some p1, Some p2, Some p3, Some p4 => dfree_s (p0, p1, p2, p3, p4) ;;; ret (rt_compress2 src room lv)
           | _, _, _, _ => try_free_s b4 ;;; try_free_s b3 ;;; try_free_s b2 ;;; try_free_s b1 ;;; g_free_s p0 ;;;
                           ret (-4, [])
           end
       end)
    (* uncompress2: inflateInit at 15, the window when the run asks, inflateEnd *)
    (fun src room =>
       s0 <- zcalloc_s SIZEOF_inflate_state ;;
       match s0 with
       | None => ret (-4, [], 0)
       | Some ps =>
           if u2win src room then
             w <- zcalloc_s 32768 ;;
             match w with
             | Some pw => g_free_s pw ;;; g_free_s ps ;;; ret (cu src room)
             | None => g_free_s ps ;;; ret (-4, [], 0)
             end
           else g_free_s ps ;;; ret (cu src room)
       end).

(** the program M2 refines *)
Definition rt_prog_s (fuel : nat) (d : list Z) : MP Z := rt_fuzz_one reff rzc_spec fuel d.

End Spec.
