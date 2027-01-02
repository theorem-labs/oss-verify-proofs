(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* reloc14 6f0fdef64361d53412ba6d3c5bdf1920 *)
(* BOTH-image text Both/DUA/Zd/A_diStmt.v (b5 (                ), seat of             ,           ), handed in in
                        NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5 (                ), seat of             ,           ): the both twin of                  , NOT built,
   NOT a delivery. Made by                     (rules                       ) from the ASan template; the both
   deflateInit2_ read whole (B l.95414-     ; notes                                   ):
   - the Require lines and module paths of bound texts gain `.Both.`; the image's length <11-15 addr> -> <11-15 addr>;
   - the six return addresses: the state's zalloc + 0x1d4, window + 0x368, prev + 0x3b0, head + 0x3f8, pending_buf
     + 0x484, deflateEnd + 0x654;
   - the frame's layout is the ASan one (176 bytes: nine slots, s11 .. s0, ra): [adiA_frame] keeps its text; THE
     SLOTS' ROLES DIFFER: after the head grant the both frame holds 0: the shadow of S + 112, 8: the shadow of
     S + 8, 16: S + 8, 24: the shadow of S + 96, 32: S + 96, 40: strategy, 48: level, 56: S + 120, 64: strm
     (ASan: 0: S + 132, 8: the shadow of S + 112, 16: the shadow of S + 8, 24: S + 8, 32: the shadow of S + 96);
   - THE REGISTERS' ROLES DIFFER, so every piece is re-stated: s3 = 5968 from the entry to the window's call
     (it is the memset's length), then S + 96, then the shadow of S + 5896; s5 = the shadow of pv + 80; s6 = the
     wrapper, then S + 80, then S + 112; s7 = windowBits AFTER the 8 -> 9 fix-up (the both code does it before
     the state's zalloc; ASan after it), then the shadow of S + 132, then S + 5888; s8 = the shadow of pv + 64,
     then of S + 120; s9 = the shadow of S + 80, then S + 5896;
   - `jal __asan_memset` zeroes the WHOLE grant (a0 = S, a2 = 5968; ASan: S + 8, 5960): [adiA_mfp] and [adiA_sS]
     ask the memset's windows of S and 5968 bytes; the struct's cells after it are the ASan statement's
     (adi_s1 (adi_zbody body) ..: no cell of adi_x reads the grant's first eight bytes);
   - the both code's trap checks need: pv 8-aligned (adiA_geo), S 8-aligned (adiA_sgeo), and in the success piece
     pending_buf + lit_bufsize without wrap: [adiA_ok] GAINS ONE PREMISE, `B + Z.shiftl 1 (ml + 6) < 2 ^ 64`;
   - at the tail jump to deflateReset and at deflateEnd's entry a7 is scratch too (the both code loads a slot
     into it; the ASan code left a7 untouched).
   The comment below is the ASan template's and describes the ASan image. *)
(*              (ASan deflate,                      step 2): deflateInit2_ on the set-16 dsl ASan image (<11-15 addr>,
   562 insns), in the footprint form, cut as pc-inflate's DUA/Zi/A_iinitStmt is: machine pieces in evtF that stop at each
   strm->zalloc hook entry (the arm runs A_hookStmt.zalloc_hookA between them), at deflateEnd's entry on the failure path
   and at deflateReset's entry (the tail jump) on success. The body (partd/dis/a_deflateInit2_.s), on parameters it
   accepts (Deflate.di_bad = false; method is Z_DEFLATED, version "1..." and stream_size 112 as dsl.c passes them):
   - the checks, msg := NULL (the zalloc / zfree defaults skipped: the hooks are set), level / windowBits normalised,
     memLevel, level, strategy and strm spilled to the frame, then zalloc(opaque, 1, 5968);
   - NULL: return Z_MEM_ERROR;
   - the state S: strm->state, s->strm, status INIT, wrap, gzhead NULL, w_bits / w_size / w_mask, hash_bits / hash_size /
     hash_mask / hash_shift, then zalloc(opaque, w_size, 2) (window), zalloc(opaque, w_size, 2) (prev),
     zalloc(opaque, hash_size, 2) (head), high_water 0, lit_bufsize, zalloc(opaque, lit_bufsize, 4) (pending_buf);
   - pending_buf, pending_buf_size; if any of window, prev, head, pending_buf is NULL: status FINISH,
     msg := ERR_MSG(Z_MEM_ERROR), deflateEnd(strm), return Z_MEM_ERROR; else sym_buf, sym_end, level, strategy, method,
     and the tail jump to deflateReset(strm).
   Every strm and state store is shadow-checked (8-byte: lbu = 0; 4-byte: lb = 0 or its slow path). The struct's cells
   are U's DU/Zd/ZdInitRawU forms (di_pieces / di_x / di_s1 .. di_ok, restated here as adi_* without the U image).
   zlib 1.4 (                 ): after the state's zalloc the code calls __asan_memset(S + 8, 0, 5960) and has no
   gzhead store; [adiA_sS] below states that piece with the memset's contract, and the grant's bytes from there
   on are [adi_zbody body]. The later pieces are generic in the grant's bytes and keep their statements. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate.   (* di_bad, di_level, di_wrap, di_wb (qualified) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drStmt.   (* A_DR: deflateReset's entry *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_deStmt.   (* A_DE: deflateEnd's entry *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.

Definition A_DI : Z := AddrAU.f_deflateInit2_.                (** <11-15 addr> *)
Definition A_DI_RA_S : Z := AddrAU.f_deflateInit2_ + 0x1d4.   (** the ra of zalloc(opaque, 1, 5968); B l.95531 *)
(* the both link: `jalr a3` at + 0x1d0, + 0x364, + 0x3ac, + 0x3f4, + 0x480 and `jal deflateEnd` at + 0x650
   (B l.95531,      ,      ,      ,      ,      ) *)
Definition A_DI_RA_W : Z := AddrAU.f_deflateInit2_ + 0x368.   (** the ra of zalloc(opaque, w_size, 2), window *)
Definition A_DI_RA_P : Z := AddrAU.f_deflateInit2_ + 0x3b0.   (** the ra of zalloc(opaque, w_size, 2), prev *)
Definition A_DI_RA_H : Z := AddrAU.f_deflateInit2_ + 0x3f8.   (** the ra of zalloc(opaque, hash_size, 2), head *)
Definition A_DI_RA_B : Z := AddrAU.f_deflateInit2_ + 0x484.   (** the ra of zalloc(opaque, lit_bufsize, 4) *)
Definition A_DI_RA_E : Z := AddrAU.f_deflateInit2_ + 0x654.   (** the ra of deflateEnd(strm) *)
(** sizeof(deflate_state) *)
Definition DI_SIZE : Z := 5968.

(** w_bits after `if (windowBits == 8) windowBits = 9` (Deflate.di_wb9 on the normalised value) *)
Definition adi_wb9 (w : Z) : Z := if w =? 8 then 9 else w.

(** a slice of the grant's bytes (U's ZdInitCellU.sl) *)
Definition sl (b : list byte) (o n : nat) : list byte := firstn n (skipn o b).

(** zlib 1.4 (                 ): the grant's bytes after deflateInit2_'s __asan_memset(S + 8, 0, 5960): its
    first 8 bytes, then zeros *)
Definition adi_zbody (b : list byte) : list byte := firstn 8 b ++ repeat (Z_to_bv 8 0) 5960.

(** the struct's fields as separate pieces of the grant (U's di_pieces): strm 0, status 8, pending_buf 16,
    pending_buf_size 24, wrap 48, gzhead 56, method 72, w_size 80, w_bits 84, w_mask 88, window 96, prev 112, head 120,
    hash_size 132, hash_bits 136, hash_mask 140, hash_shift 144, level 196, strategy 200, sym_buf 5888, lit_bufsize 5896,
    sym_end 5904, high_water 5952, and the runs between them *)
Definition adi_pieces (b : list byte) : list cell :=
  [CB 8 (sl b 0 8); CB 4 (sl b 8 4); CB 4 (sl b 12 4); CB 8 (sl b 16 8); CB 8 (sl b 24 8); CB 16 (sl b 32 16);
   CB 4 (sl b 48 4); CB 4 (sl b 52 4); CB 8 (sl b 56 8); CB 8 (sl b 64 8); CB 1 (sl b 72 1); CB 7 (sl b 73 7);
   CB 4 (sl b 80 4); CB 4 (sl b 84 4); CB 4 (sl b 88 4); CB 4 (sl b 92 4); CB 8 (sl b 96 8); CB 8 (sl b 104 8);
   CB 8 (sl b 112 8); CB 8 (sl b 120 8); CB 4 (sl b 128 4); CB 4 (sl b 132 4); CB 4 (sl b 136 4); CB 4 (sl b 140 4);
   CB 4 (sl b 144 4); CB 48 (sl b 148 48); CB 4 (sl b 196 4); CB 4 (sl b 200 4);
   CB 2804 (sl b 204 2804); CB 2880 (sl b 3008 2880); CB 8 (sl b 5888 8); CB 4 (sl b 5896 4); CB 4 (sl b 5900 4);
   CB 4 (sl b 5904 4); CB 44 (sl b 5908 44); CB 8 (sl b 5952 8); CB 8 (sl b 5960 8)].
(* zlib 1.4 (                 ): the state is 5968 bytes; high_water is at 5952 (it was 5944); the run before it
   grows from 36 to 44 bytes (it now holds bi_used at 5944), and a last 8-byte piece holds slid (5960) and padding *)

(** the struct once the setup stores are done (U's di_x): the status, and the twelve fields stored later *)
Definition adi_x (b : list byte) (pv st wr wb9 ml : Z) (cPB cPBS cMT cWN cPR cHD cLV cSG cSB cLB cSE cHW : cell)
    : list cell :=
  [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st); CB 4 (sl b 12 4); cPB; cPBS; CB 16 (sl b 32 16);
   C4 (Z_to_bv 64 wr); CB 4 (sl b 52 4); C8 (Z_to_bv 64 0); CB 8 (sl b 64 8); cMT; CB 7 (sl b 73 7);
   C4 (Z_to_bv 64 (Z.shiftl 1 wb9)); C4 (Z_to_bv 64 wb9); C4 (Z_to_bv 64 (Z.shiftl 1 wb9 + -1)); CB 4 (sl b 92 4);
   cWN; CB 8 (sl b 104 8); cPR; cHD; CB 4 (sl b 128 4);
   C4 (Z_to_bv 64 (Z.shiftl 1 (ml + 7))); C4 (Z_to_bv 64 (ml + 7)); C4 (Z_to_bv 64 (Z.shiftl 1 (ml + 7) + -1));
   C4 (Z_to_bv 64 ((ml + 9) / 3)); CB 48 (sl b 148 48); cLV; cSG;
   CB 2804 (sl b 204 2804); CB 2880 (sl b 3008 2880); cSB;
   cLB; CB 4 (sl b 5900 4); cSE; CB 44 (sl b 5908 44); cHW; CB 8 (sl b 5960 8)].

Definition adi_s1 (b : list byte) (pv wr wb9 ml : Z) : list cell :=
  adi_x b pv 42 wr wb9 ml (CB 8 (sl b 16 8)) (CB 8 (sl b 24 8)) (CB 1 (sl b 72 1)) (CB 8 (sl b 96 8)) (CB 8 (sl b 112 8))
    (CB 8 (sl b 120 8)) (CB 4 (sl b 196 4)) (CB 4 (sl b 200 4)) (CB 8 (sl b 5888 8)) (CB 4 (sl b 5896 4))
    (CB 4 (sl b 5904 4)) (CB 8 (sl b 5952 8)).
Definition adi_s2 (b : list byte) (pv wr wb9 ml W : Z) : list cell :=
  adi_x b pv 42 wr wb9 ml (CB 8 (sl b 16 8)) (CB 8 (sl b 24 8)) (CB 1 (sl b 72 1)) (C8 (Z_to_bv 64 W)) (CB 8 (sl b 112 8))
    (CB 8 (sl b 120 8)) (CB 4 (sl b 196 4)) (CB 4 (sl b 200 4)) (CB 8 (sl b 5888 8)) (CB 4 (sl b 5896 4))
    (CB 4 (sl b 5904 4)) (CB 8 (sl b 5952 8)).
Definition adi_s3 (b : list byte) (pv wr wb9 ml W P : Z) : list cell :=
  adi_x b pv 42 wr wb9 ml (CB 8 (sl b 16 8)) (CB 8 (sl b 24 8)) (CB 1 (sl b 72 1)) (C8 (Z_to_bv 64 W)) (C8 (Z_to_bv 64 P))
    (CB 8 (sl b 120 8)) (CB 4 (sl b 196 4)) (CB 4 (sl b 200 4)) (CB 8 (sl b 5888 8)) (CB 4 (sl b 5896 4))
    (CB 4 (sl b 5904 4)) (CB 8 (sl b 5952 8)).
Definition adi_s4 (b : list byte) (pv wr wb9 ml W P H : Z) : list cell :=
  adi_x b pv 42 wr wb9 ml (CB 8 (sl b 16 8)) (CB 8 (sl b 24 8)) (CB 1 (sl b 72 1)) (C8 (Z_to_bv 64 W)) (C8 (Z_to_bv 64 P))
    (C8 (Z_to_bv 64 H)) (CB 4 (sl b 196 4)) (CB 4 (sl b 200 4)) (CB 8 (sl b 5888 8)) (C4 (Z_to_bv 64 (Z.shiftl 1 (ml + 6))))
    (CB 4 (sl b 5904 4)) (C8 (Z_to_bv 64 0)).
(** pending_buf / pending_buf_size stored; status [st]: 42, or 666 after the failure store *)
Definition adi_s5 (b : list byte) (pv st wr wb9 ml W P H B : Z) : list cell :=
  adi_x b pv st wr wb9 ml (C8 (Z_to_bv 64 B)) (C8 (Z_to_bv 64 (Z.shiftl 1 (ml + 6) * 4))) (CB 1 (sl b 72 1))
    (C8 (Z_to_bv 64 W)) (C8 (Z_to_bv 64 P)) (C8 (Z_to_bv 64 H)) (CB 4 (sl b 196 4)) (CB 4 (sl b 200 4))
    (CB 8 (sl b 5888 8)) (C4 (Z_to_bv 64 (Z.shiftl 1 (ml + 6)))) (CB 4 (sl b 5904 4)) (C8 (Z_to_bv 64 0)).
(** the struct deflateInit2_ hands to deflateReset *)
Definition adi_ok (b : list byte) (pv wr wb9 ml lv st0 W P H B : Z) : list cell :=
  adi_x b pv 42 wr wb9 ml (C8 (Z_to_bv 64 B)) (C8 (Z_to_bv 64 (Z.shiftl 1 (ml + 6) * 4))) (C1 (Z_to_bv 8 8))
    (C8 (Z_to_bv 64 W)) (C8 (Z_to_bv 64 P)) (C8 (Z_to_bv 64 H)) (C4 (Z_to_bv 64 lv)) (C4 (Z_to_bv 64 st0))
    (C8 (Z_to_bv 64 (B + Z.shiftl 1 (ml + 6)))) (C4 (Z_to_bv 64 (Z.shiftl 1 (ml + 6))))
    (C4 (Z_to_bv 64 ((Z.shiftl 1 (ml + 6) - 1) * 3))) (C8 (Z_to_bv 64 0)).

(** the frame at sp - 176: nine spill slots (0 .. 64), then s11 .. s0 and ra *)
Definition adiA_frame (sp : Z) (m : mem) (c0 c8 c16 c24 c32 c40 c48 c56 c64 : cell)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  rw_cells psegs m (sp - 176) [c0; c8; c16; c24; c32; c40; c48; c56; c64; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23;
                               C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

(** the z_stream's fields 48 .. 88: msg, state, zalloc, zfree, opaque *)
Definition adi_strm (msg st zah zfh opq : Z) : list cell :=
  [C8 (Z_to_bv 64 msg); C8 (Z_to_bv 64 st); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq)].

(** where things lie: the frame on the thread stack in HighMem; the z_stream pv (application memory) apart from it *)
Definition adiA_geo (sp lo pv : Z) : Prop :=
  lo + 176 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 176
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ AddrAU.img_hi <= pv /\ AddrAU.img_hi <= lo.
(** the state S (the hook's grant): application memory apart from the stack and the z_stream *)
Definition adiA_sgeo (sp lo pv S : Z) : Prop :=
  0 < S /\ S mod 8 = 0 /\ amem_rng S DI_SIZE /\ (S + DI_SIZE <= lo \/ sp <= S)
  /\ (pv + 112 <= S \/ S + DI_SIZE <= pv) /\ AddrAU.img_hi <= S.

(** the footprint every piece runs in: the image, the frame, the z_stream and its shadow *)
Definition adiA_fp (RNG : footprint) (sp pv : Z) : Prop :=
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ rng RNG (sp - 176) 176 /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14.
(** and the state with its shadow *)
Definition adiA_sfp (RNG : footprint) (S : Z) : Prop :=
  rng RNG S DI_SIZE /\ rng RNG (shadow_of S) 746.
(** the both image: what the state's __asan_memset(S, 0, 5968) needs beyond the frame (it zeroes the WHOLE grant;
    the ASan code zeroes S + 8 .. S + 5968): its stack window [sp - 176 - AM_STK, sp - 176) on the thread stack in
    HighMem, in the footprint, and the shadow window it checks around S *)
Definition adiA_mgeo (sp lo : Z) : Prop :=
  lo + 176 + AM_STK <= sp /\ HIGHMEM_LO <= sp - 176 - AM_STK.
Definition adiA_mfp (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (sp S : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 176 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG S DI_SIZE.

(** the s-registers between the state's set-up and the window's call, as named in the statements below *)
Section Stmts.
Context {rc : runConstT}.

(** [adiA_enter] (both image): the prologue, the checks on accepted parameters, msg := NULL, the spills: at
    strm->zalloc's entry with a0 = opaque, a1 = 1, a2 = 5968, ra = A_DI_RA_S; s0 = pv + 48, s1 = pv + 64, s3 = 5968,
    s4 = pv + 80, s5 / s8 / s11 the shadow of pv + 80 / pv + 64 / pv + 48, s6 = the wrapper, s7 = windowBits
    normalised AND after the 8 -> 9 fix-up, s10 = SHB; s2 and s9 are still the caller's. The version string's first
    byte '1' at VER is read through its 1-byte shadow check (vk = its granule's shadow byte) (B l.95415-     ). *)
Definition adiA_enter : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (lv wb ml strat VER vk msg st zah zfh opq : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    adiA_geo sp lo pv -> adiA_fp RNG sp pv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) (adi_strm msg st zah zfh opq) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
    0 <= msg < 2 ^ 64 -> 0 <= st < 2 ^ 64 -> 0 < zah < 2 ^ 64 -> zah mod 2 = 0 -> 0 < zfh < 2 ^ 64 -> 0 <= opq < 2 ^ 64 ->
    -2^31 <= lv < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= strat < 2^31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_bad lv 8 wb ml strat = false ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo <= VER < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m VER [Z_to_bv 8 49] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of VER) [Z_to_bv 8 vk] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.addr_ok VER vk -> 0 <= vk < 256 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG VER 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of VER) 1 ->
    (forall (m' : mem) (j0 j8 j16 j24 j32 : list byte) (t2 a6 a7 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 176, sp); (pv + 48, pv + 56)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 176) ->
       adiA_frame sp m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 strat))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_level lv))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 ml)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (pv + 48) (adi_strm 0 st zah zfh opq) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' pv 112 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 A_DI_RA_S) (Z_to_bv 64 (sp - 176)) x3 x4 (Z_to_bv 64 pv) (Z_to_bv 64 zfh) t2
                  (Z_to_bv 64 (pv + 48)) (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 opq) (Z_to_bv 64 1) (Z_to_bv 64 DI_SIZE)
                  (Z_to_bv 64 zah) (Z_to_bv 64 ml) (Z_to_bv 64 strat) a6 a7
                  x18 (Z_to_bv 64 DI_SIZE) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wrap wb)) (Z_to_bv 64 (adi_wb9 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wb wb)))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) x25 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 48))) x28 x29 x30 x31)
             F (Z_to_bv 64 zah) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 lv) (Z_to_bv 64 8)
               (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 strat) (Z_to_bv 64 VER) (Z_to_bv 64 112)
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DI) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** [adiA_s0] (both image): back from the state's zalloc with NULL: the epilogue; return Z_MEM_ERROR
    (B l.95532-     , the epilogue l.95821-     ) *)
Definition adiA_s0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (j0 j8 j16 j24 j32 : list byte) (v40 v48 v56 v64 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
            : word),
    adiA_geo sp lo pv -> adiA_fp RNG sp pv ->
    stk psegs m lo (sp - 176) -> mem_inv psegs m ->
    adiA_frame sp m (CB 8 j0) (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32) (C8 v40) (C8 v48) (C8 v56) (C8 v64)
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    (stk psegs m lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 (-4)) y11 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 176)) y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DI_RA_S) fc None m (seg_rom psegs)).

(** [adiA_sS] (both image): back from the state's zalloc with the grant S (5968 junk bytes [body], zero shadow):
    `jal __asan_memset` with a0 = S, a1 = 0, a2 = 5968 (the length kept in s3) zeroes the WHOLE grant; then
    strm->state (S checked 8-aligned), s->strm and the set-up stores (the windowBits fix-up was done before the
    call: s7 holds [w9]); the spills (slot 8: the shadow of S + 8, slot 16: S + 8, slot 32: S + 132); at
    strm->zalloc's entry for the window with a0 = opaque, a1 = w_size, a2 = 2, ra = A_DI_RA_W; s2 = S, s6 = S + 80,
    s7 / s9 the shadow of S + 132 / S + 80, a5 = S + 8, a6 = S + 132. The memset is mmap-port's contract
    (D6A/CalleeR6a.asan_memset_run6aR): it needs its stack window below the frame (adiA_mgeo, adiA_mfp, the window's
    zero shadow) and the shadow window around S (asan_win), and it leaves the temporaries unknown: t0 - t2, a7 and
    t3 - t6 are fresh at the window's zalloc. The struct's cells are the ASan statement's: no cell of adi_x reads
    the grant's first eight bytes (B l.95532-     ). *)
Definition adiA_sS : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeR6a.asan_memset_run6aR ->
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (st zah zfh opq wr w9 ml strat lv : Z) (body j0 j8 j16 j24 j32 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y25 y28 y29 y30 y31 : word),
    adiA_geo sp lo pv -> adiA_fp RNG sp pv -> adiA_sgeo sp lo pv S -> adiA_sfp RNG S ->
    adiA_mgeo sp lo -> adiA_mfp RNG sp S ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 176) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 176) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK ->
    adiA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 strat)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 lv))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 ml)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) (adi_strm 0 st zah zfh opq) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat DI_SIZE) body] -> length body = Z.to_nat DI_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S DI_SIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m S DI_SIZE ->
    0 <= st < 2 ^ 64 -> 0 < zah < 2 ^ 64 -> zah mod 2 = 0 -> 0 <= opq < 2 ^ 64 ->
    0 <= wr <= 2 -> 9 <= w9 <= 15 -> 1 <= ml <= 9 ->
    (forall (m' : mem) (a4 t0 t1 t2 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 176 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, sp); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 176 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 176)); (pv + 56, pv + 64);
              (S, S + DI_SIZE)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 176) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (sp - 176) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK ->
       adiA_frame sp m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 8))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j24)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 132))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 strat)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 lv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 ml)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (pv + 48) (adi_strm 0 S zah zfh opq) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' pv 112 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S (adi_s1 (adi_zbody body) pv wr w9 ml) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S DI_SIZE ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 A_DI_RA_W) (Z_to_bv 64 (sp - 176)) y3 y4 t0 t1 t2 (Z_to_bv 64 (pv + 48))
                  (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 opq) (Z_to_bv 64 (Z.shiftl 1 w9)) (Z_to_bv 64 2)
                  (Z_to_bv 64 zah) a4 (Z_to_bv 64 (S + 8)) (Z_to_bv 64 (S + 132)) a7
                  (Z_to_bv 64 S) (Z_to_bv 64 DI_SIZE) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (S + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 132))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64)))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 80))) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 48))) t3 t4 t5 t6)
             F (Z_to_bv 64 zah) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 176)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 48)) (Z_to_bv 64 (pv + 64))
               (Z_to_bv 64 S) y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 DI_SIZE) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) (Z_to_bv 64 wr)
               (Z_to_bv 64 w9) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) y25 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 48))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DI_RA_S) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** [adiA_w] (both image): back from the window's zalloc with W (NULL or not): s3 := S + 96, window := W, the
    spill of the shadow of S + 96 (slot 24); at strm->zalloc's entry for prev with a0 = opaque, a1 = w_size (read
    back from the state), a2 = 2, ra = A_DI_RA_P (B l.95633-     ) *)
Definition adiA_w : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh opq wr w9 ml strat lv W : Z) (body j0 j24 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y22 y23 y28 y29 y30 y31 : word),
    adiA_geo sp lo pv -> adiA_fp RNG sp pv -> adiA_sgeo sp lo pv S -> adiA_sfp RNG S ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 176) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    adiA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 8))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j24)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 132))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 strat)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 lv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 ml))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) (adi_strm 0 S zah zfh opq) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S (adi_s1 body pv wr w9 ml) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S DI_SIZE ->
    0 < zah < 2 ^ 64 -> zah mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 9 <= w9 <= 15 -> 1 <= ml <= 9 -> 0 <= W < 2 ^ 64 ->
    (forall (m' : mem),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 176, sp); (S + 96, S + 104)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 176) ->
       adiA_frame sp m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 8)))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 96)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 132))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 strat))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 lv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 ml)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (pv + 48) (adi_strm 0 S zah zfh opq) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' pv 112 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S (adi_s2 body pv wr w9 ml W) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S DI_SIZE ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 A_DI_RA_P) (Z_to_bv 64 (sp - 176)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 48))
                  (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 opq) (Z_to_bv 64 (Z.shiftl 1 w9)) (Z_to_bv 64 2)
                  (Z_to_bv 64 zah) y14 y15 y16 y17
                  (Z_to_bv 64 S) (Z_to_bv 64 (S + 96)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
                  y22 y23 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 80))) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 48))) y28 y29 y30 y31)
             F (Z_to_bv 64 zah) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 176)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 48)) (Z_to_bv 64 (pv + 64))
               (Z_to_bv 64 W) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 S) y19 (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) y22 y23
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 80))) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 48))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DI_RA_W) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** [adiA_p] (both image): back from prev's zalloc with P: s6 := S + 112, prev := P, the spill of the shadow of
    S + 112 (slot 0); at strm->zalloc's entry for head with a0 = opaque, a1 = hash_size (read back from the state;
    its 4-byte shadow through s7), a2 = 2, ra = A_DI_RA_H (B l.95651-     ) *)
Definition adiA_p : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh opq wr w9 ml strat lv W P : Z) (body j0 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y22 y25 y28 y29 y30 y31 : word),
    adiA_geo sp lo pv -> adiA_fp RNG sp pv -> adiA_sgeo sp lo pv S -> adiA_sfp RNG S ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 176) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    adiA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 8)))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 96)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 132))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 strat)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 lv))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 ml)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) (adi_strm 0 S zah zfh opq) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S (adi_s2 body pv wr w9 ml W) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S DI_SIZE ->
    0 < zah < 2 ^ 64 -> zah mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 9 <= w9 <= 15 -> 1 <= ml <= 9 -> 0 <= P < 2 ^ 64 ->
    (forall (m' : mem),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 176, sp); (S + 112, S + 120)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 176) ->
       adiA_frame sp m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 112)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8))))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 8))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 96)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 132)))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 strat)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 lv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 ml)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (pv + 48) (adi_strm 0 S zah zfh opq) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' pv 112 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S (adi_s3 body pv wr w9 ml W P) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S DI_SIZE ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 A_DI_RA_H) (Z_to_bv 64 (sp - 176)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 48))
                  (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 opq) (Z_to_bv 64 (Z.shiftl 1 (ml + 7))) (Z_to_bv 64 2)
                  (Z_to_bv 64 zah) y14 y15 y16 y17
                  (Z_to_bv 64 S) y19 (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (S + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 132))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) y25
                  (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 48))) y28 y29 y30 y31)
             F (Z_to_bv 64 zah) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 176)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 48)) (Z_to_bv 64 (pv + 64))
               (Z_to_bv 64 P) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 S) y19 (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) y22
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 132))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) y25 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 48))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DI_RA_P) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** [adiA_h] (both image): back from head's zalloc with H: the spill of s3 = S + 96 (slot 32, over S + 132),
    head := H, high_water := 0, lit_bufsize, the spill of S + 120 (slot 56, over memLevel's); at strm->zalloc's
    entry for pending_buf with a0 = opaque, a1 = lit_bufsize, a2 = 4, a4 = the shadow of S + 120, ra = A_DI_RA_B;
    s3 = the shadow of S + 5896, s7 = S + 5888, s8 = the shadow of S + 120, s9 = S + 5896 (B l.95669-     ) *)
Definition adiA_h : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh opq wr w9 ml strat lv W P H : Z) (body : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y22 y23 y25 y28 y29 y30 y31 : word),
    adiA_geo sp lo pv -> adiA_fp RNG sp pv -> adiA_sgeo sp lo pv S -> adiA_sfp RNG S ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 176) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    adiA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 112)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8))))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 8))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 96)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 132)))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 strat)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 lv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 ml)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) (adi_strm 0 S zah zfh opq) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S (adi_s3 body pv wr w9 ml W P) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S DI_SIZE ->
    0 < zah < 2 ^ 64 -> zah mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 9 <= w9 <= 15 -> 1 <= ml <= 9 -> 0 <= H < 2 ^ 64 ->
    (forall (m' : mem),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 176, sp); (S + 120, S + 128); (S + 5896, S + 5900); (S + 5952, S + 5960)] m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 176) ->
       adiA_frame sp m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 112)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8))))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 8))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 96)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 96)))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 strat)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 lv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 120))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (pv + 48) (adi_strm 0 S zah zfh opq) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' pv 112 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S (adi_s4 body pv wr w9 ml W P H) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S DI_SIZE ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 A_DI_RA_B) (Z_to_bv 64 (sp - 176)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 48))
                  (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 opq) (Z_to_bv 64 (Z.shiftl 1 (ml + 6))) (Z_to_bv 64 4)
                  (Z_to_bv 64 zah) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 120))) y15 y16 y17
                  (Z_to_bv 64 S) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 5896))) (Z_to_bv 64 (pv + 80))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) y22
                  (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 120))) (Z_to_bv 64 (S + 5896))
                  (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 48))) y28 y29 y30 y31)
             F (Z_to_bv 64 zah) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 176)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 48)) (Z_to_bv 64 (pv + 64))
               (Z_to_bv 64 H) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 S) (Z_to_bv 64 (S + 96)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) y22 y23
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) y25 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 48)))
               y28 y29 y30 y31)
          F (Z_to_bv 64 A_DI_RA_H) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** the both frame after pending_buf's zalloc, shared by [adiA_ok] and [adiA_fail]: every slot is written *)
Definition adiA_bframe (sp S strat lv pv : Z) (m : mem) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    : Prop :=
  adiA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 112)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8))))
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 8))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 96)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 96)))
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 strat)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 lv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 120))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv))
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27.

(** [adiA_ok] (both image): back from pending_buf's zalloc with B, all four buffers present: pending_buf,
    pending_buf_size, sym_buf (the both code traps if pending_buf + lit_bufsize wraps: the premise on B), sym_end,
    level, strategy, method; the epilogue and the tail jump to deflateReset(strm); a1 .. a7 are scratch there
    (B l.95704-     ) *)
Definition adiA_ok : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh opq wr w9 ml strat lv W P H B : Z) (body : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y20 y21 y27 y28 y29 y30 y31 : word),
    adiA_geo sp lo pv -> adiA_fp RNG sp pv -> adiA_sgeo sp lo pv S -> adiA_sfp RNG S ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 176) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    adiA_bframe sp S strat lv pv m x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) (adi_strm 0 S zah zfh opq) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S (adi_s4 body pv wr w9 ml W P H) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S DI_SIZE ->
    1 <= ml <= 9 -> 0 < W < 2 ^ 64 -> 0 < P < 2 ^ 64 -> 0 < H < 2 ^ 64 -> 0 < B < 2 ^ 64 ->
    B + Z.shiftl 1 (ml + 6) < 2 ^ 64 ->
    (forall (m' : mem) (a1 a2 a3 a4 a5 a6 a7 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(S + 16, S + 32); (S + 72, S + 73); (S + 196, S + 204); (S + 5888, S + 5896); (S + 5904, S + 5908)]
         m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (pv + 48) (adi_strm 0 S zah zfh opq) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' pv 112 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S (adi_ok body pv wr w9 ml lv strat W P H B) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S DI_SIZE ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_drStmt.A_DR) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 176)) y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 B) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 S) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 5896))) y20 y21 (Z_to_bv 64 (S + 112))
               (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 120))) (Z_to_bv 64 (S + 5896)) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
               y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DI_RA_B) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** [adiA_fail] (both image): the same with one of the four buffers NULL: pending_buf, pending_buf_size,
    status := FINISH (through the slots 8 / 16), msg := ERR_MSG(Z_MEM_ERROR) = z_errmsg[6] (through the GOT slot of
    z_errmsg and the table's entry, both image words); at deflateEnd's entry with a0 = strm, ra = A_DI_RA_E;
    a1 .. a7 are scratch there (B l.95704-     , l.95800-     ) *)
Definition adiA_fail : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh opq wr w9 ml strat lv W P H B emsg : Z) (body : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y20 y21 y28 y29 y30 y31 : word),
    adiA_geo sp lo pv -> adiA_fp RNG sp pv -> adiA_sgeo sp lo pv S -> adiA_sfp RNG S ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 176) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    adiA_bframe sp S strat lv pv m x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) (adi_strm 0 S zah zfh opq) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S (adi_s4 body pv wr w9 ml W P H) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S DI_SIZE ->
    (* z_errmsg's GOT slot is a_deflateInit2__2 in the both address module too (<11-15 addr>; `ld a2,1992(a1)` at
       B l.95804) *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.ro_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_deflateInit2__2 [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.ro_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 emsg)] -> 0 <= emsg < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 48) 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 48)) 1 ->
    1 <= ml <= 9 -> 0 <= W < 2 ^ 64 -> 0 <= P < 2 ^ 64 -> 0 <= H < 2 ^ 64 -> 0 <= B < 2 ^ 64 ->
    (W = 0 \/ P = 0 \/ H = 0 \/ B = 0) ->
    (forall (m' : mem) (a1 a2 a3 a4 a5 a6 a7 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(S + 8, S + 12); (S + 16, S + 32); (pv + 48, pv + 56)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 176) ->
       adiA_bframe sp S strat lv pv m' x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (pv + 48) (adi_strm emsg S zah zfh opq) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' pv 112 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S (adi_s5 body pv 666 wr w9 ml W P H B) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S DI_SIZE ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 A_DI_RA_E) (Z_to_bv 64 (sp - 176)) y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 pv)
                  a1 a2 a3 a4 a5 a6 a7
                  (Z_to_bv 64 S) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 5896))) y20 y21 (Z_to_bv 64 (S + 112))
                  (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 120))) (Z_to_bv 64 (S + 5896))
                  (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 48))) y28 y29 y30 y31)
             F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_deStmt.A_DE) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 176)) y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 B) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 S) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 5896))) y20 y21 (Z_to_bv 64 (S + 112))
               (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 120))) (Z_to_bv 64 (S + 5896)) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 48))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DI_RA_B) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** [adiA_fret] (both image): back from deflateEnd on the failure path: the epilogue; return Z_MEM_ERROR
    (B l.95820-     ) *)
Definition adiA_fret : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (v0 v8 v16 v24 v32 v40 v48 v56 v64 : word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30
            y31 : word),
    adiA_geo sp lo pv -> adiA_fp RNG sp pv ->
    stk psegs m lo (sp - 176) -> mem_inv psegs m ->
    adiA_frame sp m (C8 v0) (C8 v8) (C8 v16) (C8 v24) (C8 v32) (C8 v40) (C8 v48) (C8 v56) (C8 v64)
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    (stk psegs m lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 (-4)) y11 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 176)) y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DI_RA_E) fc None m (seg_rom psegs)).

End Stmts.
