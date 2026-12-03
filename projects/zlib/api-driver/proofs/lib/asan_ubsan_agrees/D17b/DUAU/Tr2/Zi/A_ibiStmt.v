(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* RETARGET (         ,              ,            's        rules;                found no image literal here):
   - the struct size AddrA.osz_inflate_state -> D17b/DUAU/Tr2/AddrAUo.osz_inflate_state (AddrAU has no struct rows; the row
                 adds to AddrAUo: 7176, the same in r2 DUA AddrA l.14630 and DU AddrU l.1148);
   - A_IBI_RA_ZA keeps its offset: inflateBackInit_ is `equal` to the 11-15 build on the AU pin (ByteCompare archive
              , 203/203 instructions), and the AU listing has the zalloc call `jalr a3` at inflateBackInit_ + 0x138
     (          dis/au-inflateBackInit_.dis);
   - the 11-15 absolute pcs in the comments are removed (symbol + offset only). *)
(* BOTH-image text Both/DUA/Zi/A_ibiStmt.v (b5 (                ), seat of             ,           ), handed in in
                     NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a statement text's twin by conversion: Require lines and the call's return address; the three pieces keep their form (read on the both listing l.122334-      : the same frame, the same register file at the zalloc call, a0 = a5 = -4 on the NULL path)
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*        (arm 24 on ASan, piece (a), r1 STATEMENT           ): inflateBackInit_ on the set-17 dsl ASan image
   (AddrAU.f_inflateBackInit_, 198 instructions there) in the footprint form, cut as pc-inflate's A_iinitStmt cuts
   inflateInit_: machine pieces in evtF, the zalloc hook (A_hookStmt.zalloc_hookA) in implMDA between them. The body
   (                                      ):
   - the prologue (a 48-byte frame: s3, s2, s1, s0, ra at sp - 40 .. sp - 8); the checks: version non-NULL, its first
     byte read through a 1-byte shadow check, stream_size = 112, version[0] = '1', 8 <= windowBits <= 15, strm and
     window non-NULL; msg := NULL; zalloc / zfree non-NULL (the hooks are set), so no defaults; then
     strm->zalloc(opaque, 1, 7176) through `jalr` (ra = + 0x134);
   - NULL: return Z_MEM_ERROR;
   - the state S: strm->state := S; dmax 32768, wbits, wsize = 1 << wbits, window, wnext 0, whave 0, sane 1; return Z_OK.
   Every strm and state access is shadow-checked (8-byte: lbu = 0; 4-byte: lb = 0, else the slow path's compare). The
   post's state cells are ZiBackStmtA.bstate_cellsA's shape with the values inflateBackInit_m sets.
   r1 (             , found proving the walks): the frame cell list covers the whole 48-byte frame, its 8 unwritten
   bytes [sp - 48, sp - 40) as CB 8 jk (A_ibeStmt.abeA_frame's form): without them the epilogue cannot give
   `stk .. lo sp` back. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_IBI : Z := AddrAU.f_inflateBackInit_.
Definition A_IBI_RA_ZA : Z := AddrAU.f_inflateBackInit_ + 0x13c.     (** the ra of strm->zalloc(opaque, 1, 7176) *)
(** sizeof(struct inflate_state) on this image (= ZiBackStmtA.ISTATE_SIZE_A) *)
Definition IBI_STATE_SIZE : Z := AddrAUo.osz_inflate_state.

(** the frame at sp - 48: 8 unwritten bytes, then s3, s2, s1, s0, ra *)
Definition abiA_frame (sp : Z) (m : mem) (jk : list byte) (x1 x8 x9 x18 x19 : word) : Prop :=
  rw_cells psegs m (sp - 48) [CB 8 jk; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

(** the z_stream's fields 48 .. 88: msg, state, zalloc, zfree, opaque *)
Definition abi_strm (msg st zah zfh opq : Z) : list cell :=
  [C8 (wz msg); C8 (wz st); C8 (wz zah); C8 (wz zfh); C8 (wz opq)].

(** the state as inflateBackInit_ leaves it (ZiBackStmtA.bstate_cellsA's layout, brep_layoutA): dmax 32768, wbits,
    wsize = 2 ^ wbits, whave 0, wnext 0, window w, sane 1; the other bytes are the grant's *)
(* zlib 1.4 (                 , STATEMENT EDIT, as ZiBackStmtA.bstate_cellsA): the 1.4 layout with the pad cell jp *)
Definition abi_state_cells (j0 j1 jp j3 j3' j4 : list byte) (wb w : Z) : list cell :=
  [CB 32 j0; C4 (wz 32768); CB 32 j1; C4 (wz wb); C4 (wz (2 ^ wb)); C4 (wz 0); C4 (wz 0); CB 4 jp; C8 (wz w);
   CB 4000 j3; CB 3064 j3'; C4 (wz 1); CB 12 j4].

(** where things lie: the frame on the thread stack in HighMem; the z_stream pv (application memory) apart from it *)
Definition abiA_geo (sp lo pv : Z) : Prop :=
  lo + 48 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 48
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ AddrAU.img_hi <= pv /\ AddrAU.img_hi <= lo.

(** the footprint every piece runs in: the image, the frame, the z_stream and its shadow *)
Definition abiA_fp (RNG : footprint) (sp pv : Z) : Prop :=
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ rng RNG (sp - 48) 48
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14.

Section Stmts.
Context {rc : runConstT}.

(** [abiA_enter]: the prologue, the checks, msg := NULL: at strm->zalloc's entry with a0 = opaque, a1 = 1,
    a2 = 7176, a3 = zalloc, ra = A_IBI_RA_ZA; s0 = SHB, s1 = windowBits, s2 = window, s3 = pv. The version string's
    first byte '1' at VER is read through its 1-byte shadow check (vk = its granule's shadow byte). t0 / a4 .. a7 hold
    scratch values *)
Definition abiA_enter : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (VER vk msg st zah zfh opq wb w : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    abiA_geo sp lo pv -> abiA_fp RNG sp pv ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m (pv + 48) (abi_strm msg st zah zfh opq) -> shz0 psegs m pv 112 ->
    0 <= msg < 2 ^ 64 -> 0 <= st < 2 ^ 64 -> 0 < zah < 2 ^ 64 -> zah mod 2 = 0 -> 0 < zfh < 2 ^ 64 -> 0 <= opq < 2 ^ 64 ->
    8 <= wb <= 15 -> 0 < w < 2 ^ 64 ->
    (* the version string: '1' at VER, its shadow byte vk admits a 1-byte read, both in the footprint *)
    AddrAU.img_lo <= VER < AddrAU.img_hi -> bytes_at psegs m VER [Z_to_bv 8 49] ->
    u8ro psegs m (shadow_of VER) [Z_to_bv 8 vk] -> addr_ok VER vk -> 0 <= vk < 256 ->
    rng RNG VER 1 -> rng RNG (shadow_of VER) 1 ->
    (forall (m' : mem) (jk : list byte) (t0 a4 a5 a6 a7 : word),
       munch [(sp - 40, sp); (pv + 48, pv + 56)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' ->
       stk psegs m' lo (sp - 48) -> abiA_frame sp m' jk x1 x8 x9 x18 x19 ->
       rw_cells psegs m' (pv + 48) (abi_strm 0 st zah zfh opq) -> shz0 psegs m' pv 112 ->
       evtF psegs RNG Q
         (MS (mkR (wz A_IBI_RA_ZA) (wz (sp - 48)) x3 x4 t0 x6 x7 (wz SHB) (wz wb)
                  (wz opq) (wz 1) (wz IBI_STATE_SIZE) (wz zah) a4 a5 a6 a7
                  (wz w) (wz pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz zah) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz wb) (wz w) (wz VER) (wz 112)
               x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz A_IBI) fc None m (seg_rom psegs)).

(** [abiA_za0]: back from strm->zalloc with NULL: the epilogue; return Z_MEM_ERROR (a0 = a5 = -4) *)
Definition abiA_za0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (jk : list byte) (x1 x8 x9 x18 x19 : word)
         (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    abiA_geo sp lo pv -> abiA_fp RNG sp pv ->
    stk psegs m lo (sp - 48) -> mem_inv psegs m -> abiA_frame sp m jk x1 x8 x9 x18 x19 ->
    (stk psegs m lo sp ->
       Q (MS (mkR x1 (wz sp) y3 y4 y5 y6 y7 x8 x9 (wz (-4)) y11 y12 y13 y14 (wz (-4)) y16 y17
                 x18 x19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (wz (sp - 48)) y3 y4 y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (wz A_IBI_RA_ZA) fc None m (seg_rom psegs)).

(** [abiA_zaS]: back from strm->zalloc with the state S (the hook's grant, A + 32): strm->state := S, the state's
    fields (abi_state_cells over the grant's bytes), return Z_OK. s0 .. s3 as abiA_enter left them *)
Definition abiA_zaS : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (st wb w : Z) (body jk : list byte) (x1 x8 x9 x18 x19 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    abiA_geo sp lo pv -> abiA_fp RNG sp pv ->
    stk psegs m lo (sp - 48) -> mem_inv psegs m -> abiA_frame sp m jk x1 x8 x9 x18 x19 ->
    rw_cells psegs m (pv + 56) [C8 (wz st)] -> shz0 psegs m pv 112 ->
    8 <= wb <= 15 -> 0 < w < 2 ^ 64 ->
    (* the state: the grant's 7176 bytes, zero shadow, a block of application memory apart from the stack and the
       z_stream, in the footprint with its shadow.
       zlib 1.4 (                 , STATEMENT EDIT, the     's        of       ; the 1.4 ASan image, inflateBackInit_ + 0x13c .. its end):
       the stores are dmax at S + 32, wbits / wsize / whave / wnext at S + 68 .. S + 84, window at S + 88 and sane at
       S + 7160 (1.3.1: S + 28, S + 56 .. S + 80, S + 7144), so the written groups below are the 1.4 ones *)
    rw_cells psegs m S [CB (Z.to_nat IBI_STATE_SIZE) body] -> shz0 psegs m S IBI_STATE_SIZE ->
    0 < S -> S mod 8 = 0 -> amem_rng S IBI_STATE_SIZE -> AddrAU.img_hi <= S ->
    (S + IBI_STATE_SIZE <= sp - 48 \/ sp <= S) -> (pv + 112 <= S \/ S + IBI_STATE_SIZE <= pv) ->
    rng RNG S IBI_STATE_SIZE -> rng RNG (shadow_of S) (IBI_STATE_SIZE / 8) ->
    (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(pv + 56, pv + 64); (S + 32, S + 36); (S + 68, S + 84); (S + 88, S + 96); (S + 7160, S + 7164)] m m' ->
       wmono psegs m m' ->
       mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (pv + 56) [C8 (wz S)] ->
       (exists j0 j1 jp j3 j3' j4, rw_cells psegs m' S (abi_state_cells j0 j1 jp j3 j3' j4 wb w)) ->
       shz0 psegs m' pv 112 -> shz0 psegs m' S IBI_STATE_SIZE ->
       Q (MS (mkR x1 (wz sp) y3 y4 t0 t1 t2 x8 x9 (wz 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 y20 y21 y22 y23 y24 y25 y26 y27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (wz (sp - 48)) y3 y4 y5 y6 y7 (wz SHB) (wz wb) (wz S) y11 y12 y13 y14 y15 y16 y17
               (wz w) (wz pv) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (wz A_IBI_RA_ZA) fc None m (seg_rom psegs)).
End Stmts.
