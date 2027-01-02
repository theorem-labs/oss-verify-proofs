(*                          (            ,        row 33): r2 port of         D17b/DUA/Zd/A_dcStmt.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dcStmt. *)
(*         (ASan arm 12's DCOPY, layer A, r0           ;          ): deflateCopy(dest = pd, source = pv) on the dsl
   ASan image, in the footprint form, cut as             's DUA/Zd/A_diStmt is: machine pieces in evtF that stop at
   each zalloc / zfree hook entry (the arm runs A_hookStmt's hooks between them) and at the returns; the
   __asan_memcpy calls run inside the pieces (D6A.CalleeR6a.asan_memcpy_run6aR, A_uwbodyF.amcR).
   zlib 1.4 (                 ; read in the 1.4 ASan link, AddrA.f_deflateCopy, 634 instructions;                   
   lists the whole function,                   the lines of these pieces). The 1.4 body, on a legal source:
   - the frame (208 bytes: thirteen spill slots 0 .. 96, then s11 .. s0 and ra), dest <> NULL, the inline
     deflateStateCheck on the source, dest and source spilled (slots 96 / 80), then zalloc(opaque, 1, 5968) through
     the SOURCE's hook ([adcA_enter]);
   - NULL: dest->state := NULL, return Z_MEM_ERROR ([adcA_s0]);
   - the copy NS: memcpy(NS, S, 5968), the source state spilled (slot 48), then zalloc(opaque, w_size, 2) for
     the window ([adcA_sS]);
   - the three results stored in the copy as they come, each followed by the next zalloc: prev (w_size items
     of 2), head (hash_size items of 2), pending_buf (lit_bufsize items of 4) ([adcA_w], [adcA_p], [adcA_h]);
   - a NULL among the four buffers: pending_buf, head, prev, window (each when not NULL) and the copy go to the
     SOURCE's zfree, then dest->state := NULL, return Z_MEM_ERROR ([adcA_fail], [adcA_fH], [adcA_fP],
     [adcA_fW], [adcA_fS], [adcA_fret]; 1.3.1: deflateEnd(dest));
   - all four present: memcpy(dest, source, 112), dest->state, NS->strm, the five partial copies (the window's
     first high_water bytes, 2 * adc_pn prev bytes, 2 * hash_size head bytes, the pending and the sym_next
     bytes), pending_out rebased, sym_buf, the three dyn_tree pointers, return Z_OK ([adcA_ok]; its seven
     cuts are A_dcOkStmt's).
   1.3.1 copied the z_stream first and allocated through dest's copied hooks; 1.4 writes dest only at the end (and
   dest->state := NULL on a failure). Every field access is shadow-checked. The struct's cells are A_dcCells'. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Zd Require Import A_dcCells.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
#[local] Abbreviation asan_win := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win.
#[local] Abbreviation win_shad_rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng.

Definition A_DC : Z := AddrA.f_deflateCopy.
(** the return addresses of the hook calls, in the 1.4 link: `jalr a3` at + 0x194, + 0x1e4, + 0x234, + 0x28c, + 0x2f8 *)
Definition A_DC_RA_S : Z := AddrA.f_deflateCopy + 0x198.     (** the ra of zalloc(opaque, 1, 5968) *)
Definition A_DC_RA_W : Z := AddrA.f_deflateCopy + 0x1e8.     (** the ra of zalloc(opaque, w_size, 2), window *)
Definition A_DC_RA_P : Z := AddrA.f_deflateCopy + 0x238.     (** the ra of zalloc(opaque, w_size, 2), prev *)
Definition A_DC_RA_H : Z := AddrA.f_deflateCopy + 0x290.     (** the ra of zalloc(opaque, hash_size, 2), head *)
Definition A_DC_RA_B : Z := AddrA.f_deflateCopy + 0x2fc.     (** the ra of zalloc(opaque, lit_bufsize, 4) *)
(** zlib 1.4: the return addresses of the failure path's zfree calls (`jalr` at + 0x630, + 0x660, + 0x68c, + 0x6bc,
    + 0x6dc of the 1.4 link): pending_buf, head, prev, window, the state *)
Definition A_DC_RA_FB : Z := AddrA.f_deflateCopy + 0x634.
Definition A_DC_RA_FH : Z := AddrA.f_deflateCopy + 0x664.
Definition A_DC_RA_FP : Z := AddrA.f_deflateCopy + 0x690.
Definition A_DC_RA_FW : Z := AddrA.f_deflateCopy + 0x6c0.
Definition A_DC_RA_FS : Z := AddrA.f_deflateCopy + 0x6e0.
(** sizeof(deflate_state) *)
Definition DC_SIZE : Z := 5968.

(** the legal statuses deflateStateCheck accepts (U's ZdRawU.dstatus_ok) *)
Definition adc_status_ok (st : Z) : Prop := In st [42; 57; 69; 73; 91; 103; 113; 666].

(** zlib 1.4: the frame at sp - 208: thirteen spill slots (0 .. 96), then s11 .. s0 and ra *)
Definition adcA_frame (sp : Z) (m : mem) (c0 c8 c16 c24 c32 c40 c48 c56 c64 c72 c80 c88 c96 : cell)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  rw_cells psegs m (sp - 208) [c0; c8; c16; c24; c32; c40; c48; c56; c64; c72; c80; c88; c96; C8 x27; C8 x26; C8 x25;
                               C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

(** where things lie: the frame and the memcpy window below it on the thread stack in HighMem; the two z_streams
    (application memory) apart from the stack and from each other *)
Definition adcA_geo (sp lo pv pd : Z) : Prop :=
  lo + 208 + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 208 - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv) /\ AddrA.img_hi <= pv
  /\ 0 < pd /\ pd mod 8 = 0 /\ amem_rng pd 112 /\ (pd + 112 <= lo \/ sp <= pd) /\ AddrA.img_hi <= pd
  /\ (pd + 112 <= pv \/ pv + 112 <= pd) /\ AddrA.img_hi <= lo.
(** a struct of 5968 bytes (the source's S, the copy's NS): application memory apart from the stack and the z_streams *)
Definition adcA_sgeo (sp lo pv pd S : Z) : Prop :=
  0 < S /\ S mod 8 = 0 /\ amem_rng S DC_SIZE /\ (S + DC_SIZE <= lo \/ sp <= S) /\ AddrA.img_hi <= S
  /\ (pv + 112 <= S \/ S + DC_SIZE <= pv) /\ (pd + 112 <= S \/ S + DC_SIZE <= pd).

(** the footprint every piece runs in: the image, the frame with the memcpy window, the two z_streams with their
    shadow and their memcpy shadow windows *)
Definition adcA_fp (RNG : footprint) (sp pv pd : Z) : Prop :=
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG (sp - 208 - AM_STK) (208 + AM_STK)
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14 /\ rng RNG pd 112 /\ rng RNG (shadow_of pd) 14
  /\ win_shad_rng RNG pv 112 /\ win_shad_rng RNG pd 112.

(** the two structs' footprint (the source S, the copy NS) with their shadow and memcpy shadow windows *)
Definition adcA_sfp (RNG : footprint) (S NS : Z) : Prop :=
  rng RNG S DC_SIZE /\ rng RNG (shadow_of S) 746 /\ rng RNG NS DC_SIZE /\ rng RNG (shadow_of NS) 746
  /\ win_shad_rng RNG S DC_SIZE /\ win_shad_rng RNG NS DC_SIZE.

(** ** zlib 1.4: the success piece [adcA_ok] and its premises.
    The number of prev entries deflateCopy copies (+ 0x40c .. + 0x484 of the 1.4 link): w_size when the source has slid,
    or when the 32-bit strstart - insert is negative or above w_size (the compare is unsigned); else strstart - insert.
    The slid test reads the 4 bytes the code loads (c_sld c mod 2^32; Api14.dcopy14_prev_n tests
    wrap32 (ds_slid s)), so no range is asked of c_sld (                 ) *)
Definition adc_pn (c : dcs) : Z :=
  if (c_sld c mod 2^32 =? 0) && (0 <=? c_ss c - c_ins c) && (c_ss c - c_ins c <=? c_ws c) then c_ss c - c_ins c else c_ws c.

(** two ranges apart; a range off the thread stack's live part *)
Definition adc_ap (a n b k : Z) : Prop := a + n <= b \/ b + k <= a.
Definition adc_off (sp lo X n : Z) : Prop := X + n <= lo \/ sp <= X.
(** one of the copy's four buffers, whole: application memory above the image, off the stack *)
Definition adcA_buf (sp lo X n : Z) : Prop := 0 < X /\ amem_rng X n /\ adc_off sp lo X n /\ AddrA.img_hi <= X.
(** one copied run: [n] bytes from [src] (the source's buffer) to [dst] (in the copy's buffer); n may be 0 *)
Definition adcA_run (RNG : footprint) (sp lo src dst n : Z) : Prop :=
  0 < src /\ amem_rng src n /\ adc_off sp lo src n /\ rng RNG src n /\ rng RNG dst n
  /\ (0 < n -> win_shad_rng RNG src n /\ win_shad_rng RNG dst n).
(** its facts that name the memory: asked only of a run that is not empty *)
Definition adcA_runM (m : mem) (src dst n : Z) : Prop :=
  0 < n -> shz0 psegs m src n /\ shz0 psegs m dst n /\ asan_win m src n /\ asan_win m dst n.
(** the four buffers apart from the two structs, from dest's z_stream and from each other *)
Definition adcA_bufap (pd S NS W P HH B : Z) (c : dcs) : Prop :=
  adc_ap W (2 * c_ws c) NS DC_SIZE
  /\ adc_ap W (2 * c_ws c) pd 112
  /\ adc_ap W (2 * c_ws c) S DC_SIZE
  /\ adc_ap P (2 * c_ws c) NS DC_SIZE
  /\ adc_ap P (2 * c_ws c) pd 112
  /\ adc_ap P (2 * c_ws c) S DC_SIZE
  /\ adc_ap HH (2 * c_hs c) NS DC_SIZE
  /\ adc_ap HH (2 * c_hs c) pd 112
  /\ adc_ap HH (2 * c_hs c) S DC_SIZE
  /\ adc_ap B (4 * c_lb c) NS DC_SIZE
  /\ adc_ap B (4 * c_lb c) pd 112
  /\ adc_ap B (4 * c_lb c) S DC_SIZE
  /\ adc_ap W (2 * c_ws c) P (2 * c_ws c)
  /\ adc_ap W (2 * c_ws c) HH (2 * c_hs c)
  /\ adc_ap W (2 * c_ws c) B (4 * c_lb c)
  /\ adc_ap P (2 * c_ws c) HH (2 * c_hs c)
  /\ adc_ap P (2 * c_ws c) B (4 * c_lb c)
  /\ adc_ap HH (2 * c_hs c) B (4 * c_lb c).
(** a source run apart from everything the piece writes *)
Definition adcA_far (a n pd NS W P HH B : Z) (c : dcs) : Prop :=
  adc_ap a n NS DC_SIZE /\ adc_ap a n pd 112 /\ adc_ap a n W (2 * c_ws c) /\ adc_ap a n P (2 * c_ws c)
  /\ adc_ap a n HH (2 * c_hs c) /\ adc_ap a n B (4 * c_lb c).

(** the premises that do not name the memory: the geometry of adcA_sS, the fields' ranges (high_water within the
    window, the pending bytes and the symbols within pending_buf), the four buffers, the five runs *)
Definition adcA_okS (RNG : footprint) (sp lo pv pd S NS W P HH B : Z) (c : dcs) : Prop :=
  adcA_geo sp lo pv pd /\ adcA_sgeo sp lo pv pd S /\ adcA_sgeo sp lo pv pd NS
  /\ (NS + DC_SIZE <= S \/ S + DC_SIZE <= NS) /\ adcA_fp RNG sp pv pd /\ adcA_sfp RNG S NS
  /\ (0 <= c_ws c < 2^30 /\ 0 <= c_hs c < 2^30 /\ 0 <= c_lb c < 2^29 /\ 0 <= c_ss c < 2^31 /\ 0 <= c_ins c < 2^31
      /\ 0 <= c_sn c < 2^32 /\ 0 <= c_hw c <= 2 * c_ws c /\ 0 <= c_pn c
      /\ 0 <= c_pb c <= c_po c /\ c_po c - c_pb c + c_pn c <= 4 * c_lb c /\ c_lb c + c_sn c <= 4 * c_lb c)
  /\ adcA_buf sp lo W (2 * c_ws c) /\ adcA_buf sp lo P (2 * c_ws c) /\ adcA_buf sp lo HH (2 * c_hs c) /\ adcA_buf sp lo B (4 * c_lb c)
  /\ adcA_run RNG sp lo (c_win c) (W) (c_hw c)
  /\ adcA_run RNG sp lo (c_prv c) (P) (2 * adc_pn c)
  /\ adcA_run RNG sp lo (c_hd c) (HH) (2 * c_hs c)
  /\ adcA_run RNG sp lo (c_po c) (B + (c_po c - c_pb c)) (c_pn c)
  /\ adcA_run RNG sp lo (c_sb c) (B + c_lb c) (c_sn c)
  /\ adcA_bufap pd S NS W P HH B c
  /\ adcA_far (c_win c) (c_hw c) pd NS W P HH B c
  /\ adcA_far (c_prv c) (2 * adc_pn c) pd NS W P HH B c
  /\ adcA_far (c_hd c) (2 * c_hs c) pd NS W P HH B c
  /\ adcA_far (c_po c) (c_pn c) pd NS W P HH B c
  /\ adcA_far (c_sb c) (c_sn c) pd NS W P HH B c.

(** the premises about the memory [m0] at the piece's entry: the stack, the runtime cells, the frame as adcA_h left
    it, the source's z_stream and struct, the shadows, the source's five runs, the four buffers as granted *)
Definition adcA_ok0 (m0 : mem) (sp lo pv pd S NS W P HH B za zf opq : Z) (c : dcs)
    (z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  stk psegs m0 lo (sp - 208) /\ rt_cellsA m0
  /\ adcA_frame sp m0 (CB 8 j0) (C8 (Z_to_bv 64 (NS + 5896))) (C8 (Z_to_bv 64 (shadow_of (NS + 132))))
       (C8 (Z_to_bv 64 (shadow_of (NS + 5896)))) (C8 (Z_to_bv 64 (NS + 5888))) (C8 (Z_to_bv 64 (shadow_of (NS + 80))))
       (C8 (Z_to_bv 64 S)) (C8 (Z_to_bv 64 (NS + 80))) (C8 (Z_to_bv 64 (NS + 132)))
       (C8 (Z_to_bv 64 (shadow_of (NS + 120)))) (C8 (Z_to_bv 64 pv)) (C8 (Z_to_bv 64 (shadow_of (NS + 96))))
       (C8 (Z_to_bv 64 pd)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
  /\ rw_cells psegs m0 pv (zs_cellsA z0 S za zf opq z1) /\ shz0 psegs m0 pv 112 /\ asan_win m0 pv 112
  /\ shz0 psegs m0 pd 112 /\ asan_win m0 pd 112
  /\ rw_cells psegs m0 S (dc_cells c) /\ shz0 psegs m0 S DC_SIZE /\ shz0 psegs m0 NS DC_SIZE
  /\ rw_cells psegs m0 (c_win c) [CB (Z.to_nat (c_hw c)) wsrc]
  /\ rw_cells psegs m0 (c_prv c) [CB (Z.to_nat (2 * adc_pn c)) psrc]
  /\ rw_cells psegs m0 (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hsrc]
  /\ rw_cells psegs m0 (c_po c) [CB (Z.to_nat (c_pn c)) bsrc]
  /\ rw_cells psegs m0 (c_sb c) [CB (Z.to_nat (c_sn c)) ysrc]
  /\ rw_cells psegs m0 W [CB (Z.to_nat (2 * c_ws c)) jw]
  /\ rw_cells psegs m0 P [CB (Z.to_nat (2 * c_ws c)) jp]
  /\ rw_cells psegs m0 HH [CB (Z.to_nat (2 * c_hs c)) jh]
  /\ rw_cells psegs m0 B [CB (Z.to_nat (4 * c_lb c)) jb]
  /\ adcA_runM m0 (c_win c) (W) (c_hw c)
  /\ adcA_runM m0 (c_prv c) (P) (2 * adc_pn c)
  /\ adcA_runM m0 (c_hd c) (HH) (2 * c_hs c)
  /\ adcA_runM m0 (c_po c) (B + (c_po c - c_pb c)) (c_pn c)
  /\ adcA_runM m0 (c_sb c) (B + c_lb c) (c_sn c).

Section Stmts.
Context {rc : runConstT}.

(** [adcA_enter] (zlib 1.4): the prologue, dest <> NULL, the source's checks, dest and source spilled to the frame's
    slots 96 / 80: at the SOURCE's zalloc entry with a0 = opaque, a1 = 1, a2 = 5968, ra = A_DC_RA_S; s1 = SHB,
    s2 = pv + 72 and s6 its shadow, s3 = pv + 80 and s4 its shadow, s5 = 5968, s7 = S, s11 = pv + 64 and s9 its
    shadow. Only the frame is written (1.3.1 copied the z_stream to dest here). *)
Definition adcA_enter : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf opq : Z) (z0 z1 : list byte) (c : dcs)
         (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
            : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd S -> adcA_fp RNG sp pv pd -> rng RNG S 16 -> rng RNG (shadow_of S) 2 ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m pv (zs_cellsA z0 S za zf opq z1) -> shz0 psegs m pv 112 ->
    rw_cells psegs m S (dc_cells c) -> c_strm c = pv -> adc_status_ok (c_st c) -> shz0 psegs m S 16 ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 < zf < 2 ^ 64 -> 0 <= opq < 2 ^ 64 ->
    (forall (m' : mem) (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j88 : list byte) (a4 a5 a6 : word),
       munch [(sp - 208, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' ->
       stk psegs m' lo (sp - 208) ->
       adcA_frame sp m' (CB 8 j0) (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32) (CB 8 j40) (CB 8 j48) (CB 8 j56)
         (CB 8 j64) (CB 8 j72) (C8 (Z_to_bv 64 pv)) (CB 8 j88) (C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_RA_S) (Z_to_bv 64 (sp - 208)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 1) (Z_to_bv 64 DC_SIZE) (Z_to_bv 64 za) a4 a5 a6 x17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80)))
                  (Z_to_bv 64 DC_SIZE) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 S) x24
                  (Z_to_bv 64 (shadow_of (pv + 64))) x26 (Z_to_bv 64 (pv + 64)) x28 x29 x30 x31)
             F (Z_to_bv 64 za) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pd) (Z_to_bv 64 pv) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DC) fc None m (seg_rom psegs)).

(** [adcA_s0] (zlib 1.4): back from the state's zalloc with NULL: dest->state := NULL (dest from the slot 96), the
    epilogue; return Z_MEM_ERROR. 1.3.1 wrote nothing here. *)
Definition adcA_s0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd : Z) (Q : machine_state -> Prop) (m : mem)
         (dst0 : Z) (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j88 : list byte) (v80 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
            : word),
    adcA_geo sp lo pv pd -> adcA_fp RNG sp pv pd ->
    stk psegs m lo (sp - 208) -> mem_inv psegs m -> rt_cellsA m ->
    adcA_frame sp m (CB 8 j0) (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32) (CB 8 j40) (CB 8 j48) (CB 8 j56) (CB 8 j64)
      (CB 8 j72) (C8 v80) (CB 8 j88) (C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegs m (pd + 56) [C8 (Z_to_bv 64 dst0)] -> shz0 psegs m pd 112 ->
    (forall (m' : mem) (a1 : word),
       munch [(pd + 56, pd + 64)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (pd + 56) [C8 (Z_to_bv 64 0)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 (-4)) a1 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 SHB) (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_S) fc None m (seg_rom psegs)).

(** [adcA_sS] (zlib 1.4): back from the state's zalloc with the copy NS (5968 junk bytes [body], zero shadow):
    memcpy(NS, S, 5968), the source's state address spilled to the slot 48; at the SOURCE's zalloc entry for the
    window with a0 = opaque, a1 = w_size (read from the copy), a2 = 2, ra = A_DC_RA_W; s0 = NS, s5 = NS + 80 and s7
    its shadow; the other s-registers as adcA_enter left them. The copy's strm field still names the source here (1.4
    sets it at the end). The memcpy leaves the temporaries unknown. *)
Definition adcA_sS : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za opq : Z) (body j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j88 : list byte) (c : dcs)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y24 y26 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd S -> adcA_sgeo sp lo pv pd NS -> (NS + DC_SIZE <= S \/ S + DC_SIZE <= NS) ->
    adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    stk psegs m lo (sp - 208) -> mem_inv psegs m -> rt_cellsA m -> stk_shz0 psegs m (sp - 208) AM_STK ->
    adcA_frame sp m (CB 8 j0) (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32) (CB 8 j40) (CB 8 j48) (CB 8 j56) (CB 8 j64)
      (CB 8 j72) (C8 (Z_to_bv 64 pv)) (CB 8 j88) (C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)] -> rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    shz0 psegs m pv 112 ->
    rw_cells psegs m S (dc_cells c) -> shz0 psegs m S DC_SIZE -> asan_win m S DC_SIZE ->
    rw_cells psegs m NS [CB (Z.to_nat DC_SIZE) body] -> shz0 psegs m NS DC_SIZE -> asan_win m NS DC_SIZE ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> -2^31 <= c_ws c < 2^31 ->
    (forall (m' : mem) (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(sp - 208 - AM_STK, sp); (shadow_of (sp - 208 - AM_STK), shadow_of (sp - 208)); (NS, NS + DC_SIZE)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 208) ->
       stk_shz0 psegs m' (sp - 208) AM_STK ->
       adcA_frame sp m' (CB 8 j0) (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32) (CB 8 j40) (C8 (Z_to_bv 64 S)) (CB 8 j56)
         (CB 8 j64) (CB 8 j72) (C8 (Z_to_bv 64 pv)) (CB 8 j88) (C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegs m' NS (dc_cells c) ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_RA_W) (Z_to_bv 64 (sp - 208)) y3 y4 t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (c_ws c)) (Z_to_bv 64 2) (Z_to_bv 64 za) a4 a5 a6 a7
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80)))
                  (Z_to_bv 64 (NS + 80)) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 80))) y24
                  (Z_to_bv 64 (shadow_of (pv + 64))) y26 (Z_to_bv 64 (pv + 64)) t3 t4 t5 t6)
             F (Z_to_bv 64 za) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 SHB) (Z_to_bv 64 NS) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 DC_SIZE)
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 S) y24 (Z_to_bv 64 (shadow_of (pv + 64))) y26
               (Z_to_bv 64 (pv + 64)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_S) fc None m (seg_rom psegs)).

(** [adcA_w] (zlib 1.4): back from the window's zalloc with W (NULL or not): NS->window := W, the spills (slot 88:
    the shadow of NS + 96, 56: NS + 80, 40: the shadow of NS + 80); at the source's zalloc entry for prev with
    a0 = opaque, a1 = w_size, a2 = 2, ra = A_DC_RA_P; s8 = NS + 96 *)
Definition adcA_w : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za opq W : Z) (c : dcs) (j0 j8 j16 j24 j32 j40 j56 j64 j72 j88 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y26 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    stk psegs m lo (sp - 208) -> mem_inv psegs m -> rt_cellsA m ->
    adcA_frame sp m (CB 8 j0) (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32)
      (CB 8 j40) (C8 (Z_to_bv 64 S)) (CB 8 j56) (CB 8 j64)
      (CB 8 j72) (C8 (Z_to_bv 64 pv)) (CB 8 j88) (C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)] -> rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    shz0 psegs m pv 112 ->
    rw_cells psegs m NS (dc_cells c) -> shz0 psegs m NS DC_SIZE ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> -2^31 <= c_ws c < 2^31 -> 0 <= W < 2 ^ 64 ->
    (forall (m' : mem),
       munch [(sp - 208, sp); (NS + 96, NS + 104)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' ->
       stk psegs m' lo (sp - 208) ->
       adcA_frame sp m' (CB 8 j0) (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32)
         (C8 (Z_to_bv 64 (shadow_of (NS + 80)))) (C8 (Z_to_bv 64 S)) (C8 (Z_to_bv 64 (NS + 80))) (CB 8 j64)
         (CB 8 j72) (C8 (Z_to_bv 64 pv)) (C8 (Z_to_bv 64 (shadow_of (NS + 96)))) (C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegs m' NS (dc_cells (dc_win c W)) ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_RA_P) (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (c_ws c)) (Z_to_bv 64 2) (Z_to_bv 64 za) y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 80))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 80))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (pv + 64))) y26
                  (Z_to_bv 64 (pv + 64)) y28 y29 y30 y31)
             F (Z_to_bv 64 za) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB) (Z_to_bv 64 W)
               y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 80))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 80))) y24 (Z_to_bv 64 (shadow_of (pv + 64))) y26
               (Z_to_bv 64 (pv + 64)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_W) fc None m (seg_rom psegs)).

(** [adcA_p] (zlib 1.4): back from prev's zalloc with P: NS->prev := P, the spills (slot 64: NS + 132, 16: its
    shadow); at the source's zalloc entry for head with a0 = opaque, a1 = hash_size, a2 = 2, ra = A_DC_RA_H;
    s5 = NS + 112 and s7 its shadow *)
Definition adcA_p : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za opq P : Z) (c : dcs) (j0 j8 j16 j24 j32 j64 j72 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    stk psegs m lo (sp - 208) -> mem_inv psegs m -> rt_cellsA m ->
    adcA_frame sp m (CB 8 j0) (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32)
      (C8 (Z_to_bv 64 (shadow_of (NS + 80)))) (C8 (Z_to_bv 64 S)) (C8 (Z_to_bv 64 (NS + 80))) (CB 8 j64)
      (CB 8 j72) (C8 (Z_to_bv 64 pv)) (C8 (Z_to_bv 64 (shadow_of (NS + 96)))) (C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)] -> rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    shz0 psegs m pv 112 ->
    rw_cells psegs m NS (dc_cells c) -> shz0 psegs m NS DC_SIZE ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> -2^31 <= c_hs c < 2^31 -> 0 <= P < 2 ^ 64 ->
    (forall (m' : mem),
       munch [(sp - 208, sp); (NS + 112, NS + 120)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' ->
       stk psegs m' lo (sp - 208) ->
       adcA_frame sp m' (CB 8 j0) (CB 8 j8) (C8 (Z_to_bv 64 (shadow_of (NS + 132)))) (CB 8 j24) (CB 8 j32)
         (C8 (Z_to_bv 64 (shadow_of (NS + 80)))) (C8 (Z_to_bv 64 S)) (C8 (Z_to_bv 64 (NS + 80))) (C8 (Z_to_bv 64 (NS + 132)))
         (CB 8 j72) (C8 (Z_to_bv 64 pv)) (C8 (Z_to_bv 64 (shadow_of (NS + 96)))) (C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegs m' NS (dc_cells (dc_prv c P)) ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_RA_H) (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (c_hs c)) (Z_to_bv 64 2) (Z_to_bv 64 za) y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (pv + 64))) y26
                  (Z_to_bv 64 (pv + 64)) y28 y29 y30 y31)
             F (Z_to_bv 64 za) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB) (Z_to_bv 64 P)
               y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 80))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 80))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (pv + 64))) y26
               (Z_to_bv 64 (pv + 64)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_P) fc None m (seg_rom psegs)).

(** [adcA_h] (zlib 1.4): back from head's zalloc with H: NS->head := H, the spills (slot 72: the shadow of NS + 120,
    32: NS + 5888, 24: the shadow of NS + 5896, 8: NS + 5896); at the source's zalloc entry for pending_buf with
    a0 = opaque, a1 = lit_bufsize, a2 = 4, ra = A_DC_RA_B; s10 = NS + 120, a4 = NS + 5896 *)
Definition adcA_h : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za opq H : Z) (c : dcs) (j0 j8 j24 j32 j72 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    stk psegs m lo (sp - 208) -> mem_inv psegs m -> rt_cellsA m ->
    adcA_frame sp m (CB 8 j0) (CB 8 j8) (C8 (Z_to_bv 64 (shadow_of (NS + 132)))) (CB 8 j24) (CB 8 j32)
      (C8 (Z_to_bv 64 (shadow_of (NS + 80)))) (C8 (Z_to_bv 64 S)) (C8 (Z_to_bv 64 (NS + 80))) (C8 (Z_to_bv 64 (NS + 132)))
      (CB 8 j72) (C8 (Z_to_bv 64 pv)) (C8 (Z_to_bv 64 (shadow_of (NS + 96)))) (C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)] -> rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    shz0 psegs m pv 112 ->
    rw_cells psegs m NS (dc_cells c) -> shz0 psegs m NS DC_SIZE ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> -2^31 <= c_lb c < 2^31 -> 0 <= H < 2 ^ 64 ->
    (forall (m' : mem),
       munch [(sp - 208, sp); (NS + 120, NS + 128)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' ->
       stk psegs m' lo (sp - 208) ->
       adcA_frame sp m' (CB 8 j0) (C8 (Z_to_bv 64 (NS + 5896))) (C8 (Z_to_bv 64 (shadow_of (NS + 132)))) (C8 (Z_to_bv 64 (shadow_of (NS + 5896)))) (C8 (Z_to_bv 64 (NS + 5888)))
         (C8 (Z_to_bv 64 (shadow_of (NS + 80)))) (C8 (Z_to_bv 64 S)) (C8 (Z_to_bv 64 (NS + 80))) (C8 (Z_to_bv 64 (NS + 132)))
         (C8 (Z_to_bv 64 (shadow_of (NS + 120)))) (C8 (Z_to_bv 64 pv)) (C8 (Z_to_bv 64 (shadow_of (NS + 96)))) (C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegs m' NS (dc_cells (dc_hd c H)) ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_RA_B) (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (c_lb c)) (Z_to_bv 64 4) (Z_to_bv 64 za) (Z_to_bv 64 (NS + 5896)) y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 (NS + 120))
                  (Z_to_bv 64 (pv + 64)) y28 y29 y30 y31)
             F (Z_to_bv 64 za) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB) (Z_to_bv 64 H)
               y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (pv + 64))) y26
               (Z_to_bv 64 (pv + 64)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_H) fc None m (seg_rom psegs)).

(** [adcA_fail] (zlib 1.4): back from pending_buf's zalloc with B, one of the four buffers NULL: NS->pending_buf := B,
    the four tests, then the failure path's first step: when B is not NULL, at the SOURCE's zfree entry with
    a0 = opaque, a1 = B, ra = A_DC_RA_FB; when it is NULL, on at A_DC_RA_FB itself ([adcA_fH] takes both). s11 = NS + 16
    and s9 its shadow from here on. 1.3.1 called deflateEnd(dest) instead of these frees. *)
Definition adcA_fail : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq B : Z) (c : dcs) (j0 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    stk psegs m lo (sp - 208) -> mem_inv psegs m -> rt_cellsA m ->
    adcA_frame sp m (CB 8 j0) (C8 (Z_to_bv 64 (NS + 5896))) (C8 (Z_to_bv 64 (shadow_of (NS + 132)))) (C8 (Z_to_bv 64 (shadow_of (NS + 5896))))
      (C8 (Z_to_bv 64 (NS + 5888))) (C8 (Z_to_bv 64 (shadow_of (NS + 80)))) (C8 (Z_to_bv 64 S)) (C8 (Z_to_bv 64 (NS + 80))) (C8 (Z_to_bv 64 (NS + 132)))
      (C8 (Z_to_bv 64 (shadow_of (NS + 120)))) (C8 (Z_to_bv 64 pv)) (C8 (Z_to_bv 64 (shadow_of (NS + 96)))) (C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    shz0 psegs m pv 112 ->
    rw_cells psegs m NS (dc_cells c) -> shz0 psegs m NS DC_SIZE ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 <= B < 2 ^ 64 ->
    0 <= c_win c < 2 ^ 64 -> 0 <= c_prv c < 2 ^ 64 -> 0 <= c_hd c < 2 ^ 64 ->
    (c_win c = 0 \/ c_prv c = 0 \/ c_hd c = 0 \/ B = 0) ->
    (B <> 0 -> forall (m' : mem),
       munch [(NS + 16, NS + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' ->
       stk psegs m' lo (sp - 208) ->
       adcA_frame sp m' (CB 8 j0) (C8 (Z_to_bv 64 (NS + 5896))) (C8 (Z_to_bv 64 (shadow_of (NS + 132)))) (C8 (Z_to_bv 64 (shadow_of (NS + 5896))))
         (C8 (Z_to_bv 64 (NS + 5888))) (C8 (Z_to_bv 64 (shadow_of (NS + 80)))) (C8 (Z_to_bv 64 S)) (C8 (Z_to_bv 64 (NS + 80))) (C8 (Z_to_bv 64 (NS + 132)))
         (C8 (Z_to_bv 64 (shadow_of (NS + 120)))) (C8 (Z_to_bv 64 pv)) (C8 (Z_to_bv 64 (shadow_of (NS + 96)))) (C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegs m' NS (dc_cells (dc_pbuf c B)) ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_RA_FB) (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 B) (Z_to_bv 64 B) (Z_to_bv 64 zf) y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
                  (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
             F (Z_to_bv 64 zf) fc None m' (seg_rom psegs))) ->
    (B = 0 -> forall (m' : mem) (a0 : word),
       munch [(NS + 16, NS + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' ->
       stk psegs m' lo (sp - 208) ->
       adcA_frame sp m' (CB 8 j0) (C8 (Z_to_bv 64 (NS + 5896))) (C8 (Z_to_bv 64 (shadow_of (NS + 132)))) (C8 (Z_to_bv 64 (shadow_of (NS + 5896))))
         (C8 (Z_to_bv 64 (NS + 5888))) (C8 (Z_to_bv 64 (shadow_of (NS + 80)))) (C8 (Z_to_bv 64 S)) (C8 (Z_to_bv 64 (NS + 80))) (C8 (Z_to_bv 64 (NS + 132)))
         (C8 (Z_to_bv 64 (shadow_of (NS + 120)))) (C8 (Z_to_bv 64 pv)) (C8 (Z_to_bv 64 (shadow_of (NS + 96)))) (C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegs m' NS (dc_cells (dc_pbuf c B)) ->
       evtF psegs RNG Q
         (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  a0 (Z_to_bv 64 pv) (Z_to_bv 64 0) y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
                  (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
             F (Z_to_bv 64 A_DC_RA_FB) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB) (Z_to_bv 64 B)
               y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 (NS + 120))
               (Z_to_bv 64 (pv + 64)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_B) fc None m (seg_rom psegs)).

(** [adcA_fH] (zlib 1.4): the failure path at A_DC_RA_FB: head, when not NULL, to the source's zfree (a0 = opaque,
    a1 = head, ra = A_DC_RA_FH); else on at A_DC_RA_FH. Nothing is written. *)
Definition adcA_fH : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq : Z) (c : dcs) (j0 : list byte) (v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    stk psegs m lo (sp - 208) -> mem_inv psegs m ->
    adcA_frame sp m (CB 8 j0) (C8 v8) (C8 v16) (C8 v24) (C8 v32) (C8 v40) (C8 v48) (C8 v56) (C8 v64) (C8 (Z_to_bv 64 (shadow_of (NS + 120))))
      (C8 v80) (C8 v88) (C8 v96)
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    shz0 psegs m pv 112 ->
    rw_cells psegs m NS (dc_cells c) -> shz0 psegs m NS DC_SIZE ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 <= c_hd c < 2 ^ 64 ->
    (c_hd c <> 0 ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_RA_FH) (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (c_hd c)) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
                  (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
             F (Z_to_bv 64 zf) fc None m (seg_rom psegs))) ->
    (c_hd c = 0 -> forall a0 : word,
       evtF psegs RNG Q
         (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  a0 (Z_to_bv 64 0) y12 y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
                  (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
             F (Z_to_bv 64 A_DC_RA_FH) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
               (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FB) fc None m (seg_rom psegs)).

(** [adcA_fP] (zlib 1.4): the failure path at A_DC_RA_FH: prev, when not NULL, to the source's zfree (ra =
    A_DC_RA_FP); else on at A_DC_RA_FP *)
Definition adcA_fP : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq : Z) (c : dcs) (j0 : list byte) (v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    stk psegs m lo (sp - 208) -> mem_inv psegs m ->
    adcA_frame sp m (CB 8 j0) (C8 v8) (C8 v16) (C8 v24) (C8 v32) (C8 v40) (C8 v48) (C8 v56) (C8 v64) (C8 v72)
      (C8 v80) (C8 v88) (C8 v96)
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    shz0 psegs m pv 112 ->
    rw_cells psegs m NS (dc_cells c) -> shz0 psegs m NS DC_SIZE ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 <= c_prv c < 2 ^ 64 ->
    (c_prv c <> 0 ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_RA_FP) (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (c_prv c)) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
                  (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
             F (Z_to_bv 64 zf) fc None m (seg_rom psegs))) ->
    (c_prv c = 0 -> forall a0 : word,
       evtF psegs RNG Q
         (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  a0 (Z_to_bv 64 0) y12 y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
                  (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
             F (Z_to_bv 64 A_DC_RA_FP) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
               (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FH) fc None m (seg_rom psegs)).

(** [adcA_fW] (zlib 1.4): the failure path at A_DC_RA_FP: the window, when not NULL, to the source's zfree (ra =
    A_DC_RA_FW); else on at A_DC_RA_FW *)
Definition adcA_fW : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq : Z) (c : dcs) (j0 : list byte) (v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    stk psegs m lo (sp - 208) -> mem_inv psegs m ->
    adcA_frame sp m (CB 8 j0) (C8 v8) (C8 v16) (C8 v24) (C8 v32) (C8 v40) (C8 v48) (C8 v56) (C8 v64) (C8 v72)
      (C8 v80) (C8 (Z_to_bv 64 (shadow_of (NS + 96)))) (C8 v96)
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    shz0 psegs m pv 112 ->
    rw_cells psegs m NS (dc_cells c) -> shz0 psegs m NS DC_SIZE ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 <= c_win c < 2 ^ 64 ->
    (c_win c <> 0 ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_RA_FW) (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (c_win c)) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
                  (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
             F (Z_to_bv 64 zf) fc None m (seg_rom psegs))) ->
    (c_win c = 0 -> forall a0 : word,
       evtF psegs RNG Q
         (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  a0 (Z_to_bv 64 0) y12 y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
                  (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
             F (Z_to_bv 64 A_DC_RA_FW) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
               (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FP) fc None m (seg_rom psegs)).

(** [adcA_fS] (zlib 1.4): the failure path at A_DC_RA_FW: the copy itself to the source's zfree (a0 = opaque,
    a1 = NS, ra = A_DC_RA_FS) *)
Definition adcA_fS : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq : Z)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    stk psegs m lo (sp - 208) -> mem_inv psegs m ->
    rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    shz0 psegs m pv 112 -> 0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 ->
    evtF psegs RNG Q
      (MS (mkR (Z_to_bv 64 A_DC_RA_FS) (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
               (Z_to_bv 64 opq) (Z_to_bv 64 NS) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
               (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
          F (Z_to_bv 64 zf) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
               (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FW) fc None m (seg_rom psegs)).

(** [adcA_fret] (zlib 1.4): the failure path at A_DC_RA_FS: dest->state := NULL (dest from the slot 96), the epilogue;
    return Z_MEM_ERROR *)
Definition adcA_fret : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd : Z) (Q : machine_state -> Prop) (m : mem)
         (dst0 : Z) (j0 : list byte) (v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
            : word),
    adcA_geo sp lo pv pd -> adcA_fp RNG sp pv pd ->
    stk psegs m lo (sp - 208) -> mem_inv psegs m -> rt_cellsA m ->
    adcA_frame sp m (CB 8 j0) (C8 v8) (C8 v16) (C8 v24) (C8 v32) (C8 v40) (C8 v48) (C8 v56) (C8 v64) (C8 v72) (C8 v80)
      (C8 v88) (C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegs m (pd + 56) [C8 (Z_to_bv 64 dst0)] -> shz0 psegs m pd 112 ->
    (forall (m' : mem) (a1 : word),
       munch [(pd + 56, pd + 64)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (pd + 56) [C8 (Z_to_bv 64 0)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 (-4)) a1 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 SHB) y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FS) fc None m (seg_rom psegs)).

(** [adcA_ok] (zlib 1.4): back from pending_buf's zalloc with B, the four buffers granted: NS->pending_buf := B, the
    four tests, memcpy(dest, source, 112), dest->state := NS, NS->strm := dest, then the five partial copies (the
    window's first high_water bytes, 2 * adc_pn prev bytes, 2 * hash_size head bytes, the pending bytes at pending_out,
    the sym_next bytes at sym_buf), pending_out rebased, sym_buf, the three dyn_tree pointers; return Z_OK. [c] is the
    source's record. Each of the copy's buffers ends as the granted bytes with the copied run written in ([bblit]).
    1.3.1 copied the four buffers whole. The walk is cut at the six memcpy returns (A_dcOkStmt, A_dcOk1F .. 7F). *)
Definition adcA_ok : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf opq W P HH B : Z) (c : dcs) (z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 pdj : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_okS RNG sp lo pv pd S NS W P HH B c ->
    adcA_ok0 m sp lo pv pd S NS W P HH B za zf opq c z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 x1 x8 x9 x18 x19
               x20 x21 x22 x23 x24 x25 x26 x27 ->
    mem_inv psegs m -> stk_shz0 psegs m (sp - 208) AM_STK ->
    rw_cells psegs m NS (dc_cells (dc_hd (dc_prv (dc_win c W) P) HH)) -> rw_cells psegs m pd [CB 112 pdj] ->
    (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(sp - 208 - AM_STK, sp - 208); (shadow_of (sp - 208 - AM_STK), shadow_of (sp - 208 - AM_STK) + 512);
             (NS, NS + DC_SIZE); (pd, pd + 112); (W, W + 2 * c_ws c); (P, P + 2 * c_ws c); (HH, HH + 2 * c_hs c); (B,
             B + 4 * c_lb c)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp ->
       stk_shz0 psegs m' (sp - 208) AM_STK ->
       rw_cells psegs m' NS (dc_cells (dc_copy c pd NS W P HH B)) -> rw_cells psegs m' pd (zs_cellsA z0 NS za zf opq z1) ->
       rw_cells psegs m' W [CB (Z.to_nat (2 * c_ws c)) (bblit jw 0 wsrc)] ->
       rw_cells psegs m' P [CB (Z.to_nat (2 * c_ws c)) (bblit jp 0 psrc)] ->
       rw_cells psegs m' HH [CB (Z.to_nat (2 * c_hs c)) (bblit jh 0 hsrc)] ->
       rw_cells psegs m' B [CB (Z.to_nat (4 * c_lb c)) (bblit (bblit jb (c_po c - c_pb c) bsrc) (c_lb c) ysrc)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB) (Z_to_bv 64 B) y11 y12 y13
           y14 y15 y16 y17 (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv
           64 (NS + 112)) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS +
           96)) (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 (NS + 120)) (Z_to_bv 64 (pv + 64)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_B) fc None m (seg_rom psegs)).

End Stmts.
