(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* BOTH-image text Both/DUA/Zd/A_dcStmt.v (b5 (                ), seat of             ,           ), handed in in
                    NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5 (                ), seat of             ,           ): the both twin of                  , NOT built,
   NOT a delivery. Made by                     (rules                       ) from the ASan template; the both
   deflateCopy read whole (B l.106942-      ; notes                                         ..          ):
   - the Require lines and module paths of bound texts gain `.Both.`;
   - the ten return addresses: the five zalloc + 0x1ac, + 0x210, + 0x25c, + 0x2b4, + 0x320, the five zfree + 0x6c8,
     + 0x6fc, + 0x728, + 0x754, + 0x774;
   - THE FRAME IS 192 BYTES WITH ELEVEN SLOTS (ASan: 208, thirteen): 0 the shadow of NS + 5896, 8 NS + 5896, 16 the
     shadow of NS + 132, 24 the shadow of NS + 80, 32 NS + 132, 40 NS + 80, 48 source, 56 the shadow of NS + 120,
     64 NS + 120, 72 the source's state, 80 dest; [adcA_frame] takes eleven cells; every slot is written before the
     pending_buf zalloc (ASan left the slot 0 unwritten: [adcA_ok0] keeps its [j0] binder, now unused, so that its
     arity is the template's);
   - THE ROLES DIFFER AT EVERY CUT, so every piece of the Section is re-stated: s2 / s3 = pv + 72 / pv + 80 with
     s9 / s7 their shadows, s8 = pv + 64 with s5 its shadow until the head grant is stored (then s5 = NS + 5888,
     and s8 = NS + 16 once pending_buf's grant is stored), s4 = the source's state until the window grant is stored
     (then the shadow of NS + 96, s10 = NS + 96), s6 / s11 = NS + 80 and its shadow, then NS + 112 and its shadow;
   - the both code's trap checks need: pv, pd, S, NS 8-aligned (adcA_geo and adcA_sgeo have them), and in the success
     piece the two prev pointers and the two head pointers 2-aligned: [adcA_okS] GAINS FOUR CONJUNCTS at its end
     (`P mod 2 = 0`, `HH mod 2 = 0`, `c_prv c mod 2 = 0`, `c_hd c mod 2 = 0`); the four pointer-arithmetic traps of
     pending_out and sym_buf follow from the ranges adcA_okS already has.
   The comment below is the ASan template's and describes the ASan image. *)
(*         (ASan arm 12's DCOPY, layer A, r0           ;          ): deflateCopy(dest = pd, source = pv) on the dsl
   ASan image, in the footprint form, cut as             's DUA/Zd/A_diStmt is: machine pieces in evtF that stop at
   each zalloc / zfree hook entry (the arm runs A_hookStmt's hooks between them) and at the returns; the
   __asan_memcpy calls run inside the pieces (D6A.CalleeR6a.asan_memcpy_run6aR, A_uwbodyF.amcR).
   zlib 1.4 (                 ; read in the 1.4 ASan link, AddrAU.f_deflateCopy, 634 instructions;                   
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
#[local] Abbreviation asan_win := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win.
#[local] Abbreviation win_shad_rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng.

Definition A_DC : Z := AddrAU.f_deflateCopy.
(** the return addresses of the hook calls, in the both link: `jalr a3` at + 0x1a8, + 0x20c, + 0x258, + 0x2b0, + 0x31c
    (B l.107048,       ,       ,       ,       ) *)
Definition A_DC_RA_S : Z := AddrAU.f_deflateCopy + 0x1ac.     (** the ra of zalloc(opaque, 1, 5968) *)
Definition A_DC_RA_W : Z := AddrAU.f_deflateCopy + 0x210.     (** the ra of zalloc(opaque, w_size, 2), window *)
Definition A_DC_RA_P : Z := AddrAU.f_deflateCopy + 0x25c.     (** the ra of zalloc(opaque, w_size, 2), prev *)
Definition A_DC_RA_H : Z := AddrAU.f_deflateCopy + 0x2b4.     (** the ra of zalloc(opaque, hash_size, 2), head *)
Definition A_DC_RA_B : Z := AddrAU.f_deflateCopy + 0x320.     (** the ra of zalloc(opaque, lit_bufsize, 4) *)
(** the return addresses of the failure path's zfree calls (`jalr a2` at + 0x6c4, + 0x6f8, + 0x724, + 0x750, + 0x770
    of the both link; B l.107375,       ,       ,       ,       ): pending_buf, head, prev, window, the state *)
Definition A_DC_RA_FB : Z := AddrAU.f_deflateCopy + 0x6c8.
Definition A_DC_RA_FH : Z := AddrAU.f_deflateCopy + 0x6fc.
Definition A_DC_RA_FP : Z := AddrAU.f_deflateCopy + 0x728.
Definition A_DC_RA_FW : Z := AddrAU.f_deflateCopy + 0x754.
Definition A_DC_RA_FS : Z := AddrAU.f_deflateCopy + 0x774.
(** sizeof(deflate_state) *)
Definition DC_SIZE : Z := 5968.

(** the legal statuses deflateStateCheck accepts (U's ZdRawU.dstatus_ok) *)
Definition adc_status_ok (st : Z) : Prop := In st [42; 57; 69; 73; 91; 103; 113; 666].

(** the both image: the frame at sp - 192: eleven spill slots (0 .. 80), then s11 .. s0 (88 .. 176) and ra (184)
    (B l.106942-      , the epilogue l.107002-      ) *)
Definition adcA_frame (sp : Z) (m : mem) (c0 c8 c16 c24 c32 c40 c48 c56 c64 c72 c80 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 192) [c0; c8; c16; c24; c32; c40; c48; c56; c64; c72; c80; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x27; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x26; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x25;
                               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x24; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x23; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x22; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x21; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x20; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x1].

(** where things lie: the frame and the memcpy window below it on the thread stack in HighMem; the two z_streams
    (application memory) apart from the stack and from each other *)
Definition adcA_geo (sp lo pv pd : Z) : Prop :=
  lo + 192 + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 192 - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv) /\ AddrAU.img_hi <= pv
  /\ 0 < pd /\ pd mod 8 = 0 /\ amem_rng pd 112 /\ (pd + 112 <= lo \/ sp <= pd) /\ AddrAU.img_hi <= pd
  /\ (pd + 112 <= pv \/ pv + 112 <= pd) /\ AddrAU.img_hi <= lo.
(** a struct of 5968 bytes (the source's S, the copy's NS): application memory apart from the stack and the z_streams *)
Definition adcA_sgeo (sp lo pv pd S : Z) : Prop :=
  0 < S /\ S mod 8 = 0 /\ amem_rng S DC_SIZE /\ (S + DC_SIZE <= lo \/ sp <= S) /\ AddrAU.img_hi <= S
  /\ (pv + 112 <= S \/ S + DC_SIZE <= pv) /\ (pd + 112 <= S \/ S + DC_SIZE <= pd).

(** the footprint every piece runs in: the image, the frame with the memcpy window, the two z_streams with their
    shadow and their memcpy shadow windows *)
Definition adcA_fp (RNG : footprint) (sp pv pd : Z) : Prop :=
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ rng RNG (sp - 192 - AM_STK) (192 + AM_STK)
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14 /\ rng RNG pd 112 /\ rng RNG (shadow_of pd) 14
  /\ win_shad_rng RNG pv 112 /\ win_shad_rng RNG pd 112.

(** the two structs' footprint (the source S, the copy NS) with their shadow and memcpy shadow windows *)
Definition adcA_sfp (RNG : footprint) (S NS : Z) : Prop :=
  rng RNG S DC_SIZE /\ rng RNG (shadow_of S) 746 /\ rng RNG NS DC_SIZE /\ rng RNG (shadow_of NS) 746
  /\ win_shad_rng RNG S DC_SIZE /\ win_shad_rng RNG NS DC_SIZE.

(** ** zlib 1.4: the success piece [adcA_ok] and its premises.
    The number of prev entries deflateCopy copies (+ 0x458 .. + 0x4b0 of the both link, B l.107220-      ): w_size when the source has slid,
    or when the 32-bit strstart - insert is negative or above w_size (the compare is unsigned); else strstart - insert.
    The slid test reads the 4 bytes the code loads (c_sld c mod 2^32; Api14.dcopy14_prev_n tests
    wrap32 (ds_slid s)), so no range is asked of c_sld (                 ) *)
Definition adc_pn (c : dcs) : Z :=
  if (c_sld c mod 2^32 =? 0) && (0 <=? c_ss c - c_ins c) && (c_ss c - c_ins c <=? c_ws c) then c_ss c - c_ins c else c_ws c.

(** two ranges apart; a range off the thread stack's live part *)
Definition adc_ap (a n b k : Z) : Prop := a + n <= b \/ b + k <= a.
Definition adc_off (sp lo X n : Z) : Prop := X + n <= lo \/ sp <= X.
(** one of the copy's four buffers, whole: application memory above the image, off the stack *)
Definition adcA_buf (sp lo X n : Z) : Prop := 0 < X /\ amem_rng X n /\ adc_off sp lo X n /\ AddrAU.img_hi <= X.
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
Definition adcA_okS (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (sp lo pv pd S NS W P HH B : Z) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs) : Prop :=
  adcA_geo sp lo pv pd /\ adcA_sgeo sp lo pv pd S /\ adcA_sgeo sp lo pv pd NS
  /\ (NS + DC_SIZE <= S \/ S + DC_SIZE <= NS) /\ adcA_fp RNG sp pv pd /\ adcA_sfp RNG S NS
  /\ (0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_ws c < 2^30 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hs c < 2^30 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_lb c < 2^29 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_ss c < 2^31 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_ins c < 2^31
      /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_sn c < 2^32 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hw c <= 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_ws c /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_pn c
      /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_pb c <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_po c /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_po c - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_pb c + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_pn c <= 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_lb c /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_lb c + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_sn c <= 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_lb c)
  /\ adcA_buf sp lo W (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_ws c) /\ adcA_buf sp lo P (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_ws c) /\ adcA_buf sp lo HH (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hs c) /\ adcA_buf sp lo B (4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_lb c)
  /\ adcA_run RNG sp lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_win c) (W) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hw c)
  /\ adcA_run RNG sp lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_prv c) (P) (2 * adc_pn c)
  /\ adcA_run RNG sp lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hd c) (HH) (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hs c)
  /\ adcA_run RNG sp lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_po c) (B + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_po c - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_pb c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_pn c)
  /\ adcA_run RNG sp lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_sb c) (B + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_lb c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_sn c)
  /\ adcA_bufap pd S NS W P HH B c
  /\ adcA_far (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_win c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hw c) pd NS W P HH B c
  /\ adcA_far (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_prv c) (2 * adc_pn c) pd NS W P HH B c
  /\ adcA_far (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hd c) (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hs c) pd NS W P HH B c
  /\ adcA_far (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_po c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_pn c) pd NS W P HH B c
  /\ adcA_far (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_sb c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_sn c) pd NS W P HH B c
  /\ P mod 2 = 0 /\ HH mod 2 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_prv c mod 2 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hd c mod 2 = 0.

(** the premises about the memory [m0] at the piece's entry: the stack, the runtime cells, the frame as adcA_h left
    it, the source's z_stream and struct, the shadows, the source's five runs, the four buffers as granted *)
Definition adcA_ok0 (m0 : mem) (sp lo pv pd S NS W P HH B za zf opq : Z) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs)
    (z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 lo (sp - 192) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m0
  /\ adcA_frame sp m0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 5896)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 5896)))
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 132)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 80)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 132)))
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 80))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 120))))
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 120))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pd))
       x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.zs_cellsA z0 S za zf opq z1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 pv 112 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m0 pv 112
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 pd 112 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m0 pd 112
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells c) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 S DC_SIZE /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 NS DC_SIZE
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_win c) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hw c)) wsrc]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_prv c) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 * adc_pn c)) psrc]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hd c) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hs c)) hsrc]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_po c) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_pn c)) bsrc]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_sb c) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_sn c)) ysrc]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 W [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_ws c)) jw]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 P [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_ws c)) jp]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 HH [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hs c)) jh]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 B [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_lb c)) jb]
  /\ adcA_runM m0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_win c) (W) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hw c)
  /\ adcA_runM m0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_prv c) (P) (2 * adc_pn c)
  /\ adcA_runM m0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hd c) (HH) (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hs c)
  /\ adcA_runM m0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_po c) (B + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_po c - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_pb c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_pn c)
  /\ adcA_runM m0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_sb c) (B + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_lb c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_sn c).

Section Stmts.
Context {rc : runConstT}.

(** [adcA_enter] (both image): the prologue, dest <> NULL, the source's checks, dest and source spilled to the frame's
    slots 80 / 48: at the SOURCE's zalloc entry with a0 = opaque, a1 = 1, a2 = 5968, ra = A_DC_RA_S; s1 = SHB,
    s2 = pv + 72 and s9 its shadow, s3 = pv + 80 and s7 its shadow, s4 = S, s8 = pv + 64 and s5 its shadow; s0, s6,
    s10, s11 are still the caller's. Only the frame is written (B l.106942-      ). *)
Definition adcA_enter : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf opq : Z) (z0 z1 : list byte) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs)
         (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
            : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd S -> adcA_fp RNG sp pv pd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 16 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.zs_cellsA z0 S za zf opq z1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_strm c = pv -> adc_status_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_st c) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 16 ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 < zf < 2 ^ 64 -> 0 <= opq < 2 ^ 64 ->
    (forall (m' : mem) (j0 j8 j16 j24 j32 j40 j56 j64 j72 : list byte) (a4 a5 a6 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 192, sp)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 192) ->
       adcA_frame sp m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j40) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j56) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j64) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j72) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_S) (Z_to_bv 64 (sp - 192)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 1) (Z_to_bv 64 DC_SIZE) (Z_to_bv 64 za) a4 a5 a6 x17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 S)
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) x22 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) (Z_to_bv 64 (pv + 64))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 za) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pd) (Z_to_bv 64 pv) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DC) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** [adcA_s0] (both image): back from the state's zalloc with NULL: dest & 7 checked, dest->state := NULL (dest from
    the slot 80), the epilogue; return Z_MEM_ERROR (B l.107049, l.107433-      , the epilogue l.107002-      ) *)
Definition adcA_s0 : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd : Z) (Q : machine_state -> Prop) (m : mem)
         (dst0 : Z) (j0 j8 j16 j24 j32 j40 j56 j64 j72 : list byte) (v48 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
            : word),
    adcA_geo sp lo pv pd -> adcA_fp RNG sp pv pd ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 192) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j40) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j56) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j64)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j72) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pd + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 dst0)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pd 112 ->
    (forall (m' : mem) (a1 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(pd + 56, pd + 64)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (pd + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 0)] ->
       Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 (-4)) a1 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_S) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** [adcA_sS] (both image): back from the state's zalloc with the copy NS (5968 junk bytes [body], zero shadow):
    the source's state address spilled to the slot 72, NS and S checked 8-aligned, memcpy(NS, S, 5968); at the SOURCE's
    zalloc entry for the window with a0 = opaque, a1 = w_size (read from the copy), a2 = 2, ra = A_DC_RA_W; s0 = NS,
    s6 = NS + 80 and s11 its shadow; the other s-registers as adcA_enter left them. The copy's strm field still names
    the source here. The memcpy leaves the temporaries unknown (B l.107049-      ). *)
Definition adcA_sS : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za opq : Z) (body j0 j8 j16 j24 j32 j40 j56 j64 j72 : list byte) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y22 y26 y27 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd S -> adcA_sgeo sp lo pv pd NS -> (NS + DC_SIZE <= S \/ S + DC_SIZE <= NS) ->
    adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 192) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 192) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j40) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j56)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j64) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j72) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 64) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 za)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 opq)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S DC_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m S DC_SIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat DC_SIZE) body] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS DC_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m NS DC_SIZE ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> -2^31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_ws c < 2^31 ->
    (forall (m' : mem) (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 192 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, sp); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 192 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 192)); (NS, NS + DC_SIZE)] m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 192) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (sp - 192) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK ->
       adcA_frame sp m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j40) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j56)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j64) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells c) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_W) (Z_to_bv 64 (sp - 192)) y3 y4 t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_ws c)) (Z_to_bv 64 2) (Z_to_bv 64 za) a4 a5 a6 a7
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 S)
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) (Z_to_bv 64 (NS + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) y26 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 80)))
                  t3 t4 t5 t6)
             F (Z_to_bv 64 za) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 NS) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 S)
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) y22 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) (Z_to_bv 64 (pv + 64))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_S) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** [adcA_w] (both image): back from the window's zalloc with W (NULL or not): s10 := NS + 96 and s4 its shadow,
    NS->window := W, the spills (slot 40: NS + 80, slot 24: the shadow of NS + 80); at the source's zalloc entry for
    prev with a0 = opaque, a1 = w_size, a2 = 2, ra = A_DC_RA_P (B l.107074-      ) *)
Definition adcA_w : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za opq W : Z) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs) (j0 j8 j16 j24 j32 j40 j56 j64 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y26 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 192) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j40) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j56)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j64) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 64) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 za)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 opq)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS DC_SIZE ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> -2^31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_ws c < 2^31 -> 0 <= W < 2 ^ 64 ->
    (forall (m' : mem),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 192, sp); (NS + 96, NS + 104)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 192) ->
       adcA_frame sp m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 80)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j32)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 80))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j56) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j64) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_win c W)) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_P) (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_ws c)) (Z_to_bv 64 2) (Z_to_bv 64 za) y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) (Z_to_bv 64 (NS + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 80))) y28 y29 y30 y31)
             F (Z_to_bv 64 za) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 W)
               y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) y20
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) (Z_to_bv 64 (NS + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) y26
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 80))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_W) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** [adcA_p] (both image): back from prev's zalloc with P: s6 := NS + 112 and s11 its shadow, NS->prev := P, the spills
    (slot 32: NS + 132, slot 16: its shadow); at the source's zalloc entry for head with a0 = opaque, a1 = hash_size,
    a2 = 2, ra = A_DC_RA_H (B l.107093-      ) *)
Definition adcA_p : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za opq P : Z) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs) (j0 j8 j16 j32 j56 j64 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y22 y27 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 192) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 80)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j32)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 80))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j56) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j64) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 64) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 za)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 opq)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS DC_SIZE ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> -2^31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hs c < 2^31 -> 0 <= P < 2 ^ 64 ->
    (forall (m' : mem),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 192, sp); (NS + 112, NS + 120)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 192) ->
       adcA_frame sp m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 132))))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 80)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 132))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 80)))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j56) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j64) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_prv c P)) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_H) (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hs c)) (Z_to_bv 64 2) (Z_to_bv 64 za) y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 za) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 P)
               y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) y22 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
               y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_P) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** [adcA_h] (both image): back from head's zalloc with H: NS->head := H, the spills (slot 64: NS + 120, slot 56: its
    shadow, slot 0: the shadow of NS + 5896, slot 8: NS + 5896); s5 := NS + 5888; at the source's zalloc entry for
    pending_buf with a0 = opaque, a1 = lit_bufsize, a2 = 4, a4 = NS + 5896, ra = A_DC_RA_B (B l.107115-      ) *)
Definition adcA_h : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za opq H : Z) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs) (j0 j8 j56 j64 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 192) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 132))))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 80)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 132))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 80)))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j56) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j64) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 64) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 za)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 opq)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS DC_SIZE ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> -2^31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_lb c < 2^31 -> 0 <= H < 2 ^ 64 ->
    (forall (m' : mem),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 192, sp); (NS + 120, NS + 128)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 192) ->
       adcA_frame sp m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 5896)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 5896)))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 132)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 80)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 132)))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 80))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 120))))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 120))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_hd c H)) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_B) (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_lb c)) (Z_to_bv 64 4) (Z_to_bv 64 za) (Z_to_bv 64 (NS + 5896)) y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 za) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 H)
               y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_H) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** [adcA_fail] (both image): back from pending_buf's zalloc with B, one of the four buffers NULL: s8 := NS + 16,
    NS->pending_buf := B, the four tests, then the failure path's first step: when B is not NULL, at the SOURCE's zfree
    entry with a0 = opaque, a1 = B, a2 = zfree, a3 = the shadow of NS + 16, ra = A_DC_RA_FB; when it is NULL, on at
    A_DC_RA_FB itself with a0 = dest, a1 = 0 ([adcA_fH] takes both) (B l.107142-      , l.107368-      ) *)
Definition adcA_fail : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq B : Z) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 192) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 5896)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 5896)))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 132)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 80)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 132)))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 80))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 120))))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 120))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 72) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 zf)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 opq)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS DC_SIZE ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 <= B < 2 ^ 64 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_win c < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_prv c < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hd c < 2 ^ 64 ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_win c = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_prv c = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hd c = 0 \/ B = 0) ->
    (B <> 0 -> forall (m' : mem),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(NS + 16, NS + 24)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 192) ->
       adcA_frame sp m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 5896)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 5896)))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 132)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 80)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 132)))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 80))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 120))))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 120))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_pbuf c B)) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_FB) (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 B) (Z_to_bv 64 zf) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 16))) y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 zf) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    (B = 0 -> forall (m' : mem) (a2 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(NS + 16, NS + 24)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 192) ->
       adcA_frame sp m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 5896)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 5896)))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 132)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 80)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 132)))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 80))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 120))))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 120))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_pbuf c B)) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                  (Z_to_bv 64 pd) (Z_to_bv 64 0) a2 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 16))) y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 A_DC_RA_FB) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 B)
               y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
               (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_B) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** [adcA_fH] (both image): the failure path at A_DC_RA_FB: head (read through the slots 64 / 56), when not NULL, to
    the source's zfree (a0 = opaque, a1 = head, a2 = zfree, ra = A_DC_RA_FH); else on at A_DC_RA_FH. Nothing is
    written (B l.107376-      ). *)
Definition adcA_fH : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq : Z) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs) (v0 v8 v16 v24 v32 v40 v48 v72 v80 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 192) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v40) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v48)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 120)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (NS + 120))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v72) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v80)
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 72) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 zf)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 opq)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS DC_SIZE ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hd c < 2 ^ 64 ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hd c <> 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_FH) (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hd c)) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 zf) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hd c = 0 -> forall a0 : word,
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                  a0 (Z_to_bv 64 0) y12 y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 A_DC_RA_FH) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
               (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FB) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** [adcA_fP] (both image): the failure path at A_DC_RA_FH: prev (read through s6, its shadow through s11), when not
    NULL, to the source's zfree (ra = A_DC_RA_FP); else on at A_DC_RA_FP (B l.107389-      ) *)
Definition adcA_fP : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq : Z) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs) (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 192) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v40) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v56) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v64) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v72) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v80)
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 72) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 zf)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 opq)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS DC_SIZE ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_prv c < 2 ^ 64 ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_prv c <> 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_FP) (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_prv c)) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 zf) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_prv c = 0 -> forall a0 : word,
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                  a0 (Z_to_bv 64 0) y12 y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 A_DC_RA_FP) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
               (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FH) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** [adcA_fW] (both image): the failure path at A_DC_RA_FP: the window (read through s10, its shadow through s4), when
    not NULL, to the source's zfree (ra = A_DC_RA_FW); else on at A_DC_RA_FW (B l.107400-      ) *)
Definition adcA_fW : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq : Z) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs) (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 192) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v40) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v56) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v64) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v72) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v80)
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 72) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 zf)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 opq)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS DC_SIZE ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_win c < 2 ^ 64 ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_win c <> 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_FW) (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_win c)) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 zf) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_win c = 0 -> forall a0 : word,
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                  a0 (Z_to_bv 64 0) y12 y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 A_DC_RA_FW) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
               (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FP) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** [adcA_fS] (both image): the failure path at A_DC_RA_FW: the copy itself to the source's zfree (a0 = opaque,
    a1 = NS, a2 = zfree, ra = A_DC_RA_FS) (B l.107411-      ) *)
Definition adcA_fS : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq : Z)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 192) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 72) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 zf)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 opq)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 -> 0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_FS) (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
               (Z_to_bv 64 opq) (Z_to_bv 64 NS) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
               (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
          F (Z_to_bv 64 zf) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
               (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FW) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** [adcA_fret] (both image): the failure path at A_DC_RA_FS: dest (from the slot 80) checked 8-aligned,
    dest->state := NULL, the epilogue; return Z_MEM_ERROR (B l.107419-      , l.107441-      , the epilogue
    l.107002-      ) *)
Definition adcA_fret : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd : Z) (Q : machine_state -> Prop) (m : mem)
         (dst0 : Z) (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
            : word),
    adcA_geo sp lo pv pd -> adcA_fp RNG sp pv pd ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 192) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v40) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v56) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v64) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v72)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pd + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 dst0)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pd 112 ->
    (forall (m' : mem) (a1 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(pd + 56, pd + 64)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (pd + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 0)] ->
       Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 (-4)) a1 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FS) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** [adcA_ok] (both image): back from pending_buf's zalloc with B, the four buffers granted: NS->pending_buf := B, the
    four tests, dest checked 8-aligned, memcpy(dest, source, 112), dest->state := NS, NS->strm := dest, then the five
    partial copies (the window's first high_water bytes, 2 * adc_pn prev bytes, 2 * hash_size head bytes, the pending
    bytes at pending_out, the sym_next bytes at sym_buf), pending_out rebased, sym_buf, the three dyn_tree pointers;
    return Z_OK. [c] is the source's record. Each of the copy's buffers ends as the granted bytes with the copied run
    written in ([bblit]). The both code traps unless the two prev pointers and the two head pointers are 2-aligned
    ([adcA_okS] has the four) and unless pending_buf + (pending_out - pending_buf) and pending_buf + lit_bufsize
    neither wrap nor are NULL (B l.107142-      ; the trap branches l.107166,       ,       ,       ,       ,       ,
          ). The frame is not written. The walk is cut at the six memcpy returns (A_dcOkStmt, A_dcOk1F .. 7F). *)
Definition adcA_ok : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf opq W P HH B : Z) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs) (z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 pdj : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_okS RNG sp lo pv pd S NS W P HH B c ->
    adcA_ok0 m sp lo pv pd S NS W P HH B za zf opq c z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 x1 x8 x9 x18 x19
               x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 192) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_hd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_prv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_win c W) P) HH)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pd [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 112 pdj] ->
    (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 192 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, sp - 192); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 192 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 192 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK) + 512);
             (NS, NS + DC_SIZE); (pd, pd + 112); (W, W + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_ws c); (P, P + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_ws c); (HH, HH + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hs c); (B,
             B + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_lb c)] m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (sp - 192) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_copy c pd NS W P HH B)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' pd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.zs_cellsA z0 NS za zf opq z1) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' W [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_ws c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.bblit jw 0 wsrc)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_ws c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.bblit jp 0 psrc)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' HH [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hs c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.bblit jh 0 hsrc)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' B [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_lb c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.bblit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.bblit jb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_po c - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_pb c) bsrc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_lb c) ysrc)] ->
       Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 B) y11 y12 y13
               y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96)))
               (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_B) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

End Stmts.
