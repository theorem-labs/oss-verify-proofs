(*                          (            ,        row 33): r2 port of         D17b/DUA/Zd/A_dcOkStmt.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dcOkStmt. *)
(*        (zlib 1.4,           ; NEW): the seven cuts of A_dcStmt.adcA_ok, deflateCopy's success piece on the ASan
   image. The 1.4 code runs six __asan_memcpy in a row (dest's z_stream, then the window, prev, head, the pending
   bytes and the symbols, each only as far as the source uses its buffer); the walk is cut at their return addresses:
     adcA_ok1  A_DC_RA_B (+ 0x2fc) -> + 0x364   pending_buf := B, the four tests, memcpy(dest, source, 112)
     adcA_ok2  + 0x364 -> + 0x3ec               dest->state := NS, NS->strm := dest, memcpy(W, S->window, high_water)
     adcA_ok3  + 0x3ec -> + 0x490               memcpy(P, S->prev, 2 * adc_pn)
     adcA_ok4  + 0x490 -> + 0x4d4               memcpy(H, S->head, 2 * hash_size)
     adcA_ok5  + 0x4d4 -> + 0x554               pending_out rebased, memcpy(.., S->pending_out, pending)
     adcA_ok6  + 0x554 -> + 0x5bc               sym_buf := B + lit_bufsize, memcpy(.., S->sym_buf, sym_next)
     adcA_ok7  + 0x5bc -> the return            the three dyn_tree pointers, the epilogue, Z_OK
   Every cut names the memory m0 at the piece's entry (A_dcStmt.adcA_ok0 holds its facts) and the current memory m,
   with one cumulative `munch L m0 m`; only the copy's struct, dest's z_stream and the buffers already written are
   stated at m. Statements only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Zd Require Import A_dcCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_dcStmt.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.

(** the return addresses of the six `jal __asan_memcpy` (+ 0x360, + 0x3e8, + 0x48c, + 0x4d0, + 0x550, + 0x5b8) *)
Definition A_DC_C1 : Z := AddrA.f_deflateCopy + 0x364.
Definition A_DC_C2 : Z := AddrA.f_deflateCopy + 0x3ec.
Definition A_DC_C3 : Z := AddrA.f_deflateCopy + 0x490.
Definition A_DC_C4 : Z := AddrA.f_deflateCopy + 0x4d4.
Definition A_DC_C5 : Z := AddrA.f_deflateCopy + 0x554.
Definition A_DC_C6 : Z := AddrA.f_deflateCopy + 0x5bc.

Section Stmts.
Context {rc : runConstT}.

(** [adcA_ok1] (zlib 1.4): back from pending_buf's zalloc with B, the four buffers granted: NS->pending_buf := B, the four tests,
    memcpy(dest, source, 112); at its return + 0x364. s11 = NS + 16 and s9 its shadow from here on *)
Definition adcA_ok1 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m0 m : mem)
         (za zf opq W P HH B : Z) (c : dcs) (z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 pdj : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_okS RNG sp lo pv pd S NS W P HH B c ->
    adcA_ok0 m0 sp lo pv pd S NS W P HH B za zf opq c z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 x1 x8 x9 x18 x19
                x20 x21 x22 x23 x24 x25 x26 x27 ->
    munch [(sp - 208 - AM_STK, sp - 208); (shadow_of (sp - 208 - AM_STK), shadow_of (sp - 208 - AM_STK) + 512); (NS,
          NS + DC_SIZE); (pd, pd + 112)] m0 m ->
    wmono psegs m0 m -> mem_inv psegs m -> stk_shz0 psegs m (sp - 208) AM_STK ->
    rw_cells psegs m NS (dc_cells (dc_set c (c_strm c) (c_pb c) (c_po c) W P HH (c_ld c) (c_dd c) (c_bd c) (c_sb c))) ->
    rw_cells psegs m pd [CB 112 pdj] ->
    (forall (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       munch [(sp - 208 - AM_STK, sp - 208); (shadow_of (sp - 208 - AM_STK), shadow_of (sp - 208 - AM_STK) + 512);
             (NS, NS + DC_SIZE); (pd, pd + 112)] m0 m' ->
       wmono psegs m0 m' -> mem_inv psegs m' -> stk_shz0 psegs m' (sp - 208) AM_STK ->
       rw_cells psegs m' NS (dc_cells (dc_set c (c_strm c) B (c_po c) W P HH (c_ld c) (c_dd c) (c_bd c) (c_sb c))) ->
       rw_cells psegs m' pd (zs_cellsA z0 S za zf opq z1) ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_C1) (Z_to_bv 64 (sp - 208)) y3 y4 t0' t1' t2' (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
              (Z_to_bv 64 pd) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64
              (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of
              (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120)) (Z_to_bv
              64 (NS + 16)) t3' t4' t5' t6')
             F (Z_to_bv 64 A_DC_C1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB) (Z_to_bv 64 B) y11 y12 y13
           y14 y15 y16 y17 (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv
           64 (NS + 112)) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS +
           96)) (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 (NS + 120)) (Z_to_bv 64 (pv + 64)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_B) fc None m (seg_rom psegs)).

(** [adcA_ok2] (zlib 1.4): dest->state := NS, NS->strm := dest, memcpy(W, S->window, high_water); at its return + 0x3ec. s3 = S and
    s2 = S + 5888 from here on *)
Definition adcA_ok2 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m0 m : mem)
         (za zf opq W P HH B : Z) (c : dcs) (z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y3 y4 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    adcA_okS RNG sp lo pv pd S NS W P HH B c ->
    adcA_ok0 m0 sp lo pv pd S NS W P HH B za zf opq c z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 x1 x8 x9 x18 x19
                x20 x21 x22 x23 x24 x25 x26 x27 ->
    munch [(sp - 208 - AM_STK, sp - 208); (shadow_of (sp - 208 - AM_STK), shadow_of (sp - 208 - AM_STK) + 512); (NS,
          NS + DC_SIZE); (pd, pd + 112)] m0 m ->
    wmono psegs m0 m -> mem_inv psegs m -> stk_shz0 psegs m (sp - 208) AM_STK ->
    rw_cells psegs m NS (dc_cells (dc_set c (c_strm c) B (c_po c) W P HH (c_ld c) (c_dd c) (c_bd c) (c_sb c))) ->
    rw_cells psegs m pd (zs_cellsA z0 S za zf opq z1) ->
    (forall (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       munch [(sp - 208 - AM_STK, sp - 208); (shadow_of (sp - 208 - AM_STK), shadow_of (sp - 208 - AM_STK) + 512);
             (NS, NS + DC_SIZE); (pd, pd + 112); (W, W + 2 * c_ws c)] m0 m' ->
       wmono psegs m0 m' -> mem_inv psegs m' -> stk_shz0 psegs m' (sp - 208) AM_STK ->
       rw_cells psegs m' NS (dc_cells (dc_set c pd B (c_po c) W P HH (c_ld c) (c_dd c) (c_bd c) (c_sb c))) ->
       rw_cells psegs m' pd (zs_cellsA z0 NS za zf opq z1) ->
       rw_cells psegs m' W [CB (Z.to_nat (2 * c_ws c)) (bblit jw 0 wsrc)] ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_C2) (Z_to_bv 64 (sp - 208)) y3 y4 t0' t1' t2' (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
              (Z_to_bv 64 W) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 S) (Z_to_bv 64 (shadow_of
              (pv + 80))) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS +
              112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120)) (Z_to_bv 64 (NS
              + 16)) t3' t4' t5' t6')
             F (Z_to_bv 64 A_DC_C2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR (Z_to_bv 64 A_DC_C1) (Z_to_bv 64 (sp - 208)) y3 y4 t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 SHB) (Z_to_bv
           64 pd) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv +
           80))) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112)))
           (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120)) (Z_to_bv 64 (NS + 16)) t3
           t4 t5 t6)
          F (Z_to_bv 64 A_DC_C1) fc None m (seg_rom psegs)).

(** [adcA_ok3] (zlib 1.4): memcpy(P, S->prev, 2 * adc_pn c) (the count's three ways: slid, strstart - insert out of range, in range);
    at its return + 0x490 *)
Definition adcA_ok3 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m0 m : mem)
         (za zf opq W P HH B : Z) (c : dcs) (z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y3 y4 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    adcA_okS RNG sp lo pv pd S NS W P HH B c ->
    adcA_ok0 m0 sp lo pv pd S NS W P HH B za zf opq c z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 x1 x8 x9 x18 x19
                x20 x21 x22 x23 x24 x25 x26 x27 ->
    munch [(sp - 208 - AM_STK, sp - 208); (shadow_of (sp - 208 - AM_STK), shadow_of (sp - 208 - AM_STK) + 512); (NS,
          NS + DC_SIZE); (pd, pd + 112); (W, W + 2 * c_ws c)] m0 m ->
    wmono psegs m0 m -> mem_inv psegs m -> stk_shz0 psegs m (sp - 208) AM_STK ->
    rw_cells psegs m NS (dc_cells (dc_set c pd B (c_po c) W P HH (c_ld c) (c_dd c) (c_bd c) (c_sb c))) ->
    rw_cells psegs m pd (zs_cellsA z0 NS za zf opq z1) ->
    rw_cells psegs m W [CB (Z.to_nat (2 * c_ws c)) (bblit jw 0 wsrc)] ->
    (forall (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       munch [(sp - 208 - AM_STK, sp - 208); (shadow_of (sp - 208 - AM_STK), shadow_of (sp - 208 - AM_STK) + 512);
             (NS, NS + DC_SIZE); (pd, pd + 112); (W, W + 2 * c_ws c); (P, P + 2 * c_ws c)] m0 m' ->
       wmono psegs m0 m' -> mem_inv psegs m' -> stk_shz0 psegs m' (sp - 208) AM_STK ->
       rw_cells psegs m' NS (dc_cells (dc_set c pd B (c_po c) W P HH (c_ld c) (c_dd c) (c_bd c) (c_sb c))) ->
       rw_cells psegs m' pd (zs_cellsA z0 NS za zf opq z1) ->
       rw_cells psegs m' W [CB (Z.to_nat (2 * c_ws c)) (bblit jw 0 wsrc)] ->
       rw_cells psegs m' P [CB (Z.to_nat (2 * c_ws c)) (bblit jp 0 psrc)] ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_C3) (Z_to_bv 64 (sp - 208)) y3 y4 t0' t1' t2' (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
              (Z_to_bv 64 P) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 S) (Z_to_bv 64 (shadow_of
              (pv + 80))) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS +
              112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120)) (Z_to_bv 64 (NS
              + 16)) t3' t4' t5' t6')
             F (Z_to_bv 64 A_DC_C3) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR (Z_to_bv 64 A_DC_C2) (Z_to_bv 64 (sp - 208)) y3 y4 t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 SHB) (Z_to_bv
           64 W) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 S) (Z_to_bv 64 (shadow_of (pv + 80)))
           (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64
           (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120)) (Z_to_bv 64 (NS + 16)) t3 t4 t5 t6)
          F (Z_to_bv 64 A_DC_C2) fc None m (seg_rom psegs)).

(** [adcA_ok4] (zlib 1.4): memcpy(H, S->head, 2 * hash_size); at its return + 0x4d4 *)
Definition adcA_ok4 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m0 m : mem)
         (za zf opq W P HH B : Z) (c : dcs) (z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y3 y4 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    adcA_okS RNG sp lo pv pd S NS W P HH B c ->
    adcA_ok0 m0 sp lo pv pd S NS W P HH B za zf opq c z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 x1 x8 x9 x18 x19
                x20 x21 x22 x23 x24 x25 x26 x27 ->
    munch [(sp - 208 - AM_STK, sp - 208); (shadow_of (sp - 208 - AM_STK), shadow_of (sp - 208 - AM_STK) + 512); (NS,
          NS + DC_SIZE); (pd, pd + 112); (W, W + 2 * c_ws c); (P, P + 2 * c_ws c)] m0 m ->
    wmono psegs m0 m -> mem_inv psegs m -> stk_shz0 psegs m (sp - 208) AM_STK ->
    rw_cells psegs m NS (dc_cells (dc_set c pd B (c_po c) W P HH (c_ld c) (c_dd c) (c_bd c) (c_sb c))) ->
    rw_cells psegs m pd (zs_cellsA z0 NS za zf opq z1) ->
    rw_cells psegs m W [CB (Z.to_nat (2 * c_ws c)) (bblit jw 0 wsrc)] ->
    rw_cells psegs m P [CB (Z.to_nat (2 * c_ws c)) (bblit jp 0 psrc)] ->
    (forall (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       munch [(sp - 208 - AM_STK, sp - 208); (shadow_of (sp - 208 - AM_STK), shadow_of (sp - 208 - AM_STK) + 512);
             (NS, NS + DC_SIZE); (pd, pd + 112); (W, W + 2 * c_ws c); (P, P + 2 * c_ws c); (HH, HH + 2 * c_hs c)] m0 m' ->
       wmono psegs m0 m' -> mem_inv psegs m' -> stk_shz0 psegs m' (sp - 208) AM_STK ->
       rw_cells psegs m' NS (dc_cells (dc_set c pd B (c_po c) W P HH (c_ld c) (c_dd c) (c_bd c) (c_sb c))) ->
       rw_cells psegs m' pd (zs_cellsA z0 NS za zf opq z1) ->
       rw_cells psegs m' W [CB (Z.to_nat (2 * c_ws c)) (bblit jw 0 wsrc)] ->
       rw_cells psegs m' P [CB (Z.to_nat (2 * c_ws c)) (bblit jp 0 psrc)] ->
       rw_cells psegs m' HH [CB (Z.to_nat (2 * c_hs c)) (bblit jh 0 hsrc)] ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_C4) (Z_to_bv 64 (sp - 208)) y3 y4 t0' t1' t2' (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
              (Z_to_bv 64 HH) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 S) (Z_to_bv 64
              (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of
              (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120)) (Z_to_bv
              64 (NS + 16)) t3' t4' t5' t6')
             F (Z_to_bv 64 A_DC_C4) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR (Z_to_bv 64 A_DC_C3) (Z_to_bv 64 (sp - 208)) y3 y4 t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 SHB) (Z_to_bv
           64 P) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 S) (Z_to_bv 64 (shadow_of (pv + 80)))
           (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64
           (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120)) (Z_to_bv 64 (NS + 16)) t3 t4 t5 t6)
          F (Z_to_bv 64 A_DC_C3) fc None m (seg_rom psegs)).

(** [adcA_ok5] (zlib 1.4): NS->pending_out := B + (pending_out - pending_buf), memcpy(that, S->pending_out, pending); at its return
    + 0x554 *)
Definition adcA_ok5 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m0 m : mem)
         (za zf opq W P HH B : Z) (c : dcs) (z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y3 y4 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    adcA_okS RNG sp lo pv pd S NS W P HH B c ->
    adcA_ok0 m0 sp lo pv pd S NS W P HH B za zf opq c z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 x1 x8 x9 x18 x19
                x20 x21 x22 x23 x24 x25 x26 x27 ->
    munch [(sp - 208 - AM_STK, sp - 208); (shadow_of (sp - 208 - AM_STK), shadow_of (sp - 208 - AM_STK) + 512); (NS,
          NS + DC_SIZE); (pd, pd + 112); (W, W + 2 * c_ws c); (P, P + 2 * c_ws c); (HH, HH + 2 * c_hs c)] m0 m ->
    wmono psegs m0 m -> mem_inv psegs m -> stk_shz0 psegs m (sp - 208) AM_STK ->
    rw_cells psegs m NS (dc_cells (dc_set c pd B (c_po c) W P HH (c_ld c) (c_dd c) (c_bd c) (c_sb c))) ->
    rw_cells psegs m pd (zs_cellsA z0 NS za zf opq z1) ->
    rw_cells psegs m W [CB (Z.to_nat (2 * c_ws c)) (bblit jw 0 wsrc)] ->
    rw_cells psegs m P [CB (Z.to_nat (2 * c_ws c)) (bblit jp 0 psrc)] ->
    rw_cells psegs m HH [CB (Z.to_nat (2 * c_hs c)) (bblit jh 0 hsrc)] ->
    (forall (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       munch [(sp - 208 - AM_STK, sp - 208); (shadow_of (sp - 208 - AM_STK), shadow_of (sp - 208 - AM_STK) + 512);
             (NS, NS + DC_SIZE); (pd, pd + 112); (W, W + 2 * c_ws c); (P, P + 2 * c_ws c); (HH, HH + 2 * c_hs c); (B,
             B + 4 * c_lb c)] m0 m' ->
       wmono psegs m0 m' -> mem_inv psegs m' -> stk_shz0 psegs m' (sp - 208) AM_STK ->
       rw_cells psegs m' NS (dc_cells (dc_set c pd B (B + (c_po c - c_pb c)) W P HH (c_ld c) (c_dd c) (c_bd c) (c_sb c))) ->
       rw_cells psegs m' pd (zs_cellsA z0 NS za zf opq z1) ->
       rw_cells psegs m' W [CB (Z.to_nat (2 * c_ws c)) (bblit jw 0 wsrc)] ->
       rw_cells psegs m' P [CB (Z.to_nat (2 * c_ws c)) (bblit jp 0 psrc)] ->
       rw_cells psegs m' HH [CB (Z.to_nat (2 * c_hs c)) (bblit jh 0 hsrc)] ->
       rw_cells psegs m' B [CB (Z.to_nat (4 * c_lb c)) (bblit jb (c_po c - c_pb c) bsrc)] ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_C5) (Z_to_bv 64 (sp - 208)) y3 y4 t0' t1' t2' (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
              (Z_to_bv 64 (B + (c_po c - c_pb c))) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 S)
              (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv
              64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS +
              120)) (Z_to_bv 64 (NS + 16)) t3' t4' t5' t6')
             F (Z_to_bv 64 A_DC_C5) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR (Z_to_bv 64 A_DC_C4) (Z_to_bv 64 (sp - 208)) y3 y4 t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 SHB) (Z_to_bv
           64 HH) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 S) (Z_to_bv 64 (shadow_of (pv + 80)))
           (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64
           (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120)) (Z_to_bv 64 (NS + 16)) t3 t4 t5 t6)
          F (Z_to_bv 64 A_DC_C4) fc None m (seg_rom psegs)).

(** [adcA_ok6] (zlib 1.4): NS->sym_buf := B + lit_bufsize, memcpy(that, S->sym_buf, sym_next); at its return + 0x5bc. s3 = NS + 2047
    and s2 = NS + 2904 from here on *)
Definition adcA_ok6 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m0 m : mem)
         (za zf opq W P HH B : Z) (c : dcs) (z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y3 y4 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    adcA_okS RNG sp lo pv pd S NS W P HH B c ->
    adcA_ok0 m0 sp lo pv pd S NS W P HH B za zf opq c z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 x1 x8 x9 x18 x19
                x20 x21 x22 x23 x24 x25 x26 x27 ->
    munch [(sp - 208 - AM_STK, sp - 208); (shadow_of (sp - 208 - AM_STK), shadow_of (sp - 208 - AM_STK) + 512); (NS,
          NS + DC_SIZE); (pd, pd + 112); (W, W + 2 * c_ws c); (P, P + 2 * c_ws c); (HH, HH + 2 * c_hs c); (B, B + 4 *
          c_lb c)] m0 m ->
    wmono psegs m0 m -> mem_inv psegs m -> stk_shz0 psegs m (sp - 208) AM_STK ->
    rw_cells psegs m NS (dc_cells (dc_set c pd B (B + (c_po c - c_pb c)) W P HH (c_ld c) (c_dd c) (c_bd c) (c_sb c))) ->
    rw_cells psegs m pd (zs_cellsA z0 NS za zf opq z1) ->
    rw_cells psegs m W [CB (Z.to_nat (2 * c_ws c)) (bblit jw 0 wsrc)] ->
    rw_cells psegs m P [CB (Z.to_nat (2 * c_ws c)) (bblit jp 0 psrc)] ->
    rw_cells psegs m HH [CB (Z.to_nat (2 * c_hs c)) (bblit jh 0 hsrc)] ->
    rw_cells psegs m B [CB (Z.to_nat (4 * c_lb c)) (bblit jb (c_po c - c_pb c) bsrc)] ->
    (forall (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       munch [(sp - 208 - AM_STK, sp - 208); (shadow_of (sp - 208 - AM_STK), shadow_of (sp - 208 - AM_STK) + 512);
             (NS, NS + DC_SIZE); (pd, pd + 112); (W, W + 2 * c_ws c); (P, P + 2 * c_ws c); (HH, HH + 2 * c_hs c); (B,
             B + 4 * c_lb c)] m0 m' ->
       wmono psegs m0 m' -> mem_inv psegs m' -> stk_shz0 psegs m' (sp - 208) AM_STK ->
       rw_cells psegs m' NS (dc_cells (dc_set c pd B (B + (c_po c - c_pb c)) W P HH (c_ld c) (c_dd c) (c_bd c) (B + c_lb c))) ->
       rw_cells psegs m' pd (zs_cellsA z0 NS za zf opq z1) ->
       rw_cells psegs m' W [CB (Z.to_nat (2 * c_ws c)) (bblit jw 0 wsrc)] ->
       rw_cells psegs m' P [CB (Z.to_nat (2 * c_ws c)) (bblit jp 0 psrc)] ->
       rw_cells psegs m' HH [CB (Z.to_nat (2 * c_hs c)) (bblit jh 0 hsrc)] ->
       rw_cells psegs m' B [CB (Z.to_nat (4 * c_lb c)) (bblit (bblit jb (c_po c - c_pb c) bsrc) (c_lb c) ysrc)] ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_C6) (Z_to_bv 64 (sp - 208)) y3 y4 t0' t1' t2' (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
              (Z_to_bv 64 (B + c_lb c)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (NS + 2904)) (Z_to_bv 64 (NS + 2047))
              (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv
              64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS +
              120)) (Z_to_bv 64 (NS + 16)) t3' t4' t5' t6')
             F (Z_to_bv 64 A_DC_C6) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR (Z_to_bv 64 A_DC_C5) (Z_to_bv 64 (sp - 208)) y3 y4 t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 SHB) (Z_to_bv
           64 (B + (c_po c - c_pb c))) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 S) (Z_to_bv 64
           (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of
           (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120)) (Z_to_bv 64
           (NS + 16)) t3 t4 t5 t6)
          F (Z_to_bv 64 A_DC_C5) fc None m (seg_rom psegs)).

(** [adcA_ok7] (zlib 1.4): the three dyn_tree pointers (NS + 2904 / 2928 / 2952 := NS + 212 / 2504 / 2748), the epilogue; return Z_OK *)
Definition adcA_ok7 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m0 m : mem)
         (za zf opq W P HH B : Z) (c : dcs) (z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y3 y4 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    adcA_okS RNG sp lo pv pd S NS W P HH B c ->
    adcA_ok0 m0 sp lo pv pd S NS W P HH B za zf opq c z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 x1 x8 x9 x18 x19
                x20 x21 x22 x23 x24 x25 x26 x27 ->
    munch [(sp - 208 - AM_STK, sp - 208); (shadow_of (sp - 208 - AM_STK), shadow_of (sp - 208 - AM_STK) + 512); (NS,
          NS + DC_SIZE); (pd, pd + 112); (W, W + 2 * c_ws c); (P, P + 2 * c_ws c); (HH, HH + 2 * c_hs c); (B, B + 4 *
          c_lb c)] m0 m ->
    wmono psegs m0 m -> mem_inv psegs m -> stk_shz0 psegs m (sp - 208) AM_STK ->
    rw_cells psegs m NS (dc_cells (dc_set c pd B (B + (c_po c - c_pb c)) W P HH (c_ld c) (c_dd c) (c_bd c) (B + c_lb c))) ->
    rw_cells psegs m pd (zs_cellsA z0 NS za zf opq z1) ->
    rw_cells psegs m W [CB (Z.to_nat (2 * c_ws c)) (bblit jw 0 wsrc)] ->
    rw_cells psegs m P [CB (Z.to_nat (2 * c_ws c)) (bblit jp 0 psrc)] ->
    rw_cells psegs m HH [CB (Z.to_nat (2 * c_hs c)) (bblit jh 0 hsrc)] ->
    rw_cells psegs m B [CB (Z.to_nat (4 * c_lb c)) (bblit (bblit jb (c_po c - c_pb c) bsrc) (c_lb c) ysrc)] ->
    (forall (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       munch [(sp - 208 - AM_STK, sp - 208); (shadow_of (sp - 208 - AM_STK), shadow_of (sp - 208 - AM_STK) + 512);
             (NS, NS + DC_SIZE); (pd, pd + 112); (W, W + 2 * c_ws c); (P, P + 2 * c_ws c); (HH, HH + 2 * c_hs c); (B,
             B + 4 * c_lb c)] m0 m' ->
       wmono psegs m0 m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp ->
       stk_shz0 psegs m' (sp - 208) AM_STK ->
       rw_cells psegs m' NS (dc_cells (dc_set c pd B (B + (c_po c - c_pb c)) W P HH (NS + 212) (NS + 2504) (NS + 2748) (B + c_lb c))) -> rw_cells psegs m' pd (zs_cellsA z0 NS za zf opq z1) ->
       rw_cells psegs m' W [CB (Z.to_nat (2 * c_ws c)) (bblit jw 0 wsrc)] ->
       rw_cells psegs m' P [CB (Z.to_nat (2 * c_ws c)) (bblit jp 0 psrc)] ->
       rw_cells psegs m' HH [CB (Z.to_nat (2 * c_hs c)) (bblit jh 0 hsrc)] ->
       rw_cells psegs m' B [CB (Z.to_nat (4 * c_lb c)) (bblit (bblit jb (c_po c - c_pb c) bsrc) (c_lb c) ysrc)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 t0' t1' t2' x8 x9 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7'
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3' t4' t5' t6') F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR (Z_to_bv 64 A_DC_C6) (Z_to_bv 64 (sp - 208)) y3 y4 t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 SHB) (Z_to_bv
           64 (B + c_lb c)) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (NS + 2904)) (Z_to_bv 64 (NS + 2047)) (Z_to_bv 64
           (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of
           (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120)) (Z_to_bv 64
           (NS + 16)) t3 t4 t5 t6)
          F (Z_to_bv 64 A_DC_C6) fc None m (seg_rom psegs)).

End Stmts.
