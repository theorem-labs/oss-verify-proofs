(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(*              (               ),           , edition r0 of D17b/Both/DUA/Zd/A_drStmt.v (b5's text, seat of             ;
   no row in           ; this edition is on team-lead's word, relaying                         code points are a hand's).
   BASE: the moved copy in trial tree tdl, md5                                   ONLY CHANGE: in cfg_tab_bytesA (the 160
   bytes of configuration_table), the low three bytes of the ten compress_func pointers become the 17b image's (the
   table's ten value rows are unchanged): deflate_stored <11-15 addr> -> <11-15 addr> (row 0: 240 183 9 -> 8 170 9), deflate_fast
   <11-15 addr> -> <11-15 addr> (rows 1-3: 132 242 9 -> 156 228 9), deflate_slow <11-15 addr> -> <11-15 addr> (rows 4-9: 8 10 10 -> 32 252
   9) = AddrAU.f_deflate_stored / f_deflate_fast / f_deflate_slow at 17b (prep-d17b                ). The image's 17b
   bytes are exactly these: the tp1 build of ZdReset2A1 l.176 printed them as the image's read (vm_compute) against the
   patched literal. The comments below still name the patched numbers (<11-15 addr>, <11-15 addr> ..). *)
(* BOTH-image text Both/DUA/Zd/A_drStmt.v (b5 (                ), seat of             ,           ), handed in in
                        NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a statement text's twin by conversion: Require lines, the image's length, the call's return address (deflateResetKeep's: + 0x2c in both images); the configuration table's bytes are replaced by the both ELF's in a second step (                      )
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* reloc14 01ea80c59af9226544043b7b52d9be26 *)
(*              (ASan deflate,                      item 5): deflateReset on the set-16 dsl ASan image (<11-15 addr>,
   278 insns), in the footprint form, cut as U's DU/Zd/ZdReset2RawU: machine pieces in evtF. The body
   (partd/dis/a_deflateReset.s): a 32-byte frame (ra, s0 - s2), the call of deflateResetKeep (A_drkStmt's pieces; the
   walk stops at its entry and resumes at its return), and on Z_OK lm_init inline: window_size := 2 * w_size,
   CLEAR_HASH (head[hash_size - 1] := 0 and __asan_memset(head, 0, 2 * (hash_size - 1))), the configuration_table row of
   the level (max_lazy_match, good_match, nice_match, max_chain_length), and the match state (strstart, block_start,
   lookahead, insert, match_length = prev_length = MIN_MATCH - 1, match_available, ins_h). Every access is
   shadow-checked, the configuration table's too (an instrumented global in .data.rel.ro). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.

Definition A_DR : Z := AddrAU.f_deflateReset.            (** <11-15 addr> *)
Definition A_DR_RA : Z := AddrAU.f_deflateReset + 0x2c.  (** <11-15 addr>: deflateResetKeep's return address *)

(** zmodel's row (good, lazy, nice, chain) of the level (U: ZdReset2RawU) *)
Definition cfgA_good (l : Z) : Z := fst (fst (fst (DeflateLz.configuration_table l))).
Definition cfgA_lazy (l : Z) : Z := snd (fst (fst (DeflateLz.configuration_table l))).
Definition cfgA_nice (l : Z) : Z := snd (fst (DeflateLz.configuration_table l)).
Definition cfgA_chain (l : Z) : Z := snd (DeflateLz.configuration_table l).

(** deflate.c's configuration_table as the BOTH image holds it (.data.rel.ro, read through the overlay): the 160 bytes
    at <11-15 addr> (AddrAU.d_configuration_table in the both address module) of the both ELF, as a literal so no walk
    evaluates the image: 10 rows of good_length, max_lazy, nice_length, max_chain (u16 each) and the compress_func:
    in the both image deflate_stored <11-15 addr>, deflate_fast <11-15 addr>, deflate_slow <11-15 addr> (the ASan image, at
    <11-15 addr>: <11-15 addr>, <11-15 addr>, <11-15 addr>).
    b5             THE WHOLE LITERAL IS READ FROM THE BOTH ELF (                     on
                                                           , md5         ;                        ): the ten value
    rows equal the ASan image's, the ten pointers are the both image's *)
Definition cfg_tab_bytesA : list byte :=
  [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 8; Z_to_bv 8 170; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 4; Z_to_bv 8 0; Z_to_bv 8 4; Z_to_bv 8 0; Z_to_bv 8 8; Z_to_bv 8 0; Z_to_bv 8 4; Z_to_bv 8 0;
   Z_to_bv 8 156; Z_to_bv 8 228; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 4; Z_to_bv 8 0; Z_to_bv 8 5; Z_to_bv 8 0; Z_to_bv 8 16; Z_to_bv 8 0; Z_to_bv 8 8; Z_to_bv 8 0;
   Z_to_bv 8 156; Z_to_bv 8 228; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 4; Z_to_bv 8 0; Z_to_bv 8 6; Z_to_bv 8 0; Z_to_bv 8 32; Z_to_bv 8 0; Z_to_bv 8 32; Z_to_bv 8 0;
   Z_to_bv 8 156; Z_to_bv 8 228; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 4; Z_to_bv 8 0; Z_to_bv 8 4; Z_to_bv 8 0; Z_to_bv 8 16; Z_to_bv 8 0; Z_to_bv 8 16; Z_to_bv 8 0;
   Z_to_bv 8 32; Z_to_bv 8 252; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 8; Z_to_bv 8 0; Z_to_bv 8 16; Z_to_bv 8 0; Z_to_bv 8 32; Z_to_bv 8 0; Z_to_bv 8 32; Z_to_bv 8 0;
   Z_to_bv 8 32; Z_to_bv 8 252; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 8; Z_to_bv 8 0; Z_to_bv 8 16; Z_to_bv 8 0; Z_to_bv 8 128; Z_to_bv 8 0; Z_to_bv 8 128; Z_to_bv 8 0;
   Z_to_bv 8 32; Z_to_bv 8 252; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 8; Z_to_bv 8 0; Z_to_bv 8 32; Z_to_bv 8 0; Z_to_bv 8 128; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 1;
   Z_to_bv 8 32; Z_to_bv 8 252; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 32; Z_to_bv 8 0; Z_to_bv 8 128; Z_to_bv 8 0; Z_to_bv 8 2; Z_to_bv 8 1; Z_to_bv 8 0; Z_to_bv 8 4;
   Z_to_bv 8 32; Z_to_bv 8 252; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 32; Z_to_bv 8 0; Z_to_bv 8 2; Z_to_bv 8 1; Z_to_bv 8 2; Z_to_bv 8 1; Z_to_bv 8 0; Z_to_bv 8 16;
   Z_to_bv 8 32; Z_to_bv 8 252; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0].

(** one level's row of the table, as the walk reads it (good_length, max_lazy, nice_length, max_chain); a caller gets
    it from the table's bytes, cfg_tab_bytesA, by the level *)
Definition cfgA_row (lv : Z) : list cell :=
  [C2 (Z_to_bv 64 (cfgA_good lv)); C2 (Z_to_bv 64 (cfgA_lazy lv)); C2 (Z_to_bv 64 (cfgA_nice lv));
   C2 (Z_to_bv 64 (cfgA_chain lv))].

(** zlib 1.4 (                 ): the frame at sp - 48: an 8-byte slot the prologue does not write, then s3, s2,
    s1, s0, ra (at 1.3.1 it was 32 bytes: s2, s1, s0, ra) *)
Definition drA_frame (sp : Z) (m : mem) (x1 x8 x9 x18 x19 : word) : Prop :=
  exists j : list byte, rw_cells psegs m (sp - 48) [CB 8 j; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

(** the match state block S + 152 .. S + 212: block_start, match_length, prev_match, match_available, strstart,
    match_start, lookahead, prev_length, max_chain_length, max_lazy_match, level, strategy, good_match, nice_match *)
Definition drA_ms (bs ml pm ma ss msx la pl mc mlz lv st gm nm : word) : list cell :=
  [C8 bs; C4 ml; C4 pm; C4 ma; C4 ss; C4 msx; C4 la; C4 pl; C4 mc; C4 mlz; C4 lv; C4 st; C4 gm; C4 nm].

(** where things lie: the frame and __asan_memset's stack window [sp - 48 - AM_STK, sp - 48) on the thread stack in
    HighMem; the z_stream pv, the state S and the hash head hd (application memory) apart from both and from each other *)
Definition drA_geo (sp lo pv S hd hs : Z) : Prop :=
  lo + 48 + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 48 - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 5968 /\ (S + 5968 <= lo \/ sp <= S)
  /\ 0 < hd /\ hd mod 8 = 0 /\ amem_rng hd (2 * hs) /\ (hd + 2 * hs <= lo \/ sp <= hd)
  /\ (pv + 112 <= S \/ S + 5968 <= pv) /\ (hd + 2 * hs <= S \/ S + 5968 <= hd) /\ (hd + 2 * hs <= pv \/ pv + 112 <= hd)
  /\ AddrAU.img_hi <= S /\ AddrAU.img_hi <= pv /\ AddrAU.img_hi <= hd /\ AddrAU.img_hi <= lo.

(** the footprint: the image, the frame with the memset window, the z_stream, the state, the head with their shadow,
    the configuration table's shadow, and the shadow window __asan_memset checks around the head *)
Definition drA_fp (RNG : footprint) (sp pv S hd hs : Z) : Prop :=
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ rng RNG (sp - 48 - AM_STK) (48 + AM_STK)
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14
  /\ rng RNG S 5968 /\ rng RNG (shadow_of S) 746
  /\ rng RNG hd (2 * hs) /\ rng RNG (shadow_of hd) (Z.of_nat (nshz hd (2 * hs)))
  /\ rng RNG (shadow_of AddrAU.d_configuration_table) 20
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG hd (2 * (hs - 1)).

Section Stmts.
Context {rc : runConstT}.

(** [adrA_enter]: the prologue: at deflateResetKeep's entry with a0 = pv, ra = A_DR_RA; s0 = pv, s1 = SHB *)
Definition adrA_enter : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
            : word),
    lo + 48 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 48 ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (sp - 48) 48 ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    (forall (m' : mem) (a1 : word),
       munch [(sp - 48, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 48) ->
       drA_frame sp m' x1 x8 x9 x18 x19 ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_DR_RA) (Z_to_bv 64 (sp - 48)) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 pv) a1 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 A_DRK) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DR) fc None m (seg_rom psegs)).

(** [adrA_lm]: back from deflateResetKeep with Z_OK at A_DR_RA: lm_init, the epilogue, return Z_OK (U: dr_lm1 +
    the memset + dr_lm2) *)
Definition adrA_lm : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeR6a.asan_memset_run6aR ->
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S hd hs wsz lv : Z) (Q : machine_state -> Prop)
         (m : mem) (jws jih : word) (jh : list byte) (jhl : word)
         (bs ml pm ma ss msx la pl mc mlz st gm nm jins jmt jsl : word)
         (x1 x8 x9 x18 x19 : word)
         (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
            : word),
    drA_geo sp lo pv S hd hs -> drA_fp RNG sp pv S hd hs ->
    stk psegs m lo (sp - 48) -> mem_inv psegs m -> rt_cellsA m -> stk_shz0 psegs m (sp - 48) AM_STK ->
    drA_frame sp m x1 x8 x9 x18 x19 ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] ->
    rw_cells psegs m (S + 80) [C4 (Z_to_bv 64 wsz)] -> rw_cells psegs m (S + 104) [C8 jws] ->
    rw_cells psegs m (S + 120) [C8 (Z_to_bv 64 hd); C4 jih; C4 (Z_to_bv 64 hs)] ->
    rw_cells psegs m (S + 152) (drA_ms bs ml pm ma ss msx la pl mc mlz (Z_to_bv 64 lv) st gm nm) ->
    rw_cells psegs m (S + 5928) [C4 jmt; C4 jins] -> rw_cells psegs m (S + 5960) [C4 jsl] ->
    rw_cells psegs m hd [CB (Z.to_nat (2 * (hs - 1))) jh] -> rw_cells psegs m (hd + 2 * (hs - 1)) [C2 jhl] ->
    ro_cells psegs m (AddrAU.d_configuration_table + 16 * lv) (cfgA_row lv) ->
    shz0 psegs m pv 112 -> shz0 psegs m S 5968 -> shz0 psegs m hd (2 * hs) ->
    shz0 psegs m AddrAU.d_configuration_table 160 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m hd (2 * (hs - 1)) ->
    0 <= wsz < 2 ^ 31 -> 256 <= hs <= 65536 -> 0 <= lv <= 9 ->
    (forall (m' : mem) (z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       munch [(sp - 48 - AM_STK, sp); (shadow_of (sp - 48 - AM_STK), shadow_of (sp - 48));
              (S + 104, S + 112); (S + 128, S + 132); (S + 152, S + 212); (S + 5928, S + 5936); (S + 5960, S + 5964);
              (hd, hd + 2 * hs)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp -> stk_shz0 psegs m' (sp - 48) AM_STK ->
       rw_cells psegs m' (S + 104) [C8 (Z_to_bv 64 (2 * wsz))] ->
       rw_cells psegs m' (S + 120) [C8 (Z_to_bv 64 hd); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 hs)] ->
       rw_cells psegs m' (S + 152)
         (drA_ms (Z_to_bv 64 0) (Z_to_bv 64 2) pm (Z_to_bv 64 0) (Z_to_bv 64 0) msx (Z_to_bv 64 0) (Z_to_bv 64 2)
                 (Z_to_bv 64 (cfgA_chain lv)) (Z_to_bv 64 (cfgA_lazy lv)) (Z_to_bv 64 lv) st
                 (Z_to_bv 64 (cfgA_good lv)) (Z_to_bv 64 (cfgA_nice lv))) ->
       rw_cells psegs m' (S + 5928) [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)] ->
       rw_cells psegs m' (S + 5960) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegs m' hd [CB (Z.to_nat (2 * (hs - 1))) (repeat (Z_to_bv 8 0) (Z.to_nat (2 * (hs - 1))))] ->
       rw_cells psegs m' (hd + 2 * (hs - 1)) [C2 (Z_to_bv 64 0)] ->
       evtF psegs RNG Q
         (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 z5 z6 z7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 z16 z17
                  x18 x19 y20 y21 y22 y23 y24 y25 y26 y27 z28 z29 z30 z31)
             F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 48)) y3 y4 y5 y6 y7 (Z_to_bv 64 pv) (Z_to_bv 64 SHB) (Z_to_bv 64 0) y11 y12 y13 y14
               y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DR_RA) fc None m (seg_rom psegs)).

End Stmts.
