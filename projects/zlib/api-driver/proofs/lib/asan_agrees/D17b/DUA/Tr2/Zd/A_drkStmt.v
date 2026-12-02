(* reloc14 788e3b064e9323bf45e18eb55e61019a *)
(*                          (            ,        row 33): r2 port of         D17b/DUA/Zd/A_drkStmt.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_drkStmt. *)
(*              (ASan deflate,                      item 5): deflateResetKeep on the set-16 dsl ASan image ([a1115],
   196 insns), in the footprint form, cut as U's DU/Zd/ZdResetRawU: machine pieces in evtF. The body
   (partd/dis/a_deflateResetKeep.s): deflateStateCheck (strm, zalloc, zfree, state <> NULL; state->strm = strm; a legal
   status), total_in := 0, __asan_memset(strm + 40, 0, 16) (total_out and msg), data_type := Z_UNKNOWN, pending := 0,
   pending_out := pending_buf, wrap := |wrap|, status := (wrap == 2 ? GZIP_STATE : INIT_STATE),
   adler := (wrap == 2 ? crc32(0, NULL, 0) : adler32(0, NULL, 0)), last_flush := -2, then _tr_init(s) and Z_OK. As on U,
   the walk stops at _tr_init's entry and resumes at its return (unit-d owns _tr_init's contract on ASan). Every field
   access is shadow-checked; __asan_memset is mmap-port's rw_cells contract (D6A/CalleeR6a.asan_memset_run6aR), and the
   two null checksum calls are the contracts [adler0_runA] / [crc0_runA] below (their walks: A_ck0F). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.

Definition A_DRK : Z := AddrA.f_deflateResetKeep.            (** [a1115] *)
Definition A_DRK_TI : Z := AddrA.f_deflateResetKeep + 0x29c.  (** [a1115]: jal _tr_init *)
Definition A_DRK_RA : Z := AddrA.f_deflateResetKeep + 0x2a0.  (** [a1115]: _tr_init's return address *)

(** the wrapper after the reset: a finished stream's negative wrap comes back positive (U: ZdResetRawU.rk_wrap) *)
Definition drk_wrap (wr : Z) : Z := if wr <? 0 then - wr else wr.
(** status := wrap == 2 ? GZIP_STATE : INIT_STATE; adler := the null checksum of that wrapper *)
Definition drk_status (wr : Z) : Z := if drk_wrap wr =? 2 then 57 else 42.
Definition drk_adler (wr : Z) : Z := if drk_wrap wr =? 2 then 0 else 1.
(** deflateStateCheck's legal statuses: INIT, GZIP, EXTRA, NAME, COMMENT, HCRC, BUSY, FINISH *)
Definition drk_status_ok (st : Z) : Prop := In st [42; 57; 69; 73; 91; 103; 113; 666].

(** the frame at sp - 48: s4 .. s0 and ra *)
Definition drkA_frame (sp : Z) (m : mem) (x1 x8 x9 x18 x19 x20 : word) : Prop :=
  rw_cells psegs m (sp - 48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

(** where things lie: the frame and the callees' stack window [sp - 48 - AM_STK, sp - 48) on the thread stack in
    HighMem; the z_stream pv and the state S (application memory) apart from both and from each other *)
Definition drkA_geo (sp lo pv S : Z) : Prop :=
  lo + 48 + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 48 - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 5968 /\ (S + 5968 <= lo \/ sp <= S)
  /\ (pv + 112 <= S \/ S + 5968 <= pv) /\ AddrA.img_hi <= S /\ AddrA.img_hi <= pv /\ AddrA.img_hi <= lo.

(** the footprint: the image, the frame with the callees' stack window, the z_stream and the state's first 80 bytes,
    with their shadow, and the shadow window __asan_memset checks around total_out / msg *)
Definition drkA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG (sp - 48 - AM_STK) (48 + AM_STK)
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14
  /\ rng RNG S 5968 /\ rng RNG (shadow_of S) 746
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG (pv + 40) 16.

(** the z_stream's fields deflateResetKeep reads or writes: total_in, total_out / msg (16 bytes), state / zalloc /
    zfree, data_type, adler *)
Definition drk_strm (m : mem) (pv S : Z) (tin : word) (tom : list byte) (za zf : Z) (dt adl : word) : Prop :=
  rw_cells psegs m (pv + 16) [C8 tin] /\ rw_cells psegs m (pv + 40) [CB 16 tom]
  /\ rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)]
  /\ rw_cells psegs m (pv + 88) [C4 dt] /\ rw_cells psegs m (pv + 96) [C8 adl].

(** the state's fields it reads or writes: strm, status, pending_buf, pending_out, pending, wrap, last_flush *)
Definition drk_state (m : mem) (pv S st pb : Z) (po pend : word) (wr : Z) (lf : word) : Prop :=
  rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] /\ rw_cells psegs m (S + 16) [C8 (Z_to_bv 64 pb)]
  /\ rw_cells psegs m (S + 32) [C8 po; C8 pend; C4 (Z_to_bv 64 wr)] /\ rw_cells psegs m (S + 76) [C4 lf].

(** zlib 1.4 (                 ): the fields the 1.4 code adds before _tr_init: gzhead (cleared), level (read) and
    matches (read at level 0: it survives _tr_init) *)
Definition drk_state14 (m : mem) (S : Z) (gz : word) (lv mt : Z) : Prop :=
  rw_cells psegs m (S + 56) [C8 gz] /\ rw_cells psegs m (S + 196) [C4 (Z_to_bv 64 lv)]
  /\ rw_cells psegs m (S + 5928) [C4 (Z_to_bv 64 mt)].

(** zlib 1.4: the match state deflateResetKeep sets after _tr_init: block_start, prev_length, match_available,
    strstart (read), lookahead, match_length *)
Definition drk_match (m : mem) (S : Z) (bs pl ma : word) (ss : Z) (la ml : word) : Prop :=
  rw_cells psegs m (S + 152) [C8 bs] /\ rw_cells psegs m (S + 160) [C4 pl] /\ rw_cells psegs m (S + 168) [C4 ma]
  /\ rw_cells psegs m (S + 172) [C4 (Z_to_bv 64 ss)] /\ rw_cells psegs m (S + 180) [C4 la]
  /\ rw_cells psegs m (S + 184) [C4 ml].

Section Stmts.
Context {rc : runConstT}.

(** [adler0_runA] / [crc0_runA]: adler32(0, NULL, 0) returns 1, crc32(0, NULL, 0) returns 0 (the thunks' tail calls
    into adler32_z / crc32_z, whose prologues save s0 - s11 in a 160 / 144-byte frame and whose Z_NULL paths restore
    them and return); memory changes only in that frame *)
Definition adler0_runA : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo : Z) (Q : machine_state -> Prop) (m : mem)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    lo + 160 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 160 ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (sp - 160) 160 ->
    (forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       munch [(sp - 160, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp ->
       evtF psegs RNG Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 1) y11 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrA.f_adler32) fc None m (seg_rom psegs)).

Definition crc0_runA : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo : Z) (Q : machine_state -> Prop) (m : mem)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    lo + 144 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 144 ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (sp - 144) 144 ->
    (forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       munch [(sp - 144, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp ->
       evtF psegs RNG Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrA.f_crc32) fc None m (seg_rom psegs)).

(** [adrkA_enter]: the prologue, deflateStateCheck on a legal stream, the resets, the null checksum: at _tr_init's
    entry with a0 = S, ra = A_DRK_RA (U: ZdResetRawU's rk_entry .. rk_tr). s0 = S, s1 = pv + 88, s2 = SHB, s3 = pv,
    s4 = shadow_of (pv + 56); s5 - s11, gp and tp are the caller's. *)
Definition adrkA_enter : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeR6a.asan_memset_run6aR -> adler0_runA -> crc0_runA ->
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (tin : word) (tom : list byte) (za zf : Z) (dt adl : word) (st pb : Z) (po pend : word) (wr : Z) (lf gz : word)
         (lv mt : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
            : word),
    drkA_geo sp lo pv S -> drkA_fp RNG sp pv S ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m -> stk_shz0 psegs m (sp - 48) AM_STK ->
    drk_strm m pv S tin tom za zf dt adl -> drk_state m pv S st pb po pend wr lf ->
    drk_state14 m S gz lv mt ->
    shz0 psegs m pv 112 -> shz0 psegs m S 5968 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m (pv + 40) 16 ->
    0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st -> 0 <= pb < 2 ^ 64 -> -2 ^ 31 < wr < 2 ^ 31 ->
    -2 ^ 31 <= lv < 2 ^ 31 -> -2 ^ 31 <= mt < 2 ^ 31 ->
    (forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       munch [(sp - 48 - AM_STK, sp); (shadow_of (sp - 48 - AM_STK), shadow_of (sp - 48));
              (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 104); (S + 8, S + 12); (S + 32, S + 52);
              (S + 76, S + 80); (S + 56, S + 64)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 48) ->
       stk_shz0 psegs m' (sp - 48) AM_STK -> drkA_frame sp m' x1 x8 x9 x18 x19 x20 ->
       drk_strm m' pv S (Z_to_bv 64 0) (repeat (Z_to_bv 8 0) 16) za zf (Z_to_bv 64 2) (Z_to_bv 64 (drk_adler wr)) ->
       drk_state m' pv S (drk_status wr) pb (Z_to_bv 64 pb) (Z_to_bv 64 0) (drk_wrap wr) (Z_to_bv 64 (-2)) ->
       drk_state14 m' S (Z_to_bv 64 0) lv mt ->
       shz0 psegs m' pv 112 -> shz0 psegs m' S 5968 ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_DRK_RA) (Z_to_bv 64 (sp - 48)) x3 x4 y5 y6 y7 (Z_to_bv 64 S)
                  (Z_to_bv 64 (if lv =? 0 then mt else 0))
                  (Z_to_bv 64 S) y11 y12 y13 y14 y15 y16 y17
                  (Z_to_bv 64 SHB) (Z_to_bv 64 pv) (Z_to_bv 64 (shadow_of (pv + 56))) x21 x22 x23 x24 x25 x26 x27
                  y28 y29 y30 y31)
             F (Z_to_bv 64 AddrA.f__tr_init) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DRK) fc None m (seg_rom psegs)).

(** [adrkA_ret] (zlib 1.4): back from _tr_init at A_DRK_RA with s0 = S, s1 = k (the matches value to keep), s2 = SHB:
    matches := k, block_start := strstart (zero-extended), lookahead := 0, match_length := 2, prev_length := 2,
    match_available := 0, a0 := Z_OK, the epilogue, return to the caller (1.3.1: a0 := Z_OK and the epilogue only) *)
Definition adrkA_ret : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (k ss : Z) (mt0 bs pl ma la ml : word)
         (x1 x8 x9 x18 x19 x20 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
            : word),
    drkA_geo sp lo pv S -> drkA_fp RNG sp pv S ->
    stk psegs m lo (sp - 48) -> mem_inv psegs m -> rt_cellsA m -> drkA_frame sp m x1 x8 x9 x18 x19 x20 ->
    rw_cells psegs m (S + 5928) [C4 mt0] -> drk_match m S bs pl ma ss la ml ->
    shz0 psegs m S 5968 -> -2 ^ 31 <= k < 2 ^ 31 -> 0 <= ss < 2 ^ 32 ->
    (forall (m' : mem) (a1' a2' : word),
       munch [(sp - 48, sp); (S + 152, S + 164); (S + 168, S + 172); (S + 180, S + 188); (S + 5928, S + 5932)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 5928) [C4 (Z_to_bv 64 k)] ->
       drk_match m' S (Z_to_bv 64 ss) (Z_to_bv 64 2) (Z_to_bv 64 0) ss (Z_to_bv 64 0) (Z_to_bv 64 2) ->
       shz0 psegs m' S 5968 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) a1' a2' y13 y14 y15 y16 y17
                 x18 x19 x20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 48)) y3 y4 y5 y6 y7 (Z_to_bv 64 S) (Z_to_bv 64 k) y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 SHB) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DRK_RA) fc None m (seg_rom psegs)).

End Stmts.
