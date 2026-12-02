(* reloc14 3880e62ec005c06b8d1af6d772c5bbed *)
(*                          (            ,        row 33): r2 port of         D17b/DUA/Zd/A_deStmt.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_deStmt. *)
(*              (ASan deflate,                       deflateEnd after step 2; stated early for deflateInit2_'s failure
   path and        's       arm 25): deflateEnd on the set-16 dsl ASan image ([a1115], 238 insns), in the footprint form,
   cut as pc-inflate's DUA/Zi/A_iendStmt is: machine pieces in evtF that stop at each zfree hook entry, the arm running the
   hook (A_hookStmt.zfree_hookA) between them. The body (partd/dis/a_deflateEnd.s): deflateStateCheck (strm, zalloc,
   zfree, state <> NULL; state->strm = strm; a legal status), status := state->status, then TRY_FREE of pending_buf,
   head, prev and window (each: zfree(opaque, p) if p <> NULL), then zfree(opaque, state), strm->state := NULL and
   return (status == BUSY_STATE ? Z_DATA_ERROR : Z_OK). Every field read is shadow-checked; the calls are `jalr` through
   strm->zfree, so a piece stops at the hook's entry with ra the return address. Between the calls the registers are:
   s0 = pv + 56, s1 = pv + 72, s2 = pv + 80, s3 = SHB, s4 / s5 = the shadow of pv + 56 / pv + 72, s6 = status, s7 = pv
   (so s0 = strm + 56 at every call, as in inflateEnd). Only legal streams are covered (the deflateStateCheck failure
   returns are not stated). The chain: enterW / enter0 (pending_buf), then [back ; tfW / tf0] for head, prev, window
   (ade_tab), then st (zfree of the state) and ret.
   Release path (          ,               ): adeA_ret, the piece after the state's free, takes adeA_fpz (NEW), which
   drops the freed state's range and shadow. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt.   (* drk_status_ok *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

Definition A_DE : Z := AddrA.f_deflateEnd.                 (** [a1115] *)
Definition A_DE_RA_PB : Z := AddrA.f_deflateEnd + 0x14c.   (** [a1115]: the ra of zfree(opaque, pending_buf) *)
Definition A_DE_L4 : Z := AddrA.f_deflateEnd + 0x240.      (** [a1115]: the join point before zfree(opaque, state) *)
Definition A_DE_RA_ST : Z := AddrA.f_deflateEnd + 0x270.   (** [a1115]: the ra of zfree(opaque, state) *)

(** the three TRY_FREEs after pending_buf, as (join point, field offset in the state, ra of the call): head, prev,
    window; each ra is `mv a0,s7` and ra + 4 is the next join point *)
Definition ade_tab : list (Z * Z * Z) :=
  [(AddrA.f_deflateEnd + 0x150, 120, AddrA.f_deflateEnd + 0x19c);
   (AddrA.f_deflateEnd + 0x1a0, 112, AddrA.f_deflateEnd + 0x1ec);
   (AddrA.f_deflateEnd + 0x1f0, 96, AddrA.f_deflateEnd + 0x23c)].
(** the return addresses of the four buffer calls *)
Definition ade_ras : list Z :=
  [A_DE_RA_PB; AddrA.f_deflateEnd + 0x19c; AddrA.f_deflateEnd + 0x1ec; AddrA.f_deflateEnd + 0x23c].

(** the result: Z_DATA_ERROR for a stream freed while BUSY, else Z_OK *)
Definition ade_ret (st : Z) : Z := if st =? 113 then -3 else 0.

(** the frame at sp - 80: 8 spare bytes, then s7 .. s0 and ra *)
Definition adeA_frame (sp : Z) (m : mem) (j : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 : word) : Prop :=
  rw_cells psegs m (sp - 80) [CB 8 j; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

(** where things lie: the frame on the thread stack in HighMem; the z_stream pv and the state S (application memory)
    apart from it and from each other *)
Definition adeA_geo (sp lo pv S : Z) : Prop :=
  lo + 80 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 80
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 128 /\ (S + 128 <= lo \/ sp <= S)
  /\ (pv + 112 <= S \/ S + 128 <= pv) /\ AddrA.img_hi <= S /\ AddrA.img_hi <= pv /\ AddrA.img_hi <= lo.

(** the footprint: the image, the frame, the z_stream and the state's first 128 bytes, with their shadow *)
Definition adeA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG (sp - 80) 80
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14
  /\ rng RNG S 128 /\ rng RNG (shadow_of S) 16.

(** release path (              ): the footprint after the state's free - the image, the frame, the z_stream and its
    shadow. The freed state's range and shadow are not carried across the free's fpk *)
Definition adeA_fpz (RNG : footprint) (sp pv : Z) : Prop :=
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG (sp - 80) 80
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14.

(** the z_stream's fields 56 .. 88: state, zalloc, zfree, opaque *)
Definition ade_strm (S za zf opq : Z) : list cell :=
  [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf); C8 (Z_to_bv 64 opq)].

Section Stmts.
Context {rc : runConstT}.

(** [adeA_enterW]: the prologue, deflateStateCheck and the status, pending_buf <> NULL: at the zfree hook's entry with
    a0 = opaque, a1 = pending_buf, ra = A_DE_RA_PB *)
Definition adeA_enterW : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf opq st pb : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    adeA_geo sp lo pv S -> adeA_fp RNG sp pv S ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m (pv + 56) (ade_strm S za zf opq) ->
    rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegs m (S + 16) [C8 (Z_to_bv 64 pb)] ->
    shz0 psegs m pv 112 -> shz0 psegs m S 128 ->
    0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> drk_status_ok st -> 0 < pb < 2 ^ 64 ->
    (forall (m' : mem) (j : list byte) (a3 a4 : word),
       munch [(sp - 80, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 80) ->
       adeA_frame sp m' j x1 x8 x9 x18 x19 x20 x21 x22 x23 ->
       rw_cells psegs m' (pv + 56) (ade_strm S za zf opq) ->
       rw_cells psegs m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegs m' (S + 16) [C8 (Z_to_bv 64 pb)] ->
       shz0 psegs m' pv 112 -> shz0 psegs m' S 128 ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_DE_RA_PB) (Z_to_bv 64 (sp - 80)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 56))
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 opq) (Z_to_bv 64 pb) (Z_to_bv 64 zf) a3 a4 x15 x16 x17
                  (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 st) (Z_to_bv 64 pv) x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 zf) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DE) fc None m (seg_rom psegs)).

(** [adeA_enter0]: the same with pending_buf = NULL: at the first join point (head's TRY_FREE), a0 = pv *)
Definition adeA_enter0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf opq st : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    adeA_geo sp lo pv S -> adeA_fp RNG sp pv S ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m (pv + 56) (ade_strm S za zf opq) ->
    rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegs m (S + 16) [C8 (Z_to_bv 64 0)] ->
    shz0 psegs m pv 112 -> shz0 psegs m S 128 ->
    0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> drk_status_ok st ->
    (forall (m' : mem) (j : list byte) (a1 a2 a3 a4 : word),
       munch [(sp - 80, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 80) ->
       adeA_frame sp m' j x1 x8 x9 x18 x19 x20 x21 x22 x23 ->
       rw_cells psegs m' (pv + 56) (ade_strm S za zf opq) ->
       rw_cells psegs m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegs m' (S + 16) [C8 (Z_to_bv 64 0)] ->
       shz0 psegs m' pv 112 -> shz0 psegs m' S 128 ->
       evtF psegs RNG Q
         (MS (mkR x1 (Z_to_bv 64 (sp - 80)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
                  (Z_to_bv 64 pv) a1 a2 a3 a4 x15 x16 x17
                  (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 st) (Z_to_bv 64 pv) x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 (AddrA.f_deflateEnd + 0x150)) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DE) fc None m (seg_rom psegs)).

(** [adeA_back]: back from a buffer's zfree at one of [ade_ras]: `mv a0,s7`, to the next join point *)
Definition adeA_back : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (m : mem) (ra pv : Z)
         (y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31
            : word),
    In ra ade_ras -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> 0 <= pv < 2 ^ 64 ->
    evtF psegs RNG Q
      (MS (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 pv) y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 (Z_to_bv 64 pv) y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 (ra + 4)) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q
      (MS (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 (Z_to_bv 64 pv) y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 ra) fc None m (seg_rom psegs)).

(** [adeA_tfW]: at a join point of [ade_tab] with the field p <> NULL: at the zfree hook's entry with a0 = opaque,
    a1 = p, ra = the call's ra; the memory is not written *)
Definition adeA_tfW : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf opq st L off ra p : Z)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    In (L, off, ra) ade_tab -> adeA_geo sp lo pv S -> adeA_fp RNG sp pv S -> mem_inv psegs m ->
    rw_cells psegs m (pv + 56) (ade_strm S za zf opq) -> rw_cells psegs m (S + off) [C8 (Z_to_bv 64 p)] ->
    shz0 psegs m pv 112 -> shz0 psegs m S 128 ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 < p < 2 ^ 64 ->
    evtF psegs RNG Q
      (MS (mkR (Z_to_bv 64 ra) (Z_to_bv 64 (sp - 80)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
               (Z_to_bv 64 opq) (Z_to_bv 64 p) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 st) (Z_to_bv 64 pv) y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 zf) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 80)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
               (Z_to_bv 64 pv) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 st) (Z_to_bv 64 pv) y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 L) fc None m (seg_rom psegs)).

(** [adeA_tf0]: the same with p = NULL: to the next join point (ra + 4) *)
Definition adeA_tf0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf opq st L off ra : Z)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    In (L, off, ra) ade_tab -> adeA_geo sp lo pv S -> adeA_fp RNG sp pv S -> mem_inv psegs m ->
    rw_cells psegs m (pv + 56) (ade_strm S za zf opq) -> rw_cells psegs m (S + off) [C8 (Z_to_bv 64 0)] ->
    shz0 psegs m pv 112 -> shz0 psegs m S 128 ->
    (forall a1 a2 : word,
       evtF psegs RNG Q
         (MS (mkR y1 (Z_to_bv 64 (sp - 80)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
                  (Z_to_bv 64 pv) a1 a2 y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 st) (Z_to_bv 64 pv) y24 y25 y26 y27 y28 y29 y30 y31)
             F (Z_to_bv 64 (ra + 4)) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 80)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
               (Z_to_bv 64 pv) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 st) (Z_to_bv 64 pv) y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 L) fc None m (seg_rom psegs)).

(** [adeA_st]: at the last join point: at the zfree hook's entry for the state, a0 = opaque, a1 = S, ra = A_DE_RA_ST;
    the memory is not written *)
Definition adeA_st : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf opq st : Z)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    adeA_geo sp lo pv S -> adeA_fp RNG sp pv S -> mem_inv psegs m ->
    rw_cells psegs m (pv + 56) (ade_strm S za zf opq) -> shz0 psegs m pv 112 ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 ->
    evtF psegs RNG Q
      (MS (mkR (Z_to_bv 64 A_DE_RA_ST) (Z_to_bv 64 (sp - 80)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
               (Z_to_bv 64 opq) (Z_to_bv 64 S) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 st) (Z_to_bv 64 pv) y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 zf) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 80)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
               (Z_to_bv 64 pv) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 st) (Z_to_bv 64 pv) y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DE_L4) fc None m (seg_rom psegs)).

(** [adeA_ret]: back from zfree(opaque, state) at A_DE_RA_ST: strm->state := NULL; the epilogue; return
    [ade_ret status] *)
Definition adeA_ret : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S st : Z) (Q : machine_state -> Prop) (m : mem)
         (sv : word) (j : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    adeA_geo sp lo pv S -> adeA_fpz RNG sp pv ->   (* release path: S has been freed *)
    stk psegs m lo (sp - 80) -> mem_inv psegs m -> rt_cellsA m ->
    adeA_frame sp m j x1 x8 x9 x18 x19 x20 x21 x22 x23 ->
    rw_cells psegs m (pv + 56) [C8 sv] -> shz0 psegs m pv 112 -> drk_status_ok st ->
    (forall (m' : mem) (a1 : word),
       munch [(pv + 56, pv + 64)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 0)] -> shz0 psegs m' pv 112 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 (ade_ret st)) a1 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 80)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 st) (Z_to_bv 64 pv) y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DE_RA_ST) fc None m (seg_rom psegs)).

End Stmts.
