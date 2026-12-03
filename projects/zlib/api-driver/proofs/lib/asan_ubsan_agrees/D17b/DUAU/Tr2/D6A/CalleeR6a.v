(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/D6A/CalleeR6a.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/D6A/CalleeR6a.v (            unreplayed edition, md5
   9472dc8922a5a1c61877c15fdcb55ae3) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* RETARGET r1 (           ,                    +              ): rng RNG                  (the 11-15 image [img_lo, img_hi)) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) (3 places). *)
(* reloc14 d14bd102e034c88a9dca1b2c2362ffb5 *)
(* mmap-port (A-RT, ASan line,           ;           's fit issue       ): companions of the frozen D6A/CalleeF6a /
   CalleeIF6a contracts for a destination the caller holds only as kit cells. `mapped mem dst n` (raw bytes present)
   is false for an image global nobody has stored to yet (target_run's memset of ihdr,                 's memcpy into
          ): wview reads such a byte through the segment. Here the destination is `rw_cells s6a_segs mem dst [CB n
   junk]` (image, heap or stack alike), and the post states the destination as rw_cells (kit reads) in place of the
   raw `filled` / wbytes form; outside the destination and the stack window the memory is unchanged, raw. Everything
   else is the F contract's. Statements only: the proofs are D6A/AsanCalleeR6a. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Frame MState PropExec RunConst Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeIF6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(* asan_memsetF_post with the destination as kit cells *)
Definition asan_memsetR_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (mem : word -> option byte) (dst c n : Z) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (mem' : word -> option byte),
    ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc None mem'
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells s6a_segs mem' dst [CB (Z.to_nat n) (repeat (ms_bb c) (Z.to_nat n))]
    /\ agree_out ((dst, n) :: stk_out (bv_unsigned sp) AM_STK) mem mem'
    /\ stk_shz0 s6a_segs mem' (bv_unsigned sp) AM_STK
    /\ (forall x, mem x <> None -> mem' x <> None)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem'.

(** __asan_memset(dst, c, n): asan_memset_run6aF with `rw_cells mem dst [CB n junk]` for `mapped mem dst n` *)
Definition asan_memset_run6aR : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32) (mem : word -> option byte) (dst c n : Z) (junk : list byte),
    0 <= dst -> 0 <= n -> dst + n < 2 ^ 64 -> 0 <= c < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells s6a_segs mem dst [CB (Z.to_nat n) junk] ->
    (0 < n -> shz s6a_segs mem dst n /\ asan_win mem dst n) ->
    rt_cellsA mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem ->
    HIGHMEM_LO <= bv_unsigned sp - AM_STK -> bv_unsigned sp <= 2 ^ 47 ->
    stk_shz0 s6a_segs mem (bv_unsigned sp) AM_STK -> mapped mem (bv_unsigned sp - AM_STK) AM_STK ->
    (dst + n <= bv_unsigned sp - AM_STK \/ bv_unsigned sp <= dst) ->
    a0 = Z_to_bv 64 dst -> a1 = Z_to_bv 64 c -> a2 = Z_to_bv 64 n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (bv_unsigned sp - AM_STK) AM_STK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG dst n ->
    (0 < n -> win_shad_rng RNG dst n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs RNG
      (asan_memsetR_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc mem dst c n)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         FR (Z_to_bv 64 A6A_ASAN_MEMSET) fc None mem
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs)).

(* asan_memcpyF_post with the destination as kit cells *)
Definition asan_memcpyR_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (mem : word -> option byte) (dst : Z) (bs : list byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (mem' : word -> option byte),
    ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc None mem'
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells s6a_segs mem' dst [CB (length bs) bs]
    /\ agree_out ((dst, Z.of_nat (length bs)) :: stk_out (bv_unsigned sp) AM_STK) mem mem'
    /\ stk_shz0 s6a_segs mem' (bv_unsigned sp) AM_STK
    /\ (forall x, mem x <> None -> mem' x <> None)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem'.

(** __asan_memcpy(dst, src, n): asan_memcpy_run6aF with `rw_cells mem dst [CB n junk]` for `mapped mem dst n` *)
Definition asan_memcpy_run6aR : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32) (mem : word -> option byte) (dst src : Z) (n : nat) (bs junk : list byte),
    rdn s6a_segs mem (zw src) n = Some bs ->
    0 <= dst -> dst + Z.of_nat n < 2 ^ 64 -> 0 <= src -> src + Z.of_nat n < 2 ^ 64 ->
    (dst + Z.of_nat n <= src \/ src + Z.of_nat n <= dst) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells s6a_segs mem dst [CB n junk] ->
    (0 < Z.of_nat n -> shz s6a_segs mem src (Z.of_nat n) /\ shz s6a_segs mem dst (Z.of_nat n)
                       /\ asan_win mem src (Z.of_nat n) /\ asan_win mem dst (Z.of_nat n)) ->
    rt_cellsA mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem ->
    HIGHMEM_LO <= bv_unsigned sp - AM_STK -> bv_unsigned sp <= 2 ^ 47 ->
    stk_shz0 s6a_segs mem (bv_unsigned sp) AM_STK -> mapped mem (bv_unsigned sp - AM_STK) AM_STK ->
    (dst + Z.of_nat n <= bv_unsigned sp - AM_STK \/ bv_unsigned sp <= dst) ->
    (src + Z.of_nat n <= bv_unsigned sp - AM_STK \/ bv_unsigned sp <= src) ->
    a0 = Z_to_bv 64 dst -> a1 = Z_to_bv 64 src -> a2 = Z_to_bv 64 (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (bv_unsigned sp - AM_STK) AM_STK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG src (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG dst (Z.of_nat n) ->
    (0 < Z.of_nat n -> win_shad_rng RNG src (Z.of_nat n) /\ win_shad_rng RNG dst (Z.of_nat n)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs RNG
      (asan_memcpyR_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc mem dst bs)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         FR (Z_to_bv 64 A6A_ASAN_MEMCPY) fc None mem
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs)).

(** memcpy(dst, src, n) through the interceptor: imemcpy_run6aF with `rw_cells mem dst [CB n junk]` for
   `mapped mem dst n`, and asan_memcpyR_post *)
Definition imemcpy_run6aR : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32) (mem : word -> option byte) (dst src : Z) (n : nat) (bs junk : list byte),
    rdn s6a_segs mem (zw src) n = Some bs ->
    0 <= dst -> dst + Z.of_nat n < 2 ^ 64 -> 0 <= src -> src + Z.of_nat n < 2 ^ 64 -> 0 < Z.of_nat n ->
    (dst + Z.of_nat n <= src \/ src + Z.of_nat n <= dst) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells s6a_segs mem dst [CB n junk] ->
    (0 < Z.of_nat n -> shz s6a_segs mem src (Z.of_nat n) /\ shz s6a_segs mem dst (Z.of_nat n)
                       /\ asan_win mem src (Z.of_nat n) /\ asan_win mem dst (Z.of_nat n)) ->
    rt_cellsA mem -> rt_imem_slots mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem ->
    HIGHMEM_LO <= bv_unsigned sp - AM_STK -> bv_unsigned sp <= 2 ^ 47 ->
    stk_shz0 s6a_segs mem (bv_unsigned sp) AM_STK -> mapped mem (bv_unsigned sp - AM_STK) AM_STK ->
    (dst + Z.of_nat n <= bv_unsigned sp - AM_STK \/ bv_unsigned sp <= dst) ->
    (src + Z.of_nat n <= bv_unsigned sp - AM_STK \/ bv_unsigned sp <= src) ->
    a0 = Z_to_bv 64 dst -> a1 = Z_to_bv 64 src -> a2 = Z_to_bv 64 (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (bv_unsigned sp - AM_STK) AM_STK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG src (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG dst (Z.of_nat n) ->
    (0 < Z.of_nat n -> win_shad_rng RNG src (Z.of_nat n) /\ win_shad_rng RNG dst (Z.of_nat n)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs RNG
      (asan_memcpyR_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc mem dst bs)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         FR (Z_to_bv 64 A6A_IMEMCPY_TR) fc None mem
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs)).

End FXG.
