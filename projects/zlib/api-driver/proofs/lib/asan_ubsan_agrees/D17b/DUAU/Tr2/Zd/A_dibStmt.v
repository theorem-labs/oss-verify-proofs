(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* BOTH-image text Both/DUA/Zd/A_dibStmt.v (b5 (                ), seat of             ,           ), handed in in
                        NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a statement text's twin by conversion: Require lines only; its one piece (deflateInit2_ on refused parameters, entry to return) keeps its form: the both code stores msg := NULL before the parameter checks and returns -2 through the same epilogue (both listing l.95415-     , l.95821-     ); its one trap check (strm & 7) is covered by adiA_geo's pv mod 8 = 0
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*              (ASan deflate): deflateInit2_'s parameter-error piece, beside DUA/Zd/A_diStmt (its own file so the
   pieces proved there are not rebuilt): on parameters deflateInit2_ refuses (Deflate.di_bad = true; the same version,
   stream_size and method as [adiA_enter]), the prologue, the checks, msg := NULL, and the epilogue returning
   Z_STREAM_ERROR. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_diStmt.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

Section Stmts.
Context {rc : runConstT}.

(** [adiA_bad]: on refused parameters, return Z_STREAM_ERROR with msg := NULL; the frame's bytes below sp are the only
    other change *)
Definition adiA_bad : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (lv wb ml strat VER vk msg st zah zfh opq : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    adiA_geo sp lo pv -> adiA_fp RNG sp pv ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m (pv + 48) (adi_strm msg st zah zfh opq) -> shz0 psegs m pv 112 ->
    0 <= msg < 2 ^ 64 -> 0 <= st < 2 ^ 64 -> 0 < zah < 2 ^ 64 -> 0 < zfh < 2 ^ 64 -> 0 <= opq < 2 ^ 64 ->
    -2^31 <= lv < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= strat < 2^31 ->
    Deflate.di_bad lv 8 wb ml strat = true ->
    AddrAU.img_lo <= VER < AddrAU.img_hi -> bytes_at psegs m VER [Z_to_bv 8 49] ->
    u8ro psegs m (shadow_of VER) [Z_to_bv 8 vk] -> addr_ok VER vk -> 0 <= vk < 256 ->
    rng RNG VER 1 -> rng RNG (shadow_of VER) 1 ->
    (forall (m' : mem) (t1 t2 a1 a2 a3 a4 a5 a6 a7 : word),
       munch [(sp - 176, sp); (pv + 48, pv + 56)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' ->
       stk psegs m' lo sp ->
       rw_cells psegs m' (pv + 48) (adi_strm 0 st zah zfh opq) -> shz0 psegs m' pv 112 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 (Z_to_bv 64 pv) t1 t2 x8 x9 (Z_to_bv 64 (-2)) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 lv) (Z_to_bv 64 8)
               (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 strat) (Z_to_bv 64 VER) (Z_to_bv 64 112)
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DI) fc None m (seg_rom psegs)).

End Stmts.
