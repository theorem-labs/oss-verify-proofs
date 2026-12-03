(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 a60e45eee264488357c8071265cdb556 *)
(*                    (ASan line, footprint form;          's        word: the F forms of the checksum contracts are
          's, as Section hypotheses until deflate_stored needs them proved). Statements only: AUB21/Ck6aStmt's
   adler32_run6a / crc32_run6a with the caller's footprint RNG first in the binders, rng facts after the premises
   (the image, the callee's frame, the buffer and the shadow of its windows; crc32 also the shadow of its three tables,
   which it reads), and mstepsF for msteps. The proofs will be an F variant of the CkBridge register equivalence. *)
(* RETARGET (            ,     hand retarget,                     ): the 11-15 DECIMAL image values in code, which retarget_r5 does not rewrite, named by hand: R1 x2. R1 = the image range as AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo); R2 = the image's shadow as shadow_of img_lo .. shadow_of img_hi (the placed AU FillWinF6aK.fwf_facts form); R3 = ShadowA.A_SHGOT's AddrAU name; R4 = ShadowA.A_SHVAR's AddrAU name. No 11-15 address literal is left in comments: listing addresses are written function + offset (                      ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface AdlerModel DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the shadow of the three crc tables (crc32 reads it with each table load); r2 (pc-inflate           , census row C's
   CRCF): and the image's shadow, which AUB21/Ck6aStmtF.crc32_run6aF (the proved contract, Ck6aProofF) takes (its kit
   walk, AU21e/CkA's crc32_proofA, asks rng_aimg_sh). Every caller already builds this fact from the image's shadow
   (DeflKitF6a.dkf_imgsh), so the bridge CkBridgeA.crc32_run6aF_okD needs no new fact at a call. *)
Definition ck_tabs_rngF (RNG : footprint) : Prop :=
  win_shad_rng RNG AddrAU.d_crc_table 1024 /\ win_shad_rng RNG AddrAU.d_crc_braid_table 4096
  /\ win_shad_rng RNG AddrAU.d_x2n_table 128
  /\ rng RNG (AddrAU.img_lo / 8 + 2147450880) ((AddrAU.img_hi - AddrAU.img_lo) / 8).

(** adler32(adler, P, len) over the bytes d at P, in the footprint form *)
Definition adler32_run6aF : Prop :=
  forall (RNG : footprint) (mem : word -> option byte) (regs : bvmap 5 word) (adler P : Z) (d : list byte) (usp : Z)
         (ra : word),
    rdn s6a_segs mem (zw P) (length d) = Some d ->
    0 <= adler < 2 ^ 64 -> adler_canon adler -> 1 <= P -> Z.of_nat (length d) < 2 ^ 32 ->
    HIGHMEM_LO + ADLER_FR6A <= usp -> usp <= 2 ^ 47 -> mapped mem (usp - ADLER_FR6A) ADLER_FR6A ->
    amem_rng P (Z.of_nat (length d)) -> (P + Z.of_nat (length d) <= usp - ADLER_FR6A \/ usp <= P) ->
    Mem.mem_inv s6a_segs mem -> shbase_ok s6a_segs mem -> stk_shz0 s6a_segs mem usp ADLER_FR6A ->
    (1 <= Z.of_nat (length d) -> shz s6a_segs mem P (Z.of_nat (length d))) ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp ->
    reg_get regs 10 = zw adler -> reg_get regs 11 = zw P -> reg_get regs 12 = zw (Z.of_nat (length d)) ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (usp - ADLER_FR6A) ADLER_FR6A -> rng RNG P (Z.of_nat (length d)) ->
    (1 <= Z.of_nat (length d) -> win_shad_rng RNG P (Z.of_nat (length d))) ->
    exists regs' mem',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_ADLER32) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw (adler32_z_spec adler P d)
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out usp ADLER_FR6A) mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ Mem.mem_inv s6a_segs mem' /\ stk_shz0 s6a_segs mem' usp ADLER_FR6A.

(** crc32(crc, P, len) over the bytes d at P, in the footprint form *)
Definition crc32_run6aF : Prop :=
  forall (RNG : footprint) (mem : word -> option byte) (regs : bvmap 5 word) (crc P : Z) (d : list byte) (usp : Z)
         (ra : word),
    rdn s6a_segs mem (zw P) (length d) = Some d ->
    0 <= crc < 2 ^ 64 -> 1 <= P -> Z.of_nat (length d) < 2 ^ 32 ->
    HIGHMEM_LO + CRC_FR6A <= usp -> usp <= 2 ^ 47 -> mapped mem (usp - CRC_FR6A) CRC_FR6A ->
    amem_rng P (Z.of_nat (length d)) -> (P + Z.of_nat (length d) <= usp - CRC_FR6A \/ usp <= P) ->
    Mem.mem_inv s6a_segs mem -> shbase_ok s6a_segs mem -> ck_tabs_shz0 mem -> stk_shz0 s6a_segs mem usp CRC_FR6A ->
    (1 <= Z.of_nat (length d) -> shz s6a_segs mem P (Z.of_nat (length d))) ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp ->
    reg_get regs 10 = zw crc -> reg_get regs 11 = zw P -> reg_get regs 12 = zw (Z.of_nat (length d)) ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (usp - CRC_FR6A) CRC_FR6A -> rng RNG P (Z.of_nat (length d)) ->
    (1 <= Z.of_nat (length d) -> win_shad_rng RNG P (Z.of_nat (length d))) -> ck_tabs_rngF RNG ->
    exists regs' mem',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_CRC32) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw (crc32_upd crc (map (fun b : byte => bv_unsigned b) d))
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out usp CRC_FR6A) mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ Mem.mem_inv s6a_segs mem' /\ stk_shz0 s6a_segs mem' usp CRC_FR6A.

End FXG.
