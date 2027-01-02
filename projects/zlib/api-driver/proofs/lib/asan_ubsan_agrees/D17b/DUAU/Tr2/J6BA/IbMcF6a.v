(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*     (          P1,               ): the 11-15 decimal address literals named in          's ASan r2 forms (AddrAU names;
   addr! = Lib.AddrEval, the value as a literal): image range img_lo / img_hi, A_SHGOT / A_SHVAR, img_hi / 8, the order table
   d_inflateBack__order; values (u16 bounds, loop bounds, FAKESZ / 8) are kept. *)
(* reloc14 73729c321480284425dc0ef0bf92d0af *)
(* ZIB_A footprint pass (g-residue,           ): __asan_memcpy's contract in the footprint form over the walk's own
   machine state (mkst), for IbA_Sto9a's copy. It is D6A/Callee6a.asan_memcpy_run6a with the caller's footprint RNG
   in the binders, the rng facts of mmap-port's D6A/CalleeF6a.asan_memcpy_run6aF (the image, the runtime's stack
   window, both ranges and, for n > 0, both 64-aligned shadow windows: IbFp6a.win_sh is CalleeF6a.win_shad_rng with
   AsanEmbed.shad unfolded) and mstepsF for msteps. Statement only: IbA_Sto9a takes it as a section hypothesis until
   the bridge from CalleeF6a's evtF form (mkR registers) to this one lands. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition asan_memcpy_run6aM : Prop :=
  forall (RNG : footprint) (mem : word -> option byte) (regs : bvmap 5 word) (dst src : Z) (n : nat) (bs : list byte)
         (ra : word) (sp : Z),
    rdn s6a_segs mem (zw src) n = Some bs ->
    0 <= dst -> dst + Z.of_nat n < 2 ^ 64 -> 0 <= src -> src + Z.of_nat n < 2 ^ 64 ->
    (dst + Z.of_nat n <= src \/ src + Z.of_nat n <= dst) ->
    mapped mem dst (Z.of_nat n) ->
    (0 < Z.of_nat n -> shz s6a_segs mem src (Z.of_nat n) /\ shz s6a_segs mem dst (Z.of_nat n)
                       /\ asan_win mem src (Z.of_nat n) /\ asan_win mem dst (Z.of_nat n)) ->
    rt_cellsA mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem ->
    HIGHMEM_LO <= sp - AM_STK -> sp <= 2 ^ 47 -> stk_shz0 s6a_segs mem sp AM_STK -> mapped mem (sp - AM_STK) AM_STK ->
    (dst + Z.of_nat n <= sp - AM_STK \/ sp <= dst) -> (src + Z.of_nat n <= sp - AM_STK \/ sp <= src) ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw sp ->
    reg_get regs 10 = zw dst -> reg_get regs 11 = zw src -> reg_get regs 12 = zw (Z.of_nat n) ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (sp - AM_STK) AM_STK -> rng RNG src (Z.of_nat n) -> rng RNG dst (Z.of_nat n) ->
    (0 < Z.of_nat n -> win_sh RNG src (Z.of_nat n) /\ win_sh RNG dst (Z.of_nat n)) ->
    exists regs' mem',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_ASAN_MEMCPY) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw dst /\ reg_get regs' 2 = zw sp
      /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out sp AM_STK) (wbytes mem (zw dst) bs) mem'
      /\ stk_shz0 s6a_segs mem' sp AM_STK
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem'.

End FXG.
