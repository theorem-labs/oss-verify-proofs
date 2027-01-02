(* RETARGET     (                             ): 3 place(s) where the 11-15 image range [       ,         ) or its shadow stood in DECIMAL (rng RNG 65536         / rng RNG                  , or the IMG6A_* Definitions) -> the AU image by name: rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) and rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo), as       ArmStmtA / SpineStmtA. *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* reloc14 995cb5b74c8d250366074b1b9e68a15f *)
(* mmap-port (A-RT, ASan line,           ; g-residue's        /        ask): D6A/CalleeF6a's footprint contracts over
   Part D's machine state (mkst regs pc mem rom, the registers read with reg_get), for walks that run over mkst: each
   is the Callee6a / CalleeI6a contract with the caller's footprint RNG first in the binders, CalleeF6a's rng facts
   after Callee6a's premises, and mstepsF for msteps. Statements only: the proofs are D6A/AsanCalleeFk6a. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeI6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** __asan_memcpy(dst, src, n) over mkst, in the footprint form *)
Definition asan_memcpy_run6aFk : Prop :=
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
    (0 < Z.of_nat n -> win_shad_rng RNG src (Z.of_nat n) /\ win_shad_rng RNG dst (Z.of_nat n)) ->
    exists regs' mem',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_ASAN_MEMCPY) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw dst /\ reg_get regs' 2 = zw sp
      /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out sp AM_STK) (wbytes mem (zw dst) bs) mem'
      /\ stk_shz0 s6a_segs mem' sp AM_STK
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem'.

(** __asan_memset(dst, c, n) over mkst, in the footprint form *)
Definition asan_memset_run6aFk : Prop :=
  forall (RNG : footprint) (mem : word -> option byte) (regs : bvmap 5 word) (dst c n : Z) (ra : word) (sp : Z),
    0 <= dst -> 0 <= n -> dst + n < 2 ^ 64 -> 0 <= c < 2 ^ 64 ->
    mapped mem dst n -> (0 < n -> shz s6a_segs mem dst n /\ asan_win mem dst n) ->
    rt_cellsA mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem ->
    HIGHMEM_LO <= sp - AM_STK -> sp <= 2 ^ 47 -> stk_shz0 s6a_segs mem sp AM_STK -> mapped mem (sp - AM_STK) AM_STK ->
    (dst + n <= sp - AM_STK \/ sp <= dst) ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw sp ->
    reg_get regs 10 = zw dst -> reg_get regs 11 = zw c -> reg_get regs 12 = zw n ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (sp - AM_STK) AM_STK -> rng RNG dst n ->
    (0 < n -> win_shad_rng RNG dst n) ->
    exists regs' mem',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_ASAN_MEMSET) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw dst /\ reg_get regs' 2 = zw sp
      /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr regs' r = getr regs r)
      /\ filled mem' dst (dst + n) (ms_bb c)
      /\ agree_out ((dst, n) :: stk_out sp AM_STK) mem mem'
      /\ stk_shz0 s6a_segs mem' sp AM_STK
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem'.

(** strlen(s) through the interceptor over mkst, in the footprint form *)
Definition strlen_run6aFk : Prop :=
  forall (RNG : footprint) (mem : word -> option byte) (regs : bvmap 5 word) (s : Z) (str slack : list byte) (ra : word)
         (sp : Z),
    rdn s6a_segs mem (zw s) (length str + S (length slack)) = Some (str ++ Z_to_bv 8 0 :: slack) ->
    ~ In (Z_to_bv 8 0) str ->
    (- (s + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack) ->
    0 <= s -> s + Z.of_nat (length str) + 1 + Z.of_nat (length slack) < 2 ^ 64 ->
    shz s6a_segs mem s (Z.of_nat (length str) + 1) -> asan_win mem s (Z.of_nat (length str) + 1) ->
    rt_cellsA mem -> rt_real_slots mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem ->
    HIGHMEM_LO <= sp - AM_STK -> sp <= 2 ^ 47 -> stk_shz0 s6a_segs mem sp AM_STK -> mapped mem (sp - AM_STK) AM_STK ->
    (s + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= sp - AM_STK \/ sp <= s) ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw sp -> reg_get regs 10 = zw s ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (sp - AM_STK) AM_STK ->
    rng RNG s (Z.of_nat (length str) + 1 + Z.of_nat (length slack)) ->
    win_shad_rng RNG s (Z.of_nat (length str) + 1) ->
    exists regs' mem',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_STRLEN_TR) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw (Z.of_nat (length str)) /\ reg_get regs' 2 = zw sp
      /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out sp AM_STK) mem mem'
      /\ stk_shz0 s6a_segs mem' sp AM_STK
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem'.

End FXG.
