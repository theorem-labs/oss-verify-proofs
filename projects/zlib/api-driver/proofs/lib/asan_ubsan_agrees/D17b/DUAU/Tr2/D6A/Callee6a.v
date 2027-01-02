(*                        (api r2         , ASAN+UBSAN pin                     , lps         ):                             ,                
   11-15 ASan+UBSan text D17b/Both/D6A/Callee6a.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpFrame, USpInv -> DU/Tr2/PSpFrame, PSpInv). Image values: see
   the RETARGET notes below this header (none yet = the 11-15 values). *)
(* mmap-port (A-RT, ASan line,           ;          's plan        item 4 and form              ): the ASan twins of
   D6U/Callee6u's call contracts, over the set-16 dsl ASan image (D6A/Segs6a: s6a_segs / s6a_rom), with every address
   from DUA/AddrAU. Part 1: musl's memset and memcpy (not instrumented: plain's code at AddrA's addresses), and the
   runtime's __asan_set_shadow_00 / f5 / f8, which tail-call REAL(memset) through its interception slot. Each is in
   memcpy_run6u's shape (steps from the call to the return, the frame registers kept, the memory effect).
   rt_real_memset: the two cells set_shadow reads (the .got slot holding &REAL(memset), and REAL(memset) holding
   musl's memset);           discharges them from the ported start-up's end state (ABase.artcells has the second).
   r2 (                ): the .got slot is named from AddrA; part 2, the instrumented code's __asan_memcpy and
   __asan_memset: musl's memcpy / memset after ASan's range checks, so they add [shz] over each range they check,
   shbase_ok, the replace_intrin_cached flag and REAL slot (rt_asan_mem), and their 2 KiB runtime frame below sp.
   r3 (                , mmap-port       ): part 2's checks read more than r2 gave them. For 1 <= n <= 64 they load
   the aligned shadow WORDS around each range (asan_win: a 64-aligned window with writable shadow), and for n > 64
   they call __asan_region_is_poisoned, which reads the runtime's layout cells, needs the range 8 bytes inside LowMem
   or HighMem, runs on the stack (in HighMem) and keeps mem_inv. All the cells they read are D6A/RtCellsA.rt_cellsA's
   (r2's rt_asan_mem moved there unchanged). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Abbreviation A6A_MEMCPY := AddrAU.f_memcpy%Z.
Abbreviation A6A_MEMSET := AddrAU.f_memset%Z.
Abbreviation A6A_SETSH00 := AddrAU.f___asan_set_shadow_00%Z.
Abbreviation A6A_SETSHF5 := AddrAU.f___asan_set_shadow_f5%Z.
Abbreviation A6A_SETSHF8 := AddrAU.f___asan_set_shadow_f8%Z.
(* the interception slot REAL(memset) and the .got slot that holds its address (set_shadow_* load both) *)
Abbreviation A6A_REAL_MEMSET := AddrAU.d__ZN14__interception11real_memsetE%Z.
Abbreviation A6A_GOT_REAL_MEMSET := AddrAU.a___asan_set_shadow_00_1%Z.
Abbreviation A6A_ASAN_MEMCPY := AddrAU.f___asan_memcpy%Z.
Abbreviation A6A_ASAN_MEMSET := AddrAU.f___asan_memset%Z.
Abbreviation A6A_REAL_MEMCPY := AddrAU.d__ZN14__interception11real_memcpyE%Z.
(* __asan::replace_intrin_cached (1 after start-up: the range checks run), and the .got slot holding its address *)
Abbreviation A6A_RIC := AddrAU.d__ZN6__asan21replace_intrin_cachedE%Z.
Abbreviation A6A_GOT_RIC := AddrAU.a___asan_memcpy_1%Z.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition memcpy_clob : list reg := [5; 6; 7; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

(** musl's memcpy on the ASan image: D6U/Callee6u.memcpy_run6u's text over s6a *)
Definition memcpy_run6a : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (dst src : Z) (n : nat) (bs : list byte) (ra : word),
    rdn s6a_segs mem (zw src) n = Some bs ->
    0 <= dst -> dst + Z.of_nat n < 2 ^ 64 -> 0 <= src -> src + Z.of_nat n < 2 ^ 64 ->
    (dst + Z.of_nat n <= src \/ src + Z.of_nat n <= dst) ->
    mapped mem dst (Z.of_nat n) ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 10 = zw dst -> reg_get regs 11 = zw src ->
    reg_get regs 12 = zw (Z.of_nat n) ->
    exists regs',
      msteps s6a_segs (mkst regs (zw A6A_MEMCPY) mem s6a_rom) (mkst regs' ra (wbytes mem (zw dst) bs) s6a_rom)
      /\ reg_get regs' 10 = zw dst
      /\ (forall r : reg, reg_in r memcpy_clob = false -> getr regs' r = getr regs r).

Definition memset_clob : list reg := [5; 6; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

(** musl's memset on the ASan image: D6U/Callee6u.memset_run6u's text over s6a *)
Definition memset_run6a : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (dst c n : Z) (ra : word),
    0 <= dst -> 0 <= n -> dst + n < 2 ^ 64 -> 0 <= c < 2 ^ 64 ->
    mapped mem dst n -> ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 10 = zw dst -> reg_get regs 11 = zw c -> reg_get regs 12 = zw n ->
    exists regs' mem',
      msteps s6a_segs (mkst regs (zw A6A_MEMSET) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw dst
      /\ (forall r : reg, reg_in r memset_clob = false -> getr regs' r = getr regs r)
      /\ filled mem' dst (dst + n) (ms_bb c)
      /\ same_outside mem mem' dst (dst + n)
      /\ (forall x, mem x <> None -> mem' x <> None).

(** the two cells __asan_set_shadow_* read before it jumps to REAL(memset) *)
Definition rt_real_memset (mem : word -> option byte) : Prop :=
  cell s6a_segs mem A6A_GOT_REAL_MEMSET 8 A6A_REAL_MEMSET /\ cell s6a_segs mem A6A_REAL_MEMSET 8 A6A_MEMSET.

(** set_shadow_* additionally clobbers its own t1 (x6), already in memset_clob, and a1 / a2 (memset's arguments) *)
Definition setsh_clob : list reg := memset_clob.

(** __asan_set_shadow_<v>(addr, size) = memset(addr, v, size), entered at [e] with v = 0x00 / 0xf5 / 0xf8 *)
Definition set_shadow_run6a (e v : Z) : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (dst n : Z) (ra : word),
    0 <= dst -> 0 <= n -> dst + n < 2 ^ 64 ->
    mapped mem dst n -> rt_real_memset mem -> ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 10 = zw dst -> reg_get regs 11 = zw n ->
    exists regs' mem',
      msteps s6a_segs (mkst regs (zw e) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw dst
      /\ (forall r : reg, reg_in r setsh_clob = false -> getr regs' r = getr regs r)
      /\ filled mem' dst (dst + n) (ms_bb v)
      /\ same_outside mem mem' dst (dst + n)
      /\ (forall x, mem x <> None -> mem' x <> None).

(** part 2: the instrumented code's __asan_memcpy / __asan_memset *)

(* r3: the cells both read (the shadow base; replace_intrin_cached and the REAL slots, r2's rt_asan_mem; the layout
   cells __asan_region_is_poisoned and MemToShadow read) are D6A/RtCellsA.rt_cellsA's conjuncts *)

(* the real stack below sp both may use: their own frame (2144 / 2128 bytes), and the callees on the checking path *)
Definition AM_STK : Z := 4096.

(* the runtime saves and restores s0 - s7; musl's memcpy / memset and the shadow checks touch no other callee-saved
   register *)
Definition asan_mem_clob : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

(* r3: what the checks of one range [P, P + n), n > 0, read besides its shz: the range lies 8 bytes inside LowMem or
   HighMem (region_is_poisoned reports a range whose end is outside both), n <= 2^40, and a 64-aligned window around it
   with writable shadow (the aligned shadow words of the fast check) *)
Definition asan_win (mem : word -> option byte) (P n : Z) : Prop :=
  amem_rng P (n + 8) /\ n <= 2 ^ 40 /\
  exists RLO RHI, RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ RLO <= P /\ P + n <= RHI /\ shw s6a_segs mem RLO (RHI - RLO).

(** __asan_memcpy(dst, src, n): the checks pass on addressable, non-overlapping ranges (on a poisoned byte or an
   overlap the run reaches the report, which the premises exclude); then REAL(memcpy). Memory ends as musl's memcpy
   leaves it, except in the stack window. *)
Definition asan_memcpy_run6a : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (dst src : Z) (n : nat) (bs : list byte) (ra : word)
         (sp : Z),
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
    exists regs' mem',
      msteps s6a_segs (mkst regs (zw A6A_ASAN_MEMCPY) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw dst /\ reg_get regs' 2 = zw sp
      /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out sp AM_STK) (wbytes mem (zw dst) bs) mem'
      /\ stk_shz0 s6a_segs mem' sp AM_STK
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem'.

(** __asan_memset(dst, c, n): the check passes on an addressable range; then REAL(memset) *)
Definition asan_memset_run6a : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (dst c n : Z) (ra : word) (sp : Z),
    0 <= dst -> 0 <= n -> dst + n < 2 ^ 64 -> 0 <= c < 2 ^ 64 ->
    mapped mem dst n -> (0 < n -> shz s6a_segs mem dst n /\ asan_win mem dst n) ->
    rt_cellsA mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem ->
    HIGHMEM_LO <= sp - AM_STK -> sp <= 2 ^ 47 -> stk_shz0 s6a_segs mem sp AM_STK -> mapped mem (sp - AM_STK) AM_STK ->
    (dst + n <= sp - AM_STK \/ sp <= dst) ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw sp ->
    reg_get regs 10 = zw dst -> reg_get regs 11 = zw c -> reg_get regs 12 = zw n ->
    exists regs' mem',
      msteps s6a_segs (mkst regs (zw A6A_ASAN_MEMSET) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw dst /\ reg_get regs' 2 = zw sp
      /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr regs' r = getr regs r)
      /\ filled mem' dst (dst + n) (ms_bb c)
      /\ agree_out ((dst, n) :: stk_out sp AM_STK) mem mem'
      /\ stk_shz0 s6a_segs mem' sp AM_STK
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem'.

End FXG.
