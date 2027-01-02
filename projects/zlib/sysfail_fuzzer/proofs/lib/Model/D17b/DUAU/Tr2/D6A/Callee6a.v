(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate Callee6a to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/Callee6u.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import RtCellsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Abbreviation A6A_MEMCPY := AddrAU.f_memcpy%Z.
Abbreviation A6A_MEMSET := AddrAU.f_memset%Z.
Abbreviation A6A_SETSH00 := AddrAU.f___asan_set_shadow_00%Z.
Abbreviation A6A_SETSHF5 := AddrAU.f___asan_set_shadow_f5%Z.
Abbreviation A6A_SETSHF8 := AddrAU.f___asan_set_shadow_f8%Z.
 
Abbreviation A6A_REAL_MEMSET := AddrAU.d__ZN14__interception11real_memsetE%Z.
Abbreviation A6A_GOT_REAL_MEMSET := AddrAU.a___asan_set_shadow_00_1%Z.
Abbreviation A6A_ASAN_MEMCPY := AddrAU.f___asan_memcpy%Z.
Abbreviation A6A_ASAN_MEMSET := AddrAU.f___asan_memset%Z.
Abbreviation A6A_REAL_MEMCPY := AddrAU.d__ZN14__interception11real_memcpyE%Z.
 
Abbreviation A6A_RIC := AddrAU.d__ZN6__asan21replace_intrin_cachedE%Z.
Abbreviation A6A_GOT_RIC := AddrAU.a___asan_memcpy_1%Z.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition memcpy_clob : list reg := [5; 6; 7; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

 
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

 
Definition rt_real_memset (mem : word -> option byte) : Prop :=
  cell s6a_segs mem A6A_GOT_REAL_MEMSET 8 A6A_REAL_MEMSET /\ cell s6a_segs mem A6A_REAL_MEMSET 8 A6A_MEMSET.

 
Definition setsh_clob : list reg := memset_clob.

 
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

 




 
Definition AM_STK : Z := 4096.



Definition asan_mem_clob : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.



Definition asan_win (mem : word -> option byte) (P n : Z) : Prop :=
  amem_rng P (n + 8) /\ n <= 2 ^ 40 /\
  exists RLO RHI, RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ RLO <= P /\ P + n <= RHI /\ shw s6a_segs mem RLO (RHI - RLO).



Definition asan_memcpy_run6a : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (dst src : Z) (n : nat) (bs : list byte) (ra : word)
         (sp : Z),
    rdn s6a_segs mem (zw src) n = Some bs ->
    0 <= dst -> dst + Z.of_nat n < 2 ^ 64 -> 0 <= src -> src + Z.of_nat n < 2 ^ 64 ->
    (dst + Z.of_nat n <= src \/ src + Z.of_nat n <= dst) ->
    mapped mem dst (Z.of_nat n) ->
    (0 < Z.of_nat n -> shz s6a_segs mem src (Z.of_nat n) /\ shz s6a_segs mem dst (Z.of_nat n)
                       /\ asan_win mem src (Z.of_nat n) /\ asan_win mem dst (Z.of_nat n)) ->
    rt_cellsA mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs mem ->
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
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs mem'.

 
Definition asan_memset_run6a : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (dst c n : Z) (ra : word) (sp : Z),
    0 <= dst -> 0 <= n -> dst + n < 2 ^ 64 -> 0 <= c < 2 ^ 64 ->
    mapped mem dst n -> (0 < n -> shz s6a_segs mem dst n /\ asan_win mem dst n) ->
    rt_cellsA mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs mem ->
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
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs mem'.

End FXG.
