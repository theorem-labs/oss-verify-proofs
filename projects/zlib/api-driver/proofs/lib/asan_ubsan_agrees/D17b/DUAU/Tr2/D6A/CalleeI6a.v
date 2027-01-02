(*                        (api r2         , ASAN+UBSAN pin                     , lps         ):                              ,                
   11-15 ASan+UBSan text D17b/Both/D6A/CalleeI6a.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpFrame, USpInv -> DU/Tr2/PSpFrame, PSpInv). Image values: see
   the RETARGET notes below this header (none yet = the 11-15 values). *)
(* mmap-port (A-RT part 3, ASan line,           ;          's form              ): the call contracts of the program's
   libc calls that the ASan runtime intercepts, over the set-16 dsl ASan image, in Callee6a's msteps shape (from the
   call to the return, the frame registers kept, the memory effect), with Callee6a r3's runtime premises (rt_cellsA,
   mem_inv, the stack in HighMem, asan_win per checked range). The program calls __interceptor_trampoline_<f>, one
   `j` into ___interceptor_<f>.
   rt_real_slots: the cells the interceptors read that rt_cellsA does not have (                 item 3): REAL(<f>)
   slots, common flags, asan_inited;           discharges them from the ported start-up's end state. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Cells Step.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Abbreviation A6A_STRLEN_TR := AddrAU.f___interceptor_trampoline_strlen%Z.

(* REAL(strlen) holds musl's strlen; common_flags()->intercept_strlen (byte 251 of common_flags_dont_use) is 1;
   asan_inited and replace_intrin_cached are 1 (TryAsanInitFromRtl's cells, written there as F_tryinit reads them) *)
Definition rt_real_slots (mem : word -> option byte) : Prop :=
  MemRel.cell s6a_segs mem AddrAU.d__ZN14__interception11real_strlenE 8 AddrAU.f_strlen
  /\ MemRel.cell s6a_segs mem (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 251) 1 1
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells s6a_segs mem AddrAU.d__ZN6__asanL11asan_initedE
       [Cells.C1 (Z_to_bv 8 1); Cells.C1 (Z_to_bv 8 1)].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** strlen(s) through the interceptor: musl's strlen, then the read check of [s, s + len + 1). musl reads whole
   aligned words, so the bytes up to the next 8-byte boundary after the terminator are readable (slack). *)
Definition strlen_run6a : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (s : Z) (str slack : list byte) (ra : word) (sp : Z),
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
    exists regs' mem',
      msteps s6a_segs (mkst regs (zw A6A_STRLEN_TR) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw (Z.of_nat (length str)) /\ reg_get regs' 2 = zw sp
      /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out sp AM_STK) mem mem'
      /\ stk_shz0 s6a_segs mem' sp AM_STK
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem'.

End FXG.
