(*                        target_run segment P_S01_T (api r2          PLAIN, pin            , lps         ), FIXED STATEMENT.
   entry target_run+0x0 (main's [jal target_run]); exit target_run+0x1a0 (repeat head); 104 instructions (                  ).
   The 11-15 statement of this fragment (D17b/DP/Sp/PSpFrags.v) over the r2 vocabulary (Tr2/PSpFrame, Tr2/ArmStmtP, Tr2/PSpInv).
   r2 changes in this text: frame 1328 (ACTX sp - P_TR_FRAME); flags_slots has no status; the repeat-head registers (hregsP) are the r2 ones. Every 11-15 address in a comment is blanked.
   Plan:                                    Prove it in a SEPARATE file (P_S01_T_proof.v); never edit this one. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section Frags.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation KILL := (z_killD zkill_def zkill_inf).
  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).


  (* =================================================================== *)
  (** *** T: prologue, (an 11-15 address) -> (an 11-15 address) (config decode,                 , statics base, the constant band, loop constants) *)
  (* =================================================================== *)
  (** the band's run inputs as the prologue derives them (c0 = config[0] or 0; seed = RNG_XOR ^ config[1], or RNG_XOR; = [seed_of]) *)
  Definition t_pconst (A L : Z) (content config : list Z) : pconst :=
    PCONST (nth 0 config 0) (A + 2) L (A + 6 + L) (zlength content - 6 - L) (seed_of (nth 1 config 0)).

  Definition frag_T_stmtP : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem)
           (st : PState) (LB : list block) (p : bptr) (A cap L : Z) (content : list Z) (AB lo : Z) (errv : word) (bitmap : Z),
      RHEAP st LB m -> In (p, A, cap) LB ->
      bytes_at psegs m A (zbytes content) -> Forall (fun c => 0 <= c < 256) content ->
      zlength content <= cap -> cap <= 2^26 -> 0 <= L -> 6 + L <= zlength content ->
      bitmap = hdr_bitmap L content ->
      aef_cells0 psegs PAEF_BLOCK PAEF_EXT m bitmap -> dslc_cells0 m ->
      rauxv_ok m AB -> bv_unsigned sp <= AB -> AB <= 2^47 ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - PTARGET_RUN_STACK ->
      rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m ->
      mem_inv psegs m -> frm0 fc ->
      stdout_file m (ps_so st) ->
      tp = wz RATP -> bv_unsigned sp mod 16 = 0 ->
      a0 = wz (A + 2) -> a1 = wz L -> a2 = wz (A + 6 + L) -> a3 = wz (zlength content - 6 - L) ->
      let config := hdr_config L content in
      let payload := hdr_payload L content in
      let F := ACTX (bv_unsigned sp - P_TR_FRAME) (bv_unsigned gp) (p, A, cap) LB (A + 6 + L) (A + 2) lo AB (t_pconst A L content config) in
      let c0 := nth 0 config 0 in
      let K := SPC payload config (1 + c0 mod 4) (Z.testbit c0 2) (Z.shiftl 1024 (2 * ((c0 / 8) mod 4))) in
      let sv := SVR s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
      evt psegs
        (fun ms' => exists (x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31 : word) (FR' : bvmap 5 word) (fc' : bv 32)
                           (m' : mem) (s : pslots),
             ms' = MS (hregsP F 0 x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31) FR' (wz P_REPEAT_HEAD) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ RepHeadP F (init_dstate TGT bitmap config payload) st m'
             /\ spriv F s sv m' /\ slots_inv F K s /\ flags_slots s false /\ spctx_ok F K
             /\ presP F (winF F) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz ptarget_run_entry) fc None m (seg_rom psegs)).
End Frags.
