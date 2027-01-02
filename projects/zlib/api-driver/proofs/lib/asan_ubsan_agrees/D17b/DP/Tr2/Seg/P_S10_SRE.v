(*                        target_run segment P_S10_SRE (api r2          PLAIN, pin            , lps         ), FIXED STATEMENT.
   entry target_run+0x3d14; exit target_run+0x1a0 (next repeat) or target_run+0x3dbc; 42 instructions (                  ).
   The 11-15 statement of this fragment (D17b/DP/Sp/PSpFrags.v) over the r2 vocabulary (Tr2/PSpFrame, Tr2/ArmStmtP, Tr2/PSpInv).
   r2 changes in this text: S0 leaves rep in s0 (x8) for RE; s2 = 0x2010; no status word (RE sets only any_failed; exits with x10 = rep + 1, x11 = repeats - 1, x8 = rep). Every 11-15 address in a comment is blanked.
   Plan:                                    Prove it in a SEPARATE file (P_S10_SRE_proof.v); never edit this one. *)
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


  (** S0: summaryD: the counters, "arena = NULL; live = 0", snprintf of the summary line into line[240] (rep read off the band),
      fwrite(line, 1, min(r,239), stdout); x9 / x18 ride through *)
  Definition frag_S0_stmtP : Prop :=
    forall (F : actxP) (K : spconst) (d : DS) (st : PState) (m : mem) (s : pslots) (sv : svregs) (rep : Z)
           (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_ok F K -> FreedP hp F d st m -> spriv F s sv m -> slots_inv F K s -> ps_rep s = rep -> dconst K d -> dinv d ->
      0 <= rep < k_repeats K -> frm0 fc ->
      implM psegs (summaryD ps_so set_so_ps TGT rep d) st
        (fun r st' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
                                 (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
             ms' = MS (lregsP F y1 y5 y6 y7 (wz rep) (wz 0x4010) y10 y11 y12 y13 y14 y15 y16 y17 (wz 0x2010) x19 y28 y29 y30 y31)
                      FR' (wz P_RE) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ SummedP hp F (snd r) st' m' /\ spriv F s sv m' /\ presP F (winF F) m m')
        (MS (lregsP F x1 x5 x6 x7 x8 (wz 0x4010) x10 x11 x12 x13 x14 x15 x16 x17 (wz 0x2010) x19 x28 x29 x30 x31) FR (wz P_S0) fc None m (seg_rom psegs)).

  (** RE: end of a repeat: "if (V.failed) any_failed = 1; rep++; rep < repeats ?" — the flags and rep are
      band words ([set_flags]); exits with x10 = rep + 1 at the repeat head, or at the return path *)
  Definition set_flags (s : pslots) (af : Z) : pslots := PSL af (ps_rep s).

  Definition frag_RE_stmtP : Prop :=
    forall (F : actxP) (K : spconst) (d : DS) (st : PState) (m : mem) (s : pslots) (sv : svregs) (rep : Z) (any_failed : bool)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_ok F K -> SummedP hp F d st m -> spriv F s sv m -> slots_inv F K s -> flags_slots s any_failed -> ps_rep s = rep -> dconst K d ->
      0 <= rep < k_repeats K ->
      evt psegs
        (fun ms' => exists (m' : mem) (s' : pslots),
             ms' = MS (hregsP F (rep + 1) x1 x5 x6 x7 (wz rep) (wz (k_repeats K - 1)) x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31)
                      FR (wz (if rep + 1 =? k_repeats K then P_X else P_REPEAT_HEAD)) fc None m' (seg_rom psegs)
             /\ RepHeadP F d st m' /\ spriv F s' sv m' /\ slots_inv F K s' /\ ps_rep s' = rep
             /\ flags_slots s' (any_failed || d_failed d)
             /\ presP F (winF F) m m')
        (MS (lregsP F x1 x5 x6 x7 (wz rep) (wz 0x4010) x10 x11 x12 x13 x14 x15 x16 x17 (wz 0x2010) x19 x28 x29 x30 x31) FR (wz P_RE) fc None m (seg_rom psegs)).
End Frags.
