(*                        target_run segment P_S08_TD (api r2          PLAIN, pin            , lps         ), FIXED STATEMENT.
   entry target_run+0x3c84; exit target_run+0x3cd4; 21 instructions (                  ).
   The 11-15 statement of this fragment (D17b/DP/Sp/PSpFrags.v) over the r2 vocabulary (Tr2/PSpFrame, Tr2/ArmStmtP, Tr2/PSpInv).
   r2 changes in this text: &V.h[0] = SPF + P_VH_OFF (712); frame bound P_TR_FRAME; registers through the r2 lregsP. Every 11-15 address in a comment is blanked.
   Plan:                                    Prove it in a SEPARATE file (P_S08_TD_proof.v); never edit this one. *)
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


  (** TD, register-only loop control (memory and D-state untouched); i in x8, k in x9, &V.h[i] in x18, x19 = 16, x24 = 1:
      head (an 11-15 address): x10 := 64, x8 := 0 (i), x9 := 64 (k), x18 := &V.h[0] -> (an 11-15 address) *)
  Definition frag_TD_head_stmtP : Prop :=
    forall (F : actxP) (m : mem) (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      evt psegs (fun ms' => ms' = MS (lregsP F x1 x5 x6 x7 (wz 0) (wz 64) (wz 64) x11 x12 x13 x14 x15 x16 x17 (wz (ac_sp F + P_VH_OFF)) (wz 16) x28 x29 x30 x31)
                                     FR (wz P_TD_ISTEP) fc None m (seg_rom psegs))
          (MS (lregsP F x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz 16) x28 x29 x30 x31) FR (wz P_TD_HEAD) fc None m (seg_rom psegs)).
  (** outer head (an 11-15 address) (k in x10): i := 0, x9 := k, x18 := &V.h[0] -> (an 11-15 address) *)
  Definition frag_TD_ohead_stmtP : Prop :=
    forall (F : actxP) (k : Z) (m : mem) (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      evt psegs (fun ms' => ms' = MS (lregsP F x1 x5 x6 x7 (wz 0) (wz k) (wz k) x11 x12 x13 x14 x15 x16 x17 (wz (ac_sp F + P_VH_OFF)) (wz 16) x28 x29 x30 x31)
                                     FR (wz P_TD_ISTEP) fc None m (seg_rom psegs))
          (MS (lregsP F x1 x5 x6 x7 x8 x9 (wz k) x11 x12 x13 x14 x15 x16 x17 x18 (wz 16) x28 x29 x30 x31) FR (wz P_TD_OHEAD) fc None m (seg_rom psegs)).
  (** inner body (an 11-15 address) for (k, i): "if (V.h[i].kind == k) dsl_hclear(&V, i)" -> inner tail (an 11-15 address) *)
  Definition frag_TD1_body_stmtP : Prop :=
    forall (F : actxP) (K : spconst) (d : DS) (st : PState) (m : mem) (s : pslots) (sv : svregs) (k i : Z)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_ok F K -> MINV F d st m -> spriv F s sv m -> dconst K d -> dinv d -> 1 <= k <= 64 -> 0 <= i < 16 -> frm0 fc ->
      implM psegs (bindD (handle_at (Z.to_N i)) (fun e => if h_kind e =? k then dsl_hclear KILL (Z.to_N i) else ret tt) d) st
        (fun r st' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
             ms' = MS (lregsP F y1 y5 y6 y7 (wz i) (wz k) y10 y11 y12 y13 y14 y15 y16 y17 (wz (ac_sp F + P_VH_OFF + 24 * i)) (wz 16) y28 y29 y30 y31)
                      FR' (wz P_TD_ITAIL) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ MINV F (snd r) st' m' /\ spriv F s sv m' /\ presP F (winF F) m m'
             /\ dinv (snd r) /\ td1_rel k (Z.to_N i) d (snd r))
        (MS (lregsP F x1 x5 x6 x7 (wz i) (wz k) x10 x11 x12 x13 x14 x15 x16 x17 (wz (ac_sp F + P_VH_OFF + 24 * i)) (wz 16) x28 x29 x30 x31)
            FR (wz P_TD_ISTEP) fc None m (seg_rom psegs)).
  (** inner tail (an 11-15 address): i++, x18 += 24; i+1 < 16 -> body (an 11-15 address), else outer tail (an 11-15 address) *)
  Definition frag_TD_itail_stmtP : Prop :=
    forall (F : actxP) (k i : Z) (m : mem) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      0 <= ac_sp F -> ac_sp F + P_TR_FRAME <= 2^64 -> 0 <= i < 16 ->
      evt psegs (fun ms' => ms' = MS (lregsP F x1 x5 x6 x7 (wz (i + 1)) (wz k) x10 x11 x12 x13 x14 x15 x16 x17 (wz (ac_sp F + P_VH_OFF + 24 * (i + 1))) (wz 16) x28 x29 x30 x31)
                                     FR (wz (if i + 1 <? 16 then P_TD_ISTEP else P_TD_OTAIL)) fc None m (seg_rom psegs))
          (MS (lregsP F x1 x5 x6 x7 (wz i) (wz k) x10 x11 x12 x13 x14 x15 x16 x17 (wz (ac_sp F + P_VH_OFF + 24 * i)) (wz 16) x28 x29 x30 x31)
              FR (wz P_TD_ITAIL) fc None m (seg_rom psegs)).
  (** outer tail (an 11-15 address): x10 := k-1; k > 1 -> outer head (an 11-15 address), else (x8 := 0) the second loop's body (an 11-15 address) *)
  Definition frag_TD_otail_stmtP : Prop :=
    forall (F : actxP) (k : Z) (m : mem) (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      1 <= k <= 64 ->
      evt psegs (fun ms' => ms' = MS (lregsP F x1 x5 x6 x7 (if 1 <? k then x8 else wz 0) (wz k) (wz (k - 1)) x11 x12 x13 x14 x15 x16 x17 x18 (wz 16) x28 x29 x30 x31)
                                     FR (wz (if 1 <? k then P_TD_OHEAD else P_TD2_STEP)) fc None m (seg_rom psegs))
          (MS (lregsP F x1 x5 x6 x7 x8 (wz k) x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz 16) x28 x29 x30 x31) FR (wz P_TD_OTAIL) fc None m (seg_rom psegs)).
  (** second loop body (an 11-15 address) for i: "dsl_hclear(&V, i)" -> tail (an 11-15 address) *)
  Definition frag_TD2_body_stmtP : Prop :=
    forall (F : actxP) (K : spconst) (d : DS) (st : PState) (m : mem) (s : pslots) (sv : svregs) (i : Z)
           (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_ok F K -> MINV F d st m -> spriv F s sv m -> dconst K d -> dinv d -> 0 <= i < 16 -> frm0 fc ->
      implM psegs (dsl_hclear KILL (Z.to_N i) d) st
        (fun r st' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
             ms' = MS (lregsP F y1 y5 y6 y7 (wz i) x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 (wz 16) y28 y29 y30 y31)
                      FR' (wz P_TD2_TAIL) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ MINV F (snd r) st' m' /\ spriv F s sv m' /\ presP F (winF F) m m'
             /\ dinv (snd r) /\ hclear_rel (Z.to_N i) d (snd r))
        (MS (lregsP F x1 x5 x6 x7 (wz i) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz 16) x28 x29 x30 x31) FR (wz P_TD2_STEP) fc None m (seg_rom psegs)).
  (** second loop tail (an 11-15 address): i++; i+1 < 16 -> body (an 11-15 address), else (an 11-15 address) *)
  Definition frag_TD2_tail_stmtP : Prop :=
    forall (F : actxP) (i : Z) (m : mem) (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      0 <= i < 16 ->
      evt psegs (fun ms' => ms' = MS (lregsP F x1 x5 x6 x7 (wz (i + 1)) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz 16) x28 x29 x30 x31)
                                     FR (wz (if i + 1 <? 16 then P_TD2_STEP else P_E0a)) fc None m (seg_rom psegs))
          (MS (lregsP F x1 x5 x6 x7 (wz i) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz 16) x28 x29 x30 x31) FR (wz P_TD2_TAIL) fc None m (seg_rom psegs)).
End Frags.
