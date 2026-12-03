(*                          (            ,        row 33): r2 port of         D17b/DUA/Zi/ZiPureStmtA.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiPureStmtA. *)
(* pc-inflate (ASan arm 21's five pure leaves, r0 STATEMENTS           ;                /        released the cut to
   pc-inflate,           placed the leaves with pc-inflate): inflateMark, inflateCodesUsed, inflateSyncPoint,
   inflateValidate and inflateUndermine on the S17 dsl ASan image, each ONE call of the model: the ASan twins of
   DU/Zi/ZiStmtDU's inflateMark_stmtU .. inflateUndermine_stmtU, in        's A_irwStmt PURE-call form (evtF over the
   caller's RNG; zi_preA / zi_apartA / zi_fpA / zi_retA word for word as inflateReset_stmtA and        's
   inflatePrime_stmtA use them), over ZiRepA.srep_infA.
   - Each call runs in a 16-byte frame that saves only ra and calls nothing (A_leafStmt's machine pieces amkA / acuA /
     aspA / avaA / aumA), so the stack is 16 bytes. The post's munch is the stream's intervals for Validate and
     Undermine (they write the state's wrap / sane word) and nothing for the three read-only calls, plus the stack below
     sp. The read-only calls keep the stream at (z, ist); the other two give the model's new state.
   - inflateMark returns a long and inflateCodesUsed an unsigned long, so their posts use [zi_retLA] (zi_retA without
     the int bound on a0) and state the value's range as U's statements do.
   - Every register the call does not read is general (A_isyncStmt's and inflatePrime_stmtA's convention), so arm 21
     can cite each statement as a Section hypothesis.
   - One premise beyond U's: inflateValidate takes `0 <= is_wrap ist` (the machine piece avaA's form; srep_infA has
     only the int range). The arm has it from its slot's CAR.
   Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 Api14 InflateCarReq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_leafStmt A_irwStmt.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** the stack each of the five calls uses below its sp: its own 16-byte frame (A_leafStmt) *)
Definition ILEAF_STACK_A : Z := 16.

(** A_irwStmt.zi_retA without its int bound on a0, for the two calls that return a long / unsigned long *)
Definition zi_retLA (F : bvmap 5 word) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
    (W : list (Z * Z)) (STK : Z) (m : mem) (rcv : Z) (P : mem -> Prop) (ms' : machine_state) : Prop :=
  exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ frm0 fc'
    /\ munch (W ++ [(lo, bv_unsigned sp)]) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m'
    /\ stk psegs m' lo (bv_unsigned sp) /\ stk_shz0 psegs m' (bv_unsigned sp) STK
    /\ P m'.

Section PureStmt.
  Context {rc : runConstT}.

  (** inflateMark(strm = pv) (long): read-only. THE MODEL InflateApi2.inflateMark_m ist *)
  Definition inflateMark_stmtA : Prop :=
    forall (RNG : footprint) (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv : Z) (z : zstrm) (ist : inflate_state),
      ZiRepA.srep_infA m L HA pv z ist -> A_irwStmt.zi_preA m lo sp ra fc ILEAF_STACK_A ->
      A_irwStmt.zi_apartA L pv ist lo sp -> A_irwStmt.zi_fpA RNG m L pv ist sp ILEAF_STACK_A ->
      evtF psegs RNG
        (fun ms' => -2^63 <= InflateApi2.inflateMark_m ist < 2^63
           /\ zi_retLA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo [] ILEAF_STACK_A m
                (InflateApi2.inflateMark_m ist) (fun m' => ZiRepA.srep_infA m' L HA pv z ist) ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz A_leafStmt.A_IMK) fc None m (seg_rom psegs)).

  (*               r2 (            ; as       's D17b/DP/Tr2/Sp/ZiStmtDP): inflateCodesUsed, inflateSyncPoint,
     inflateValidate and inflateUndermine are not linked in the r2 ASan pin (no AddrA name;          removed the
     undocumented calls): their statements inflateCodesUsed_stmtA, inflateSyncPoint_stmtA, inflateValidate_stmtA and
     inflateUndermine_stmtA are dropped. inflateMark_stmtA stays, unchanged. *)
End PureStmt.
