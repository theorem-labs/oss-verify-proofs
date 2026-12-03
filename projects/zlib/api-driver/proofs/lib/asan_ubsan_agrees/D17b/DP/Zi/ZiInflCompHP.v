(*         (P4, the DP lift at hp <> 0):       's DU/Zi/ZiInflCompHU.v ported to the plain build by renames (               ), then the P patches (                 ). *)
(*        (Part D, the inflate DU lift at hp <> 0,           ;          ): ZI_INFLATE's composition at hp <> 0, as
   ZiInflP.infl_stmt_at0 is at hp = 0: split on the call's ask (ans = None), then the schedule's bit: R
   (ZiInflTopHP.infl_R_hp, no ask), G (ZiInflTopHP.infl_G_hp over        's core, granted), D (ZiInflTopHP.infl_D_hp,
   denied). LXS4 unless SYNC is CAR v4's car_lxs. [zi_inflate_p]: ZI_INFLATE itself,
   hp = 0 and hp <> 0 through ZiInflP.infl_stmt_split. Still named: J6U's model statements, the zalloc hook's two
   outcomes as machine steps. F1's two facts are pc-inflate's InflateHpTie.seq_hlenq / idisp_hl. *)
(*                      (      G10, r2;                , the DP twin of    (3)): From ...D17b.DslSpec Require ArmStmtP -> From ...D17b.DP.Tr2 Require ArmStmtP, the copy whose prelro_cells0 the        statement modules use (qualified DP.Tr2.ArmStmtP.x names unchanged); nothing else *)
(*                      names only (     /    ,                ): qualified uses ArmStmtP.x (and LibRepP.x where listed in                     ) written DP.Tr2.ArmStmtP.x / DP.Tr2.LibRepP.x, because the short names also match the DU Tr2 modules once a D17b.DU text is loaded (                ); Require lines and statements otherwise unchanged *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateIeq InflateHead GzHeader Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP AddrP RMalloc_ifaceP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtHrepP.   (*      ZtHrepP -> Tr2 *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP.   (*      ZtRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.   (*      ArmStmtP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP ZiStmt2DP HookP.   (*      ZiStmtDP ZiStmt2DP HookP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import FlGen6p FlInf6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require HarnessFacts InflateCarDef InflateCarrier.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflInvC InflCallC InflWb0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require InflCtx6p InflHdLoopp Callee6cp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require CalleeKits6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require HookRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeqH InflateIeqHW InflateHpTie.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiInflP ZiInflRHP ZiInflTopHP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section ZiInflCompH.
  Context {rc : runConstT}.

  (** hp <> 0: the three cases *)
  Theorem infl_stmt_at_hp :
    (forall fx' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, @InflHdLoopp.hloop_stmt fx') ->
    (forall fx' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, @Callee6cp.crc32_run6pj fx' CalleeKits6p.ROM6p) -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
    InflCallC.rcc_stmt -> InflCallC.postc_stmt -> InflWb0.askwb_stmt ->
    HookRawP.zalloc_hook_granted -> HookRawP.zalloc_hook_denied ->
    forall hp, hp <> 0 -> ZiInflP.infl_stmt_at hp.
  Proof.
    intros HLOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAG ZAD hp HP0.
    unfold ZiInflP.infl_stmt_at.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk
           PRE SR HAT HR HF1 HF2 HF3 HF4 CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL OUTR
           OAB FLR ODJ E0.
    pose proof (InflateCarrier.car_lxs ist CARi) as LXi.
    destruct (snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush)) as [sz|] eqn:ASK.
    - destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:AEB.
      + exact (ZiInflTopHP.infl_D_hp d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd junk hp sz
                 HLOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAD (InflateHpTie.seq_hlenq ist) (InflateHpTie.idisp_hl flush) HP0
                 PRE SR HAT HR HF1 HF2 HF3 HF4 CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL
                 OUTR OAB FLR ODJ E0 LXi ASK AEB).
      + exact (ZiInflTopHP.infl_G_hp d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd junk hp sz
                 HLOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAG (InflateHpTie.seq_hlenq ist) (InflateHpTie.idisp_hl flush) HP0
                 PRE SR HAT HR HF1 HF2 HF3 HF4 CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL
                 OUTR OAB FLR ODJ E0 LXi ASK AEB).
    - exact (ZiInflTopHP.infl_R_hp d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd junk hp
               HLOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC (InflateHpTie.seq_hlenq ist) (InflateHpTie.idisp_hl flush) HP0
               PRE SR HAT HR HF1 HF2 HF3 HF4 CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL
               OUTR OAB FLR ODJ E0 LXi ASK).
  Qed.

  (** ZI_INFLATE (ZiStmt2DP.inflate_stmtP over srep_inf / hrep / hfp): hp = 0 by ZiInflP.infl_stmt_at0 (its LXS4 premise
      is CAR v4's car_lxs), hp <> 0 by infl_stmt_at_hp *)
  Theorem zi_inflate_p :
    (forall fx' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, @InflCtx6p.loop_stmt fx') ->
    (forall fx' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, @InflHdLoopp.hloop_stmt fx') ->
    (forall fx' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, @Callee6cp.crc32_run6pj fx' CalleeKits6p.ROM6p) -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
    InflCallC.rcc_stmt -> InflCallC.postc_stmt -> InflWb0.askwb_stmt ->
    HookRawP.zalloc_hook_granted -> HookRawP.zalloc_hook_denied ->
    ZiStmt2DP.inflate_stmtP ZiRepP.srep_inf ZtHrepP.hrep ZtHrepP.hfp.
  Proof.
    intros LOOP6 HLOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAG ZAD.
    apply ZiInflP.infl_stmt_split. intros hp. destruct (Z.eq_dec hp 0) as [->|HP0].
    - exact (ZiInflP.infl_stmt_at0 LOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAG ZAD
               (fun s C => InflateCarrier.car_lxs s C)).
    - exact (infl_stmt_at_hp HLOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAG ZAD
               hp HP0).
  Qed.
End ZiInflCompH.
