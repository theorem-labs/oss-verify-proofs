(*                      (                         ;                    start,        order,            ed.2 MINE): the AU edition of
   the 11-15 Both D17b/Both/DUA/Zc/ZcC2WrapA.v (      unreplayed copy, 0 replay lines), names kept (   ), by the Both route:
   port_r4 +            , retarget_r5 +             (                         ).
   The route holds because the AU r2 compress2_z, compress2, compress, deflateInit_, deflateInit2_ and deflateEnd are
   EQUAL up to addresses to the 11-15 Both asan-ubsan build's (1064 / 132 / 136 / 28 / 2276 / 980 bytes, the same
   instruction counts; their 12 differing instructions are low halves of PC-relative pairs that name the same symbol +
   offset on both: the shadow .got slot, the stack-use-after-return flag's .got slot, z_errmsg's .got slot, zcalloc,
   zcfree, the frame description string and the version string (both STR-EQUAL), and one .rodata constant whose loaded
   value is equal); deflate and its block functions likewise (D6A/DeflApiF6a's header). __asan_memset is the runtime
   contract (Hypothesis AMEMSET), the stack-malloc call goes through J6BA/IbRt6a / IbStk6a (          /          ).
   CHANGES: the image range in its decimal spelling (no AU-FIXED row for it) written in AU-FIXED's form
   `rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)` (agreed with           for the U2 twins;                    
   the     form;     line with the publish) (wrap_pro); the 11-15 bound line(s) `Ei : <11-15 number> < AddrAU.img_hi` deleted (AddrAU.img_hi is a numeral
   notation, so on AU they are closed numeral facts; no sentence names Ei).
         twelve proof-only speed hunks of my placed ASan ZcC2WrapA word for word (                    LiaFastL's
   lia and dlia_l; dlia_l in eleven side goals). *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                           (zlib 1.4;             's YES of       , point 1): compress2_stmtA and compress_stmtA
   from ONE inner statement about compress2_z, by the two 32-byte ASan wrappers (ZcC2EpiA.c2w_pro_a / c2w_epi_a,
   cw_pro_a / cw_epi_a). The inner statement [compress2z_stmtA] is compress2_stmtA at compress2_z's entry with
   - the stack budget ZC_STACK_Z = ZC_STACK_A - 64 (the wrappers' frames sit between the statement's sp and
     compress2_z's; the walks ZcC2EntA4 / ZcC2TopA1 ask 65472 bytes),
   - the length cell AT the entry sp (the wrapper's frame word; a1 = sp), not in a fake frame of FK (zc_cbufsA's r4
     conjunct becomes dlc = sp; c2_to_dinit takes either: a client address at sp),
   - zc_preA / zc_postA with the budget as a parameter (zc_preK / zc_postK: the same text, ZC_STACK_A -> K; checked
     equal at K = ZC_STACK_A below).
   ZcC2MainA proves [compress2z_stmtA] (the walk from pcz_c2); this text closes the two statements the arms take.
   NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiBackStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_d2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcLiftA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2EntA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2EntA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2EpiA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2TopA0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2TopA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState CellBridge Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2KeepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZcC2WrapA () := KReplay.lz_vm "##Y2I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees7DslSpec6DState6dstate00C!sw[4Spec8AsanCtrl4aptrI8!tk^Zlib2zt00!sld4zobj!uP^2E16MemRel7frangesC!w<dVmRepA9aef_cellsC:!w=[D17b4DUAU6DAUImg5pseg!svn:PAEF_BLOCK!s{m8!s{$EXT!w[f9!s7$_outI!}M=Z00C56Stdlib6ZArith6BinInt1Z2le!~/>Z01!s`<3add!sa@!~EH1!u{f<disj_!z]&K!#3=05Logic3and01I!sA72eq00!#3r;:comparison!#5P-!sL>2!sLH3!tZ85False!t]4!u:-0C!sA76eq_ind!s]84True!u24!sB/1!sz89!tZ$_ind!wh\3Lib4Step8rw!~H%!v:<4list02I!t9_5Cells4cell00K!spk4C!#;Y?7Z_to_bv!uPB1!t^l2C!#;<i9d_sched3!sxoalloc_n!udl1!#=%`6Prelim7zlength!#7j[6Common3Dsl8DslBytes4byte!sxk!v^%!wV$_ext!wXk5d_cfg!#5N9x!#5N=!zt%!sF=3nat!#4;3!#C%,!w6&!sF13Nat3subK!s|@2!sEA!|Xm5!u5<3app!sC,5Lists7ListDef3mapC<!#>Jc3Tr22Zc9ZcC2WrapA@img!#5{$!sR%WC4!#<g%9micromega;ZifyClasses7rew_iff!#=6;6of_nat!#=V<max!sC=sub!tOB5mkrel!#9277iff_sym!t,34Znat5Nat2Z7inj_iff!#:672eq01!tMB6mkapp2!t1+5!t0$8PeanoNa!z&+!tQ>;inj_sub_!v#6!sM-9is_nonneg!vL<8max_spec!|x9or!#B_?tI!u`5:ZM!uk,!sW$!y}$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eK!#?t4!#3b,uni!t\?4kind01!t|F5!sJF3!sJF4K!ulL!te77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!#5a<!vb%1!sF<!#S&&2!wk<8B!uI&C!z<@CZ!sT$Checker_sou!xH?bool!#GN=!sF%1!t@A=!t@0C!{8<4find!vbE3C!#8~d:!#7>$size!#4^9x01".
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*               steps 1 + 3 (                      method, text-local; measured against the plain build) *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac dlia_l := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.LiaTuning.dlia.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module AM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.
Module BK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.RegsFull.
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module S6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.

(** the inner budget: ZC_STACK_A less the wrappers' frames (uncompress2's 64 the largest) *)
Definition ZC_STACK_Z : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_STACK_A - 64.

Lemma ret_pc_c2wr : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EpiA.pcz_c2wr) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EpiA.pcz_c2wr.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma ret_pc_cwr : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EpiA.pcz_cwr) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EpiA.pcz_cwr.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma even_c2wr : bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EpiA.pcz_c2wr) mod 2 = 0.
Proof. vm_compute. reflexivity. Qed.
Lemma even_cwr : bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EpiA.pcz_cwr) mod 2 = 0.
Proof. vm_compute. reflexivity. Qed.

(* ===================================================================================================== *)
(** ** The two wrappers at the machine-state level of the statements                                     *)
(* ===================================================================================================== *)
Section Wrap.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** a 32-byte wrapper's prologue over compress2_z (entry pcw, the call's return pcwr, a4 at the call [A4 a4]):
      from the statement's entry state to compress2_z's entry, the length word at sp - 32 *)
  Definition wrap_pro (pcw pcwr : Z) (A4 : word -> word) : Prop :=
    forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dlc dlen : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv S6.s6a_segs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (bv_unsigned sp) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo ->
    lo + 32 <= bv_unsigned sp -> bv_unsigned sp <= 2 ^ 47 -> bv_unsigned sp mod 16 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (bv_unsigned sp - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= dlc -> dlc + 8 <= lo -> dlc mod 8 = 0 -> 0 <= dlen < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m dlc [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz dlen)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m dlc 8 ->
    (forall (m1 : mem) (x15 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv S6.s6a_segs m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m1 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 32) 8 dlen ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 24) 8 (bv_unsigned s1) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 16) 8 (bv_unsigned s0) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 8) 8 (bv_unsigned ra) ->
       (forall x : word, ~ (bv_unsigned sp - 32 <= bv_unsigned x < bv_unsigned sp) -> m1 x = m x) ->
       (forall x : word, m x <> None -> m1 x <> None) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcwr) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bv_unsigned sp - 32)) gp tp t0 t1 t2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dlc / 2 ^ 3 + 2147450880)) a0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bv_unsigned sp - 32)) a2 a3 (A4 a4) x15 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA1.pcz_c2) fc None m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcw) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  (** its epilogue: from compress2_z's return to the caller, the length word copied out to *destLen *)
  Definition wrap_epi (pcwr : Z) : Prop :=
    forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (SPw dlc dl' v1 v8 v9 : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi + 1024 <= SPw -> SPw + 32 <= 2 ^ 47 -> SPw mod 16 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 -> dlc mod 8 = 0 -> (SPw + 32 <= dlc \/ dlc + 8 <= SPw) ->
    0 <= dl' < 2 ^ 64 -> 0 <= v1 < 2 ^ 64 -> v1 mod 2 = 0 -> 0 <= v8 < 2 ^ 64 -> 0 <= v9 < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (dlc / 2 ^ 3 + 2147450880) 1 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m SPw 8 dl' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (SPw + 8) 8 v9 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (SPw + 16) 8 v8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (SPw + 24) 8 v1 ->
    (forall x : word, dlc <= bv_unsigned x < dlc + 8 -> m x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG SPw 32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG dlc 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (dlc / 2 ^ 3 + 2147450880) 1 ->
    (forall (m' : mem) (a1' : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m' dlc 8 dl' ->
       (forall x : word, ~ (dlc <= bv_unsigned x < dlc + 8) -> m' x = m x) ->
       (forall x : word, m x <> None -> m' x <> None) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (SPw + 32)) gp tp t0 t1 t2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v9) a0 a1' a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcwr) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SPw) gp tp t0 t1 t2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dlc / 2 ^ 3 + 2147450880))
               a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcwr) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  (** compress2's prologue *)
  Lemma c2w_top_pro : wrap_pro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EpiA.pcz_c2w OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EpiA.pcz_c2wr (fun w => w).
  Proof.
    unfold wrap_pro.
    intros Q RNG m FR fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo dlc dlen MI RTC STK HHI LOSP SPH SP16 RLO RIMG DIMG DLO D8 DLN DLC DSL K.
    set (SP := bv_unsigned sp) in *.
    assert (SPb : 0 <= SP < 2 ^ 64) by (subst SP; apply bv_unsigned_in_range).
    let v := eval vm_compute in AddrAU.img_hi in assert (Ei : AddrAU.img_hi = v) by reflexivity.
    unfold HIGHMEM_LO in HHI.
    pose proof RTC as (SHB0 & _ & _).
    pose proof (ShadowE1.shbase_cells S6.s6a_segs m SHB0) as (CSG & CSV).
    pose proof (ZdDeflRepA.mapped_of_stkA m lo SP (SP - 32) 32 STK ltac:(lia) ltac:(lia) ltac:(unfold HIGHMEM_LO; lia))
      as MF.
    (* *destLen: its cell, its shadow byte (zero, from its slice), its footprint *)
    pose proof (DSL dlc 8 ltac:(lia) ltac:(lia) ltac:(lia)) as (DSZ & DWIN & DRNG & DWSR).
    assert (CD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m dlc 8 dlen) by exact (ZdDeflRepA.rw8_cellA m dlc dlen DLC).
    assert (DD : 0 <= dlc / 2 ^ 3 /\ dlc / 2 ^ 3 + 1 <= 2 ^ 44) by (Z.div_mod_to_equations; lia).
    assert (ESD : shadow_of dlc = dlc / 2 ^ 3 + 2147450880) by apply ShadowSym.shadow_of_div.
    assert (SD0 : m (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0)).
    { destruct DSZ as (r & Hr & U). unfold shz_bytes in U.
      replace (nshz dlc 8) with 1%nat in U
        by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      cbn [Nat.pred repeat app] in U.
      assert (R0 : r = 0) by (unfold shz_last_ok in Hr; Z.div_mod_to_equations; lia). subst r.
      destruct U as (_ & _ & U). specialize (U 0%nat ltac:(cbn; lia)). cbn [nth_error] in U.
      rewrite Z.add_0_r, ESD in U. rewrite ref_mrd_overlay in U by (rewrite Mem.wa_unsigned by lia; lia).
      exact U. }
    assert (CDS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (dlc / 2 ^ 3 + 2147450880) 1 0)
      by (apply ZcC2TopA0.cell1_0_of_byte; [lia| exact SD0]).
    assert (RDS : rng RNG (dlc / 2 ^ 3 + 2147450880) 1).
    { unfold CalleeF6a.win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF in DWSR.
      rewrite !Z.shiftr_div_pow2 in DWSR by lia. change (2 ^ 3) with 8 in *.
      eapply rng_sub; [exact DWSR | Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia]. }
    (* the walk *)
    destruct (@ZcC2EpiA.c2w_pro_a (OP.mkFP FR fc) RNG m
                (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (zw dlc) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                SP dlc dlen ltac:(subst SP; rewrite zw_u; reflexivity) eq_refl ltac:(unfold HIGHMEM_LO; lia) SPH SP16
                DIMG ltac:(lia) D8 DLN ltac:(lia) CSG CSV CDS CD ltac:(intros x Hx; apply MF; lia)
                ltac:(eapply rng_sub; [exact RLO | lia | lia]) DRNG RDS RIMG)
      as (R1 & M1 & MS1 & R1_1 & R1_2 & R1_8 & R1_9 & R1_11 & FR1 & C32 & C24 & C16 & C8 & AG1 & G1).
    (* the memory after the prologue: only the wrapper's frame changed *)
    assert (AG1' : agree_out [(SP - 32, 32)] m M1).
    { intros x Hx. apply AG1. intros Hin. apply Hx. cbn [in_franges]. left. lia. }
    assert (D1 : disj_franges [(SP - 32, 32)] 0 AddrAU.img_hi).
    { intros x Hx Hin. cbn [in_franges] in Hin. lia. }
    pose proof (IbRt6a.rt_cellsA_agree _ m M1 AG1' D1 RTC) as RTC1.
    assert (MI1 : Mem.mem_inv S6.s6a_segs M1).
    { eapply IbRt6a.mem_inv_agree; [exact AG1' | | exact MI]. intros x Hx. cbn [in_franges] in Hx. apply MF. lia. }
    eapply (ZcC2EntA4.zc_evtF_of_mstepsF_mkR' psegs RNG _ _ FR (zw ZcC2EpiA.pcz_c2w) (zw ZcC2EntA1.pcz_c2) fc m M1
              (seg_rom psegs) R1).
    { apply RF.rfull_mkR. }
    { exact MS1. }
    intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
      x31 ER1.
    subst R1.
    destruct (BK.getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 x28 x29 x30 x31)
      as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19 & g20
          & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
    destruct (BK.getr_mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (zw dlc) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
      as (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & h15 & h16 & h17 & h18 & h19 & h20
          & h21 & h22 & h23 & h24 & h25 & h26 & h27 & h28 & h29 & h30 & h31).
    rewrite g1 in R1_1. rewrite g2 in R1_2. rewrite g8 in R1_8. rewrite g9 in R1_9. rewrite g11 in R1_11.
    rewrite h1 in C8. rewrite h8 in C16. rewrite h9 in C24.
    pose proof (FR1 3%bv eq_refl) as X3. rewrite g3, h3 in X3.
    pose proof (FR1 4%bv eq_refl) as X4. rewrite g4, h4 in X4.
    pose proof (FR1 5%bv eq_refl) as X5. rewrite g5, h5 in X5.
    pose proof (FR1 6%bv eq_refl) as X6. rewrite g6, h6 in X6.
    pose proof (FR1 7%bv eq_refl) as X7. rewrite g7, h7 in X7.
    pose proof (FR1 10%bv eq_refl) as X10. rewrite g10, h10 in X10.
    pose proof (FR1 12%bv eq_refl) as X12. rewrite g12, h12 in X12.
    pose proof (FR1 13%bv eq_refl) as X13. rewrite g13, h13 in X13.
    pose proof (FR1 14%bv eq_refl) as X14. rewrite g14, h14 in X14.
    pose proof (FR1 16%bv eq_refl) as X16. rewrite g16, h16 in X16.
    pose proof (FR1 17%bv eq_refl) as X17. rewrite g17, h17 in X17.
    pose proof (FR1 18%bv eq_refl) as X18. rewrite g18, h18 in X18.
    pose proof (FR1 19%bv eq_refl) as X19. rewrite g19, h19 in X19.
    pose proof (FR1 20%bv eq_refl) as X20. rewrite g20, h20 in X20.
    pose proof (FR1 21%bv eq_refl) as X21. rewrite g21, h21 in X21.
    pose proof (FR1 22%bv eq_refl) as X22. rewrite g22, h22 in X22.
    pose proof (FR1 23%bv eq_refl) as X23. rewrite g23, h23 in X23.
    pose proof (FR1 24%bv eq_refl) as X24. rewrite g24, h24 in X24.
    pose proof (FR1 25%bv eq_refl) as X25. rewrite g25, h25 in X25.
    pose proof (FR1 26%bv eq_refl) as X26. rewrite g26, h26 in X26.
    pose proof (FR1 27%bv eq_refl) as X27. rewrite g27, h27 in X27.
    pose proof (FR1 28%bv eq_refl) as X28. rewrite g28, h28 in X28.
    pose proof (FR1 29%bv eq_refl) as X29. rewrite g29, h29 in X29.
    pose proof (FR1 30%bv eq_refl) as X30. rewrite g30, h30 in X30.
    pose proof (FR1 31%bv eq_refl) as X31. rewrite g31, h31 in X31.
    clear g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29
          g30 g31 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
          h28 h29 h30 h31 FR1 MS1.
    subst x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31.
    exact (K M1 x15 MI1 RTC1 C32 C24 C16 C8 AG1 G1).
  Qed.

  (** compress2's epilogue: from compress2_z's return (+0x40) to the caller, the length word copied out to *destLen *)
  Lemma c2w_top_epi : wrap_epi OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EpiA.pcz_c2wr.
  Proof.
    unfold wrap_epi.
    intros Q RNG m FR fc gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      SPw dlc dl' v1 v8 v9 HSP HSP2 SP16 DIMG D47 D8 DSEP DLN V1 V1E V8 V9 CDS C0 C8 C16 C24 WD RS RD RDS K.
    assert (DD : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
    destruct (@ZcC2EpiA.c2w_epi_a (OP.mkFP FR fc) RNG m
                (mkR (zw ZcC2EpiA.pcz_c2wr) (zw SPw) gp tp t0 t1 t2 (zw dlc) (zw (dlc / 2 ^ 3 + 2147450880))
                     a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                SPw dlc dl' v1 v8 v9 eq_refl eq_refl eq_refl HSP HSP2 SP16 DIMG D47 D8 DSEP DLN V1 V1E V8 V9
                CDS C0 C8 C16 C24 WD RS RD RDS)
      as (R1 & M1 & MS1 & R1_1 & R1_2 & R1_8 & R1_9 & R1_11 & FR1 & CD1 & AG1 & G1).
    eapply (ZcC2EntA4.zc_evtF_of_mstepsF_mkR' psegs RNG _ _ FR (zw ZcC2EpiA.pcz_c2wr) (zw v1) fc m M1
              (seg_rom psegs) R1).
    { apply RF.rfull_mkR. }
    { exact MS1. }
    intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
      x31 ER1.
    subst R1.
    destruct (BK.getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 x28 x29 x30 x31)
      as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19 & g20
          & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
    destruct (BK.getr_mkR (zw ZcC2EpiA.pcz_c2wr) (zw SPw) gp tp t0 t1 t2 (zw dlc) (zw (dlc / 2 ^ 3 + 2147450880))
                a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      as (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & h15 & h16 & h17 & h18 & h19 & h20
          & h21 & h22 & h23 & h24 & h25 & h26 & h27 & h28 & h29 & h30 & h31).
    rewrite g1 in R1_1. rewrite g2 in R1_2. rewrite g8 in R1_8. rewrite g9 in R1_9. rewrite g11 in R1_11.
    pose proof (FR1 3%bv eq_refl) as X3. rewrite g3, h3 in X3.
    pose proof (FR1 4%bv eq_refl) as X4. rewrite g4, h4 in X4.
    pose proof (FR1 5%bv eq_refl) as X5. rewrite g5, h5 in X5.
    pose proof (FR1 6%bv eq_refl) as X6. rewrite g6, h6 in X6.
    pose proof (FR1 7%bv eq_refl) as X7. rewrite g7, h7 in X7.
    pose proof (FR1 10%bv eq_refl) as X10. rewrite g10, h10 in X10.
    pose proof (FR1 12%bv eq_refl) as X12. rewrite g12, h12 in X12.
    pose proof (FR1 13%bv eq_refl) as X13. rewrite g13, h13 in X13.
    pose proof (FR1 14%bv eq_refl) as X14. rewrite g14, h14 in X14.
    pose proof (FR1 15%bv eq_refl) as X15. rewrite g15, h15 in X15.
    pose proof (FR1 16%bv eq_refl) as X16. rewrite g16, h16 in X16.
    pose proof (FR1 17%bv eq_refl) as X17. rewrite g17, h17 in X17.
    pose proof (FR1 18%bv eq_refl) as X18. rewrite g18, h18 in X18.
    pose proof (FR1 19%bv eq_refl) as X19. rewrite g19, h19 in X19.
    pose proof (FR1 20%bv eq_refl) as X20. rewrite g20, h20 in X20.
    pose proof (FR1 21%bv eq_refl) as X21. rewrite g21, h21 in X21.
    pose proof (FR1 22%bv eq_refl) as X22. rewrite g22, h22 in X22.
    pose proof (FR1 23%bv eq_refl) as X23. rewrite g23, h23 in X23.
    pose proof (FR1 24%bv eq_refl) as X24. rewrite g24, h24 in X24.
    pose proof (FR1 25%bv eq_refl) as X25. rewrite g25, h25 in X25.
    pose proof (FR1 26%bv eq_refl) as X26. rewrite g26, h26 in X26.
    pose proof (FR1 27%bv eq_refl) as X27. rewrite g27, h27 in X27.
    pose proof (FR1 28%bv eq_refl) as X28. rewrite g28, h28 in X28.
    pose proof (FR1 29%bv eq_refl) as X29. rewrite g29, h29 in X29.
    pose proof (FR1 30%bv eq_refl) as X30. rewrite g30, h30 in X30.
    pose proof (FR1 31%bv eq_refl) as X31. rewrite g31, h31 in X31.
    clear g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29
          g30 g31 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
          h28 h29 h30 h31 FR1 MS1.
    subst x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
          x30 x31.
    exact (K M1 _ CD1 AG1 G1).
  Qed.

  (** compress's prologue (li a4,-1 before the call) *)
  Lemma cw_top_pro : wrap_pro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EpiA.pcz_cw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EpiA.pcz_cwr (fun _ => Z_to_bv 64 (-1)).
  Proof.
    unfold wrap_pro.
    intros Q RNG m FR fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo dlc dlen MI RTC STK HHI LOSP SPH SP16 RLO RIMG DIMG DLO D8 DLN DLC DSL K.
    set (SP := bv_unsigned sp) in *.
    assert (SPb : 0 <= SP < 2 ^ 64) by (subst SP; apply bv_unsigned_in_range).
    let v := eval vm_compute in AddrAU.img_hi in assert (Ei : AddrAU.img_hi = v) by reflexivity.
    unfold HIGHMEM_LO in HHI.
    pose proof RTC as (SHB0 & _ & _).
    pose proof (ShadowE1.shbase_cells S6.s6a_segs m SHB0) as (CSG & CSV).
    pose proof (ZdDeflRepA.mapped_of_stkA m lo SP (SP - 32) 32 STK ltac:(lia) ltac:(lia) ltac:(unfold HIGHMEM_LO; lia))
      as MF.
    (* *destLen: its cell, its shadow byte (zero, from its slice), its footprint *)
    pose proof (DSL dlc 8 ltac:(lia) ltac:(lia) ltac:(lia)) as (DSZ & DWIN & DRNG & DWSR).
    assert (CD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m dlc 8 dlen) by exact (ZdDeflRepA.rw8_cellA m dlc dlen DLC).
    assert (DD : 0 <= dlc / 2 ^ 3 /\ dlc / 2 ^ 3 + 1 <= 2 ^ 44) by (Z.div_mod_to_equations; lia).
    assert (ESD : shadow_of dlc = dlc / 2 ^ 3 + 2147450880) by apply ShadowSym.shadow_of_div.
    assert (SD0 : m (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0)).
    { destruct DSZ as (r & Hr & U). unfold shz_bytes in U.
      replace (nshz dlc 8) with 1%nat in U
        by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      cbn [Nat.pred repeat app] in U.
      assert (R0 : r = 0) by (unfold shz_last_ok in Hr; Z.div_mod_to_equations; lia). subst r.
      destruct U as (_ & _ & U). specialize (U 0%nat ltac:(cbn; lia)). cbn [nth_error] in U.
      rewrite Z.add_0_r, ESD in U. rewrite ref_mrd_overlay in U by (rewrite Mem.wa_unsigned by lia; lia).
      exact U. }
    assert (CDS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (dlc / 2 ^ 3 + 2147450880) 1 0)
      by (apply ZcC2TopA0.cell1_0_of_byte; [lia| exact SD0]).
    assert (RDS : rng RNG (dlc / 2 ^ 3 + 2147450880) 1).
    { unfold CalleeF6a.win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF in DWSR.
      rewrite !Z.shiftr_div_pow2 in DWSR by lia. change (2 ^ 3) with 8 in *.
      eapply rng_sub; [exact DWSR | Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia]. }
    (* the walk *)
    destruct (@ZcC2EpiA.cw_pro_a (OP.mkFP FR fc) RNG m
                (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (zw dlc) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                SP dlc dlen ltac:(subst SP; rewrite zw_u; reflexivity) eq_refl ltac:(unfold HIGHMEM_LO; lia) SPH SP16
                DIMG ltac:(lia) D8 DLN ltac:(lia) CSG CSV CDS CD ltac:(intros x Hx; apply MF; lia)
                ltac:(eapply rng_sub; [exact RLO | lia | lia]) DRNG RDS RIMG)
      as (R1 & M1 & MS1 & R1_1 & R1_2 & R1_8 & R1_9 & R1_11 & R1_14 & FR1 & C32 & C24 & C16 & C8 & AG1 & G1).
    (* the memory after the prologue: only the wrapper's frame changed *)
    assert (AG1' : agree_out [(SP - 32, 32)] m M1).
    { intros x Hx. apply AG1. intros Hin. apply Hx. cbn [in_franges]. left. lia. }
    assert (D1 : disj_franges [(SP - 32, 32)] 0 AddrAU.img_hi).
    { intros x Hx Hin. cbn [in_franges] in Hin. lia. }
    pose proof (IbRt6a.rt_cellsA_agree _ m M1 AG1' D1 RTC) as RTC1.
    assert (MI1 : Mem.mem_inv S6.s6a_segs M1).
    { eapply IbRt6a.mem_inv_agree; [exact AG1' | | exact MI]. intros x Hx. cbn [in_franges] in Hx. apply MF. lia. }
    eapply (ZcC2EntA4.zc_evtF_of_mstepsF_mkR' psegs RNG _ _ FR (zw ZcC2EpiA.pcz_cw) (zw ZcC2EntA1.pcz_c2) fc m M1
              (seg_rom psegs) R1).
    { apply RF.rfull_mkR. }
    { exact MS1. }
    intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
      x31 ER1.
    subst R1.
    destruct (BK.getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 x28 x29 x30 x31)
      as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19 & g20
          & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
    destruct (BK.getr_mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (zw dlc) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
      as (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & h15 & h16 & h17 & h18 & h19 & h20
          & h21 & h22 & h23 & h24 & h25 & h26 & h27 & h28 & h29 & h30 & h31).
    rewrite g1 in R1_1. rewrite g2 in R1_2. rewrite g8 in R1_8. rewrite g9 in R1_9. rewrite g11 in R1_11. rewrite g14 in R1_14.
    rewrite h1 in C8. rewrite h8 in C16. rewrite h9 in C24.
    pose proof (FR1 3%bv eq_refl) as X3. rewrite g3, h3 in X3.
    pose proof (FR1 4%bv eq_refl) as X4. rewrite g4, h4 in X4.
    pose proof (FR1 5%bv eq_refl) as X5. rewrite g5, h5 in X5.
    pose proof (FR1 6%bv eq_refl) as X6. rewrite g6, h6 in X6.
    pose proof (FR1 7%bv eq_refl) as X7. rewrite g7, h7 in X7.
    pose proof (FR1 10%bv eq_refl) as X10. rewrite g10, h10 in X10.
    pose proof (FR1 12%bv eq_refl) as X12. rewrite g12, h12 in X12.
    pose proof (FR1 13%bv eq_refl) as X13. rewrite g13, h13 in X13.
    pose proof (FR1 16%bv eq_refl) as X16. rewrite g16, h16 in X16.
    pose proof (FR1 17%bv eq_refl) as X17. rewrite g17, h17 in X17.
    pose proof (FR1 18%bv eq_refl) as X18. rewrite g18, h18 in X18.
    pose proof (FR1 19%bv eq_refl) as X19. rewrite g19, h19 in X19.
    pose proof (FR1 20%bv eq_refl) as X20. rewrite g20, h20 in X20.
    pose proof (FR1 21%bv eq_refl) as X21. rewrite g21, h21 in X21.
    pose proof (FR1 22%bv eq_refl) as X22. rewrite g22, h22 in X22.
    pose proof (FR1 23%bv eq_refl) as X23. rewrite g23, h23 in X23.
    pose proof (FR1 24%bv eq_refl) as X24. rewrite g24, h24 in X24.
    pose proof (FR1 25%bv eq_refl) as X25. rewrite g25, h25 in X25.
    pose proof (FR1 26%bv eq_refl) as X26. rewrite g26, h26 in X26.
    pose proof (FR1 27%bv eq_refl) as X27. rewrite g27, h27 in X27.
    pose proof (FR1 28%bv eq_refl) as X28. rewrite g28, h28 in X28.
    pose proof (FR1 29%bv eq_refl) as X29. rewrite g29, h29 in X29.
    pose proof (FR1 30%bv eq_refl) as X30. rewrite g30, h30 in X30.
    pose proof (FR1 31%bv eq_refl) as X31. rewrite g31, h31 in X31.
    clear g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29
          g30 g31 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
          h28 h29 h30 h31 FR1 MS1.
    subst x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31.
    exact (K M1 x15 MI1 RTC1 C32 C24 C16 C8 AG1 G1).
  Qed.

  (** compress's epilogue: from compress2_z's return (+0x44) to the caller, the length word copied out to *destLen *)
  Lemma cw_top_epi : wrap_epi OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EpiA.pcz_cwr.
  Proof.
    unfold wrap_epi.
    intros Q RNG m FR fc gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      SPw dlc dl' v1 v8 v9 HSP HSP2 SP16 DIMG D47 D8 DSEP DLN V1 V1E V8 V9 CDS C0 C8 C16 C24 WD RS RD RDS K.
    assert (DD : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
    destruct (@ZcC2EpiA.cw_epi_a (OP.mkFP FR fc) RNG m
                (mkR (zw ZcC2EpiA.pcz_cwr) (zw SPw) gp tp t0 t1 t2 (zw dlc) (zw (dlc / 2 ^ 3 + 2147450880))
                     a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                SPw dlc dl' v1 v8 v9 eq_refl eq_refl eq_refl HSP HSP2 SP16 DIMG D47 D8 DSEP DLN V1 V1E V8 V9
                CDS C0 C8 C16 C24 WD RS RD RDS)
      as (R1 & M1 & MS1 & R1_1 & R1_2 & R1_8 & R1_9 & R1_11 & FR1 & CD1 & AG1 & G1).
    eapply (ZcC2EntA4.zc_evtF_of_mstepsF_mkR' psegs RNG _ _ FR (zw ZcC2EpiA.pcz_cwr) (zw v1) fc m M1
              (seg_rom psegs) R1).
    { apply RF.rfull_mkR. }
    { exact MS1. }
    intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
      x31 ER1.
    subst R1.
    destruct (BK.getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 x28 x29 x30 x31)
      as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19 & g20
          & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
    destruct (BK.getr_mkR (zw ZcC2EpiA.pcz_cwr) (zw SPw) gp tp t0 t1 t2 (zw dlc) (zw (dlc / 2 ^ 3 + 2147450880))
                a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      as (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & h15 & h16 & h17 & h18 & h19 & h20
          & h21 & h22 & h23 & h24 & h25 & h26 & h27 & h28 & h29 & h30 & h31).
    rewrite g1 in R1_1. rewrite g2 in R1_2. rewrite g8 in R1_8. rewrite g9 in R1_9. rewrite g11 in R1_11.
    pose proof (FR1 3%bv eq_refl) as X3. rewrite g3, h3 in X3.
    pose proof (FR1 4%bv eq_refl) as X4. rewrite g4, h4 in X4.
    pose proof (FR1 5%bv eq_refl) as X5. rewrite g5, h5 in X5.
    pose proof (FR1 6%bv eq_refl) as X6. rewrite g6, h6 in X6.
    pose proof (FR1 7%bv eq_refl) as X7. rewrite g7, h7 in X7.
    pose proof (FR1 10%bv eq_refl) as X10. rewrite g10, h10 in X10.
    pose proof (FR1 12%bv eq_refl) as X12. rewrite g12, h12 in X12.
    pose proof (FR1 13%bv eq_refl) as X13. rewrite g13, h13 in X13.
    pose proof (FR1 14%bv eq_refl) as X14. rewrite g14, h14 in X14.
    pose proof (FR1 15%bv eq_refl) as X15. rewrite g15, h15 in X15.
    pose proof (FR1 16%bv eq_refl) as X16. rewrite g16, h16 in X16.
    pose proof (FR1 17%bv eq_refl) as X17. rewrite g17, h17 in X17.
    pose proof (FR1 18%bv eq_refl) as X18. rewrite g18, h18 in X18.
    pose proof (FR1 19%bv eq_refl) as X19. rewrite g19, h19 in X19.
    pose proof (FR1 20%bv eq_refl) as X20. rewrite g20, h20 in X20.
    pose proof (FR1 21%bv eq_refl) as X21. rewrite g21, h21 in X21.
    pose proof (FR1 22%bv eq_refl) as X22. rewrite g22, h22 in X22.
    pose proof (FR1 23%bv eq_refl) as X23. rewrite g23, h23 in X23.
    pose proof (FR1 24%bv eq_refl) as X24. rewrite g24, h24 in X24.
    pose proof (FR1 25%bv eq_refl) as X25. rewrite g25, h25 in X25.
    pose proof (FR1 26%bv eq_refl) as X26. rewrite g26, h26 in X26.
    pose proof (FR1 27%bv eq_refl) as X27. rewrite g27, h27 in X27.
    pose proof (FR1 28%bv eq_refl) as X28. rewrite g28, h28 in X28.
    pose proof (FR1 29%bv eq_refl) as X29. rewrite g29, h29 in X29.
    pose proof (FR1 30%bv eq_refl) as X30. rewrite g30, h30 in X30.
    pose proof (FR1 31%bv eq_refl) as X31. rewrite g31, h31 in X31.
    clear g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29
          g30 g31 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
          h28 h29 h30 h31 FR1 MS1.
    subst x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
          x30 x31.
    exact (K M1 _ CD1 AG1 G1).
  Qed.
End Wrap.

(* ===================================================================================================== *)
(** ** The inner statement                                                                               *)
(* ===================================================================================================== *)
Section Inner.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : AM.AMallocIface.
  Local Notation AHEAPa := (AM.AHEAP AI).
  Local Notation CI := (AM.aci AI).
  Variable RESV : list (Z * Z).

  (** ZcStmtA.zc_preA with its stack budget K (three places) *)
  Definition zc_preK (K : Z) (L : alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LB LBL : list ablk3)
      (FK : list ablock) (m : mem) (ra sp tp : word) (fc : bv 32) (lo : Z) (MALLOCS FREES : list Z) (vp : Z) : Prop :=
    AHEAPa L RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) m
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m d
    /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d < 2^32 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_TICKS_A < 2^31
    /\ Forall (fun b => 0 <= b < 256) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.uar_on OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) 2
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m /\ (exists errv, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 errv])
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (bv_unsigned sp) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo /\ lo + K <= bv_unsigned sp
    /\ bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L /\ bv_unsigned sp mod 16 = 0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (bv_unsigned sp) K /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (bv_unsigned sp) K
    /\ tp = wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A /\ bv_unsigned ra mod 2 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc
    /\ Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; r]
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L)) MALLOCS
    /\ In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L)
    /\ Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; r]
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L)) FREES
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vp [Z_to_bv 8 49]
    /\ (exists vk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of vp) [Z_to_bv 8 vk] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.addr_ok vp vk /\ 0 <= vk < 256)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L) - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of lo)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).

  Lemma zc_preK_A : forall L RNG d s LB LBL FK m ra sp tp fc lo MALLOCS FREES vp,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.zc_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo MALLOCS FREES vp
    <-> zc_preK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_STACK_A L RNG d s LB LBL FK m ra sp tp fc lo MALLOCS FREES vp.
  Proof. intros. reflexivity. Qed.

  (** ZcStmtA.zc_postA with its stack budget K (one place) *)
  Definition zc_postK (K : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout)
      (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
      (lo dst dcap dlc slc : Z) (rcv : Z) (out : list Z) (dlen' slen' : Z) (d' : DS) (s' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
      (RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (ms' : machine_state) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (junk' : list byte),
      ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc'
      /\ d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d') /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d' <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_TICKS_A
      /\ AHEAPa L RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s') (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m' d'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' /\ (exists errv', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 errv'])
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (bv_unsigned sp)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (bv_unsigned sp) K
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK)
              (bv_unsigned sp) a -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.zcXA dst dcap dlc slc a ->
            m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength out <= dcap /\ Forall (fun b => 0 <= b < 256) out
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' dst [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (length out) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes out); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (dcap - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength out)) junk']
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' dlc [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz dlen')]
      /\ (slc <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' slc [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz slen')])
      /\ -2^31 <= rcv < 2^31 /\ dlen' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength out /\ 0 <= slen' < 2^64.

  Lemma zc_postK_A : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m lo dst dcap dlc slc
      rcv out dlen' slen' d' s' RNG' ms',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.zc_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m lo dst dcap dlc slc
      rcv out dlen' slen' d' s' RNG' ms'
    <-> zc_postK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_STACK_A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m lo dst
          dcap dlc slc rcv out dlen' slen' d' s' RNG' ms'.
  Proof. intros. reflexivity. Qed.

  (** the compress side's buffers at compress2_z's entry: ZcStmtA.zc_cbufsA but for the length cell, which is the
      wrapper's frame word AT sp (its last conjunct, r4's fake-frame placement, becomes [dlc = sp]); the cell's slice
      facts are the ones the walks read (zero shadow, application memory, footprint, the shadow byte's footprint) *)
  Definition zc_cbufsZ (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (LB : list ablk3) (FK : list ablock) (sp : word)
      (dst dlc src dlen : Z) (inb : list Z) (junk : list byte) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m src (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes inb) /\ Forall (fun b => 0 <= b < 256) inb /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb < 2^31 /\ 0 < src
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m dst [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat dlen) junk] /\ 0 <= dlen < 2^31 /\ 0 < dst
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m dlc [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz dlen)] /\ dlc mod 8 = 0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.zc_clientA AI LB FK (bv_unsigned sp) (src - 1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb + 1)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.zc_clientA AI LB FK (bv_unsigned sp) (dst - 1) (dlen + 1)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.zc_clientA AI LB FK (bv_unsigned sp) dlc 8
    /\ (src + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb <= dst - 1 \/ dst + dlen <= src - 1) /\ (dlc + 8 <= dst \/ dst + dlen <= dlc)
    /\ (dlc + 8 <= src \/ src + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb <= dlc)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= src - 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= dst - 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= dlc
    /\ src + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb <= 2^47 /\ dst + dlen <= 2^47 /\ dlc + 8 <= 2^47
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m src (Z.max 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m dst (Z.max 1 dlen)
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m dlc 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng dlc 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG dlc 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (dlc / 2 ^ 3 + 2147450880) 1)
    /\ (exists p A n, In (p, A, n) LB /\ A <= src - 1 /\ src + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb <= A + n)
    /\ (exists p A n, In (p, A, n) LB /\ A <= dst - 1 /\ dst + dlen <= A + n)
    /\ dlc = bv_unsigned sp.

  (** compress2_z(dest = dst, destLen = dlc, source = src, sourceLen = |inb|, level), entered by a wrapper: the
      statement ZcC2MainA proves *)
  Definition compress2z_stmtA : Prop :=
    forall (L : alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo dst dlc src dlen level : Z) (inb : list Z) (junk : list byte),
      zc_preK ZC_STACK_Z L RNG d s LB LBL FK m ra sp tp fc lo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_DMALLOCS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_FREE_RAS
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_C ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.trees_tab_shz m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.dcfg_okA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m ->
      zc_cbufsZ RNG m LB FK sp dst dlc src dlen inb junk -> -1 <= level <= 9 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (fun hk => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compress2_m hk dlen inb level) d) s
        (fun r s' RNG' ms' => let '(res, d') := r in let '(rcv, out, dlen') := res in
           zc_postK ZC_STACK_Z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m lo dst dlen dlc 0
             rcv out dlen' 0 d' s' RNG' ms')
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz dlc) (wz src) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb)) (wz level) a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA1.pcz_c2) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
End Inner.

(* ===================================================================================================== *)
(** ** Kit                                                                                               *)
(* ===================================================================================================== *)
Lemma bvu64 : forall w : word, 0 <= bv_unsigned w < 2 ^ 64.
Proof.
  intros w. pose proof (bv_unsigned_in_range 64 w) as R. unfold bv_modulus in R.
  change (2 ^ Z.of_N 64) with (2 ^ 64) in R. exact R.
Qed.

(** image cells across a run whose writes lie above the image (ZcC2MainA's) *)
Lemma img_cells_agreeW : forall (m m' : mem) W A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out W m m' ->
  (forall A n, 0 <= A -> A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges W A n) ->
  0 <= A -> A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' A cs.
Proof.
  intros m m' W A cs H AG IMG HA0 HAn. eapply (ShadowKitA.rw_cells_agree psegs _ m m'); [exact H| exact AG|].
  intros x Hx. apply (IMG A (Z.of_nat (Cells.cells_size cs)) HA0 HAn). lia.
Qed.

Lemma aef_cells_agreeW : forall (m m' : mem) (d : DS) W, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out W m m' -> (forall A n, 0 <= A -> A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges W A n) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m' d.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZcC2WrapA ()) [] "#&wUp%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1g002;Q10Q11Q!sG%9O1S1:O1pB1!t7$;Q1;g002]g003nS1<g005:S1=g006@S1>O3g007Hg008SS1?Q1=Q1>g009eS1@g00;5S1Ag00<JS1Bf3f1O7g00=]f1f4f3!sd$>jS1CQ1Cg00?HS1Dg00?dS1Ef1O2S1FQ!s8$@BS1Gf2f1O2g00@_S1HQ!um4Q!v#7A=S1IQ1I!s7$IQ!s2,2!s8'!vE$!v8%J!s1'!s$AS1K!tV$Abf6f3f2O3!vO%!s+%i201npB1120i211A!s1$1g00C2S1Lg00CMS1Mg00CgS1Ng00DMS1Og00E3S1PO3S1Qg00EYS1Ri221x!sf$2S1Sg00F6S1TQ1SQ!s+&SO2S1UO2Q!sZ$FQQ1NQ1O!s+$Np-0f0Q1Rg00FmQ1Ri231cn0112300030!s#$i241epB0124g00GIQ1Pf0O6!s]%GeQ1Rf0O2i251HpB2125!sR$2S1VQ1L!tQ$UQ!s2,S!s2$VO4O4O4!tr$DQ1GQ1AQ1HQ1JO1S1WO2Q1KO2S1X!sG-BQ!x?97!w?3Y!se+Z!se'EQ1AO2S1[!s4'BO2S1\O2S1]O2S1^O2S1_dQ1_Q1Tg00HDS1`Q1@f7Q!zZ$IOS1ag00IoS1bg00K9g00LCS1cQ19!tf$3O1O2!|>$LiS1dQ1bO1O3S1e!u[&!st'!u`+!}%$fO2S1gQ1aQ!s}$MIS1hQ1cQ18g00NSS1iQ1<!|@%f5O4O2O1!sS%Q!sN-OeS1j!sN6!tS'O3!tR;6O1S1kO2S1l!tR+Q7S1m!t&+RAS1ng00SNS1og00T`S1pg00V7S1q!tB11O2!tF24g00WES1rg00W_S1sQ1:O1S1tQ1t!t_$Mg00X?S1ug00X^S1vQ1:f0O2S1wg00Y>S1xg00YUS1yQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg00Z4O1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$>S1zQ1vQ1oQ1pQ!%a3-6O4O1S1{O2O2O3!%bE%8Q1B!%b2'ZSS1|Q1zg00[]S1}Q1:g00\:S1~Q1CQ1:Q1cQ19O1S20Q1{O4f0O3O2!%b%-O2i264restpB0126!t;$2Q!%mf&Q1@Q1AQ1Bf7f6O7f!tU'9!s<$!%e[/:Q!%eH&!%ds'Q!%e>-8!%e>7Q!%e9-8!%e9@:Q!%d~&Q!%dy&Q1n!vX68!%de8Q1rQ!%dS,Q1uQ1wQ1xQ!wH;9!wH$21!wH0;!wH+Q!wC$Q!w>$Q!w9+20Q21!w19!w%1T!sw,!vW@9!vWE9!vWA;!vW<2!vEg:!vE%2!vE0<!vEF2!vEC!zF6;f:O7f0!t4&=!vZB;!vZE;!vZA>!z3K<!z3j=!vl%3!vl0?!vlF3!vlET!su,!y#;3!u9f>!u9%4!u90@!u9F4!u9A!x}6?f>!x}-A!wsK?!wsjA!u`%5!u`0C!u`F5!u`C!tWRB!tW%6!tW0D!tWF6!tW?!w76CfB!w7%!tiLD!ti%7!ti0F!tiF7!ti9!tF-vQ1:f1O2!tM?E!tM%8!tM0G!tMF8O4f1!tM3!v06GfF!v0%!tb-3!tbAG!z=+!t_'J!t_E!sj2H!sj$4f4!tq3g00\VS29fKfJfH!#=?$fAfFfEg00^;S2:!ty05O2S2;!t|?I!t|%S2<O2S2=O3!sf$Cg00^bS2>Q2;O1S2?g00_BS2@Q1Eg00__S2AQ1YQ2>Q2<O1S2B!ug%S2Cg00`<S2D!tS$C!t\%O1Q2>!t#%O1!s?$ug00`a!s9%Q2>f1!sI$f0O1!tP&uf1f0O3g00a>!s1$2O3i271y!z{$7!&%e%2EQ2;Q!tm$aaS2F!st$?O2Q2=!tK$CQ!u%$Q2A!sj&2i281m!sd$8!s+$0S2G!u@$BO2g00b;S2H!tp%!u7'!&/k%baS2I!ug$!s%%Gg00cAS2J!vy$YQ!tK%1YO2S2KQ2<Q2B!s:&!v;$BO<f1O4S2LQ!vB$chS2M!wY9J!wY'NO1S2O!&&]%2>Q!s7%PO2S2QQ!sd&:f7O2S2RO1S2S!sQ-!s7$TO2S2Ug00dMS2V!v#%!w}&!tH8L!|]%WO2S2XO1S2!uD$ZO2S2[g00doS2\!&'s$eIS2]!sw$ZO2!x5'@!s7'S2^Q2Z!zz%TQ1DQ2ZQ1E!sO,^Q1EO3O2O2S2_!wi+!th?M!th%`O2S2aO1S2bO2S2cO2S2dQ1Cp-0!s%%!wJ$dg00eeS2eO1Q1sQ2eO1g00fQQ1Cf!vw$fg00foS2g!zO$g00gMS2hg00h1S2i!s;'h\S2jg00i;S2kQ2kg00i[S2lg00j;S2mQ!sQ&Q2jQ!sG$Q!sB%_S2n!sB7f3O6S2oQ!s`9Q!s[:4O6S2pQ!t=<kCS2q!sB;gS2r!z}%lRS2s!v<$EO2S2tg00m5S2ug00m\!s>$3O2S2vO4g00n?S2wO7S2x!td;5O6S2yO7O7O7S2zg00n_S2{Q2kO1Q2xO8g00oA!sa,lO2S2|g00ocf0f2Q2Fg010US2}g0115S2~!y4%!s6%Uf0f2O2Q2~O3dg012A!u0%f1O3O4S30i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!~P$<i2=4__p!s4%=i2>4__p!#;[$>i2?4__p3!s4$?!ym1Tf1Q1Tf!{:'1Ef0O2S31f!#B5$2S32Q1F!&9i'12<!s+$=!s+$>!s+$?f0Q1\Q1ZQ1XQ1AfJO5i2@7__arith!t{$@i2A2z5!s2$Ai2B2H!s2%Bi2C5cstr0!s5$Ci2D4cstr!s4$Di2E3H!sA&EQ2LQ2CQ2OQ2QQ2SQ2UQ2[Q2_Q!|:'!|4%Q!|//Q2fQ!{v&Q2h!z_9!zv:!z<8Q!z7&12`S33!~T$vQ!z@&WO2O3Q2u!s6'KO2S34O4Q2wO7Q2oO7S35Q!yd+!t->Q!t%3!&8d'!t-$!s{+O8Q2|Q3!v>%9!y:%!y1%!y%%!xy%!xW+!&;E$f0Q!&;]'f1O2S36!s?&1!t7,!sD$!xb5f0Q1^!xP%3!xE%!x?%!x9%!x0%!x$%!wy&!&=$'2>g013CS37Q1eO1!t2+eO:!#?5+!#TN%29fLfKfI!#M?AJ!#M?DJ!#M?4S38f>fGfFQ!#?;16O2S39!#?;%2NO2S3:!#>v&Q2>Q39O1S3;!#7~0P!#>_%3<Q!#>Z>2EQ39Q3;!#<%%3;O2Q3:Q!#=:%PO2Q!#=56Q!#=00Q!#='+KQ2NQ2P!#<x&P!#<x%2O4S3=Q3<Q!#<s:KO4O1S3>O2S3?O1S3@!#<K+!s7%AO2S3B!#<v+8O2S3CO1S3D!sQ-!s7$EO2S3FQ!#<q%cO2S3GQ2\Q1TQ!#<4%c!#;c+dQ2c!#<%-c!#<%/d!#<%+3H!#<%GN!u@%IO2S3JO!{-$!}#$L!#;~4!~pTz!}\I2t!}D$!}b2f!y#%M!}ZQB012>!#7E532!&E>&!}V$fO2S3N!}Q7!#75=KO5!}cH!yQ%3@Q3BQ3DQ3FQ3GQ3HQ!vr'!vlY!#5JP3M!#5J,5O1S3OO2S3P!#5P^!#57&Q3NQ3O!#53DK!#53Pg!{x$7Q38!#5-7KQ1gQ38!#5-$MfLfJ!#UH;3>!#U62S3Qf;fHfG!#4\+2R!#4R%3?O2S3R!#4R+T!|G03A!#4J&S!#4JB2R!sc$!#3S$TO2Q3R!#4J%3A!#4JU3?Q3A!#5A&A!#4J%3O4S3TQ3SQ2MQ2XO1S3U!#3W&YO2S3V!#3z+9O2S3WO1S3X!#3z,W!~D%Y!#3w%!~M%Z!#3w/3K!#3Y'3LQ3K!#3w,3K!#3w-3L!#3w,[!#3wGO!#R_%!tS$\O2S3]!#3q~!#3qFk!xN%^!#3qwkO2S3_!#3qQL!#3qJ!xx$3UQ3VQ3XQ3YQ3ZQ3[Q!vr'Q!#3q~!#3q&^Q!#3^j_!#3^GL!#3^Pl!#3^&Q!#3^7LQ1lQ3Q!#3^$NfMfK!#[gEWO4f8!#Yt0S3`f3fIfH!#3i+3C!#A=&XO2S3a!#3i'3EQ2^O3S3b!#@}C!sS%!~b%EO2Q3a!#@}&Y!#@}VXQ2!#W3&2Y!#3Y%4O4S3cQ3bQ2MQ2aO1S3d!#36&bO2S3e!#3Y+:O2S3fO1S3g!#3Y,f!~+%h!#3Y&!~5$i!#3Y0\!#3;+]Q3\!#3Y-\!#3Y/]!#3Y,j!#3YGP!#3Y+O2S3k!#3Ve!#L;9!#TM<!#T2:Q2yQ2x!#Ri$Q!#Ra-!#3j_!#P|-f3Q3!#b0$!#PoH[!#3m&BfM!#3mJ!y4$3dQ3eQ3gQ3hQ3iQ3jQ!w1-!w-~!w-0!#OUNY!#OP3S3lQ2p!wR03l!wRP!wI3Q!#Os'!&ck&f!wQ&!#Or&Y!#5$;!w`%f0Q1]!wW+4!wWH!#51%B!#51&`!#517MQ1BQ3`O4Q1L!s9&N!#}T4N!#P-AM!#P-DM!#vG6S3m!t30!#s}:`!#C32O4S3n!#om>3J!#j],O!#7UD3I!#oP>S3oO2S3pO2S3qO2f3Q1LQ3mQ3qf2!s1$nQ3pf1g014QQ1tQ3of9!vo$!#82$W!#82&a!tc-N!#9:E`O4f9!tc3f5f0!&kO$O4O4i2F2B!y$%Fi2G2B!#;?$Gi2H2B2!s2$Hi2I2B1!s2$Ii2J2A4!uM$Ji2K2Hr!s2$K!#iU$n2111!&mW$12!s/&!sF$!&m5$6!sL'0!sL-122!sL+i2L2A!#^:$L!sR7!sx/i2M2A!w#%M!tLCi2N2A!#_V$N!s~=i2O3EP!{s%Oi2P3IMG!sZ$Pi2Q2A!s2%Qi2R3AEF!s3$Ri2S1W!s1$Si2T1d!s1$Ti2U2m'!s2$U!s+$8o").
Qed.

(** writability carried address by address (ZcC2MainA's) *)
Lemma wr_at_pwW : forall (m m' : mem) A n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A n ->
  (forall x : word, A <= bv_unsigned x < A + n -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m x <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' A n.
Proof.
  intros m m' A n (H0 & H1 & H) K. split; [exact H0|]. split; [exact H1|].
  intros i Hi. apply K; [rewrite Mem.wa_unsigned by lia; lia| exact (H i Hi)].
Qed.

(** an 8-byte cell from its writability and a value read (ZcC2MainA's) *)
Lemma rw8_of_wrW : forall (m : mem) a v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m a 8 v ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 v)].
Proof.
  intros m a v W C. pose proof W as (W0 & W1 & _). split; [| exact W].
  apply CellBridge.cell_ro_cells_C8; [exact C | exact W0 | lia].
Qed.

(** a range's slice facts across a change that keeps its shadow bytes and grows the memory *)
Lemma slice_okA_frame : forall RNG (m m' : mem) A k W, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m A k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out W m m' ->
  (forall x : word, m x <> None -> m' x <> None) ->
  (forall P n, A <= P -> P + n <= A + k -> 0 < n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges W (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m' A k.
Proof.
  intros RNG m m' A k W SL AG G DJ P n H1 H2 H3.
  destruct (SL P n H1 H2 H3) as (S & (W1 & W2 & RLO & RHI & R1 & R2 & R3 & R4 & SW) & RR & WS).
  pose proof W1 as W1'. unfold amem_rng, SHB, HIGHMEM_LO in W1'.
  split; [| split; [| split]].
  - exact (ShadowE1.shz_agree psegs W m m' P n ltac:(lia) H3 AG (DJ P n H1 H2 H3) S).
  - split; [exact W1|]. split; [exact W2|]. exists RLO, RHI. do 4 (split; [assumption|]).
    exact (IbRt6a.shw_grow m m' _ _ G SW).
  - exact RR.
  - exact WS.
Qed.

(** a stack range whose bytes a run keeps and whose writability it grows *)
Lemma stk_keep_grow : forall (m m' : mem) lo hi, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo hi -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo -> hi <= 2 ^ 64 ->
  (forall a, lo <= a < hi -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
                              /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo hi.
Proof.
  intros m m' lo hi (H0 & H1 & H) Hlo Hhi K. split; [lia|]. split; [lia|]. intros a Ha.
  destruct (H a ltac:(lia)) as (W & b & B). destruct (K a Ha) as (E & G).
  split; [exact (G W)|].
  rewrite ref_mrd_overlay in B by (rewrite Mem.wa_unsigned by lia; lia).
  exists b. rewrite ref_mrd_overlay by (rewrite Mem.wa_unsigned by lia; lia). rewrite E. exact B.
Qed.

(** what the calls may write, at addresses above the image: the destination and the length cell only *)
Lemma zcXA_out : forall dst dcap dlc a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= a -> ~ (dst <= a < dst + dcap) -> ~ (dlc <= a < dlc + 8) ->
  ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.zcXA dst dcap dlc 0 a.
Proof.
  intros dst dcap dlc a Ha H1 H2 X. unfold ZcStmtA.zcXA, A_hookStmt.hook_XA in X.
  assert (E : PAEF_BLOCK + 12 <= AddrAU.img_hi /\ AddrAU.d_fa_n + 4 <= AddrAU.img_hi /\ RERRNO_A + 4 <= AddrAU.img_hi)
    by (vm_compute; repeat split; discriminate).
  destruct X as [X|[X|[(X0 & _)|[[X|X]|X]]]]; [lia | lia | exact (X0 eq_refl) | lia | lia | lia].
Qed.

(** a machine continuation after an implMDA (A_fr_V0A.implMDA_post_evtV's form) *)
Lemma implMDA_post_evtW : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} {A} RNG (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA A) s
    (Q Q' : A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop) ms,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG c s Q' ms ->
  (forall a s' RNG' ms', Q' a s' RNG' ms' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG' (Q a s' RNG') ms') ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG c s Q ms.
Proof.
  intros rc A RNG c s Q Q' ms H HQ. unfold ImplA.implMDA in *.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.SysStepF.implF_epost_evtF; [exact H|].
  intros [a s'] RNG' ms' Hp. cbn in *. apply HQ. exact Hp.
Qed.

(** a client address below sp lies below the stack: the image's client ranges, a block, or a shadow byte *)
Lemma client_below_sp {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall (AI : AM.AMallocIface) L RNG st LBk (m : mem) SP lo a,
  AM.AHEAP AI L RNG st LBk m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo ->
  AM.aclient_addr (AM.aci AI) LBk SP a -> a < SP -> a < lo.
Proof.
  intros AI L RNG st LBk m SP lo a AH ATL HHI HC Ha.
  pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
  destruct HC as [H|[(iv & Hiv & H1 & H2)|[(b & Hb & H1 & H2)|(a' & Ha' & ->)]]].
  - lia.
  - pose proof (AM.AI_aci_img AI iv Hiv). unfold AB.AIMG_HI in *. lia.
  - pose proof (AM.AI_block_bounds AI _ _ _ _ _ b AH Hb) as (_ & _ & B3). lia.
  - assert (A47 : 0 <= a' < 2 ^ 47).
    { destruct Ha' as [X|[(iv & Hiv & X1 & X2)|(c & A & n & Hin & X)]].
      - split; [lia | exact (proj2 X)].
      - pose proof (AM.AI_aci_img AI iv Hiv). pose proof (AM.AI_aci_lo AI iv Hiv). unfold AB.AIMG_HI in *. lia.
      - pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH Hin) as (B1 & B2 & B3). cbn in B1, B2, B3.
        unfold AB.AIMG_HI in B1. lia. }
    unfold AsanEmbed.shad, AsanEmbed.ASHOFF, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia.
Qed.

(* ===================================================================================================== *)
(** ** compress2_stmtA from the inner statement                                                          *)
(* ===================================================================================================== *)
Section Gen.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : AM.AMallocIface.
  Local Notation AHEAPa := (AM.AHEAP AI).
  Local Notation CI := (AM.aci AI).
  Variable RESV : list (Z * Z).
  (** the wrapper: its entry, the return address of its call, what it puts in a4 *)
  Variables (pcw pcwr : Z) (A4 : word -> word).
  Hypothesis RETW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcwr) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcwr.
  Hypothesis EVENW : bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcwr) mod 2 = 0.
  Hypothesis PRO : wrap_pro pcw pcwr A4.
  Hypothesis EPI : wrap_epi pcwr.

  (** compress2_stmtA's form at the wrapper's entry, a4 any word the wrapper turns into the level *)
  Theorem wrap_of_z : compress2z_stmtA AI RESV ->
    forall (L : alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo dst dlc src dlen level : Z) (inb : list Z) (junk : list byte),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.zc_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_DMALLOCS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_FREE_RAS
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_C ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.trees_tab_shz m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.dcfg_okA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.zc_cbufsA AI RNG m LB FK sp dst dlc src dlen inb junk -> -1 <= level <= 9 -> A4 a4 = wz level ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (fun hk => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compress2_m hk dlen inb level) d) s
        (fun r s' RNG' ms' => let '(res, d') := r in let '(rcv, out, dlen') := res in
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.zc_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m lo dst dlen dlc 0
             rcv out dlen' 0 d' s' RNG' ms')
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz dlc) (wz src) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb)) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz pcw) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros INNER.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
      lo dst dlc src dlen level inb junk PRE TT DC CK BUF LV A4E.
    destruct PRE as (AH & ARS & HCI & LBR & AEF & DS32 & DAN & DAT & DCF & IDS & RFK & UAR & SMF & MI & RT & ERR & STK
                     & ATL & HHI & LOSP & SPT & SP16 & SZ & SW & TP & RA2 & FRM & MAL & MAL0 & FRE & VB & VS & RLO & RLS
                     & RIM & RIS).
    destruct BUF as (INB & INBB & INL & SRC0 & DSTC & DL & DST0 & DLC & D8 & CSRC & CDST & CDLC & AP1 & AP2 & AP3
                     & SRCI & DSTI & DLCI & SRC47 & DST47 & DLC47 & SLS & SLD & SLC & HBS & HBD & HBC).
    set (LBk := map to_ablock (LB ++ LBL) ++ FK) in *.
    set (SP := bv_unsigned sp) in *.
    pose proof (bvu64 sp) as SPb. fold SP in SPb.
    pose proof (AM.AI_layout AI _ _ _ _ _ AH) as (Ly1 & Ly2 & Ly3 & Ly4 & _ & _ & AF1 & AF2).
    pose proof (AM.AI_zone AI _ _ _ _ _ AH) as (_ & ZF).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    let v := eval vm_compute in AddrAU.img_hi in assert (Eih : AddrAU.img_hi = v) by reflexivity.
    pose proof HHI as HHI'. unfold HIGHMEM_LO in HHI'. pose proof LOSP as LOSP'. unfold ZcStmtA.ZC_STACK_A in LOSP'.
    unfold AB.AIMG_HI in AF1.
    pose proof (ZIface.zlength_nonneg inb) as ZIN.
    (* *destLen in a fake frame of FK: inside the fake region, below the stack *)
    destruct HBC as (fc0 & FA0 & fk0 & HFK & HF1 & HF2).
    assert (HFKb : In (AB.mkABlock (AB.ABFake fc0) FA0 fk0) LBk) by (apply in_or_app; right; exact HFK).
    pose proof (ZF fc0 FA0 fk0 HFKb) as (ZF1 & ZF2 & _).
    assert (DLO : dlc + 8 <= lo) by lia.
    (* the two buffers in heap blocks, below ATOP *)
    assert (SRCB : src + zlength inb <= ATOP).
    { destruct HBS as (p & A & n & Hin & H1 & H2).
      assert (Hb : In (to_ablock (p, A, n)) LBk)
        by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hin).
      pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH Hb) as (B1 & B2 & B3). cbn in B1, B2, B3. lia. }
    assert (DSTB : dst + dlen <= ATOP).
    { destruct HBD as (p & A & n & Hin & H1 & H2).
      assert (Hb : In (to_ablock (p, A, n)) LBk)
        by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hin).
      pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH Hb) as (B1 & B2 & B3). cbn in B1, B2, B3. lia. }
    (* *destLen's slice facts *)
    pose proof (SLC dlc 8 ltac:(lia) ltac:(lia) ltac:(lia)) as (DSZ & DWIN & DRNG & DWSR).
    assert (DD : 0 <= dlc / 2 ^ 3 /\ dlc / 2 ^ 3 + 1 <= 2 ^ 44) by (Z.div_mod_to_equations; lia).
    assert (ESD : shadow_of dlc = dlc / 2 ^ 3 + 2147450880) by apply ShadowSym.shadow_of_div.
    assert (SD0 : m (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0)).
    { destruct DSZ as (r & Hr & U). unfold shz_bytes in U.
      replace (nshz dlc 8) with 1%nat in U
        by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      cbn [Nat.pred repeat app] in U.
      assert (R0 : r = 0) by (unfold shz_last_ok in Hr; Z.div_mod_to_equations; lia). subst r.
      destruct U as (_ & _ & U). specialize (U 0%nat ltac:(cbn; lia)). cbn [nth_error] in U.
      rewrite Z.add_0_r, ESD in U. rewrite ref_mrd_overlay in U by (rewrite Mem.wa_unsigned by lia; lia).
      exact U. }
    assert (RDS : rng RNG (dlc / 2 ^ 3 + 2147450880) 1).
    { unfold CalleeF6a.win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF in DWSR.
      rewrite !Z.shiftr_div_pow2 in DWSR by lia. change (2 ^ 3) with 8 in *.
      eapply rng_sub; [exact DWSR | Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia]. }
    assert (DMAP : forall x : word, dlc <= bv_unsigned x < dlc + 8 -> m x <> None).
    { destruct DLC as (_ & W). cbn [Cells.cells_size Cells.csize] in W.
      exact (ZdDeflRepA.mapped_of_wr_atA m dlc 8 W ltac:(right; lia)). }
    (* ================= the prologue ================= *)
    match goal with |- implMDA ?R ?C ?S ?Q ?MS0 =>
      refine (ZcLiftA.implMDA_evtF R C S Q (fun ms => implMDA R C S Q ms) MS0 _ (fun ms' H => H)) end.
    refine (PRO _ RNG m FR fc ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz src) (wz (zlength inb)) a4
              a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dlc dlen MI RT STK HHI ltac:(lia) ltac:(lia) SP16
              ltac:(eapply rng_sub; [exact RLO | lia | lia]) RIM DLCI DLO D8 ltac:(lia) DLC SLC _).
    intros m1 x15 MI1 RTC1 C32 C24 C16 C8 AG1 G1.
    apply evtF_done. rewrite A4E.
    assert (AGW : agree_out [(SP - 32, 32)] m m1).
    { intros x Hx. apply AG1. intros Hin. apply Hx. cbn [in_franges]. left. lia. }
    assert (IMGK : forall A n, 0 <= A -> A + n <= AddrAU.img_hi -> disj_franges [(SP - 32, 32)] A n).
    { intros A n HA0 HAn x Hx Hin. cbn [in_franges] in Hin. lia. }
    assert (IOT : ZcC2KeepA.img_sh_out [(SP - 32, 32)]).
    { intros x Hx Hin. cbn [in_franges] in Hin. unfold shadow_of, SHB in Hx. rewrite Z.shiftr_div_pow2 in Hx by lia.
      change (2 ^ 3) with 8 in Hx. Z.div_mod_to_equations. lia. }
    (* a shadow range of an address of [lo, 2^47) is apart from the wrapper's frame *)
    assert (SHO : forall P n, 0 <= P -> P + n <= 2 ^ 47 -> 0 < n -> disj_franges [(SP - 32, 32)] (shadow_of P) (Z.of_nat (nshz P n))).
    { intros P n HP0 HPn Hn x Hx Hin. cbn [in_franges] in Hin. unfold nshz, shadow_of, SHB in Hx.
      rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
      rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    assert (USP : bv_unsigned (zw (SP - 32)) = SP - 32) by (apply u_zw_small; lia).
    (* ---- the heap and the image across the prologue ---- *)
    assert (HA1 : AHEAPa L RNG (psa_m s) LBk m1).
    { eapply (AM.AI_frame AI L RNG (psa_m s) _ m m1 [(SP - 32, SP)] AH).
      - intros x Hx. cbn [outside] in Hx. apply AG1. lia.
      - exact (ShadowKitA.wmono_grow _ m m1 G1).
      - constructor; [| constructor]. cbn [fst snd]. left. left. split; lia. }
    pose proof (ZcC2KeepA.trees_tab_agreeA _ m m1 AGW IOT TT) as TT1.
    pose proof (ZcC2KeepA.ck_tabs_agreeA _ m m1 AGW IOT CK) as CK1.
    assert (DC1 : DeflPremA.dcfg_okA m1).
    { pose proof DC as (_ & DCS). split; [exact (AM.AI_relro AI _ _ _ _ _ HA1)|].
      eapply (ZcC2KeepA.img_shz0_agree _ m m1); [exact AGW| exact IOT| vm_compute; discriminate| reflexivity
                                                | vm_compute; discriminate| exact DCS]. }
    (* ---- the inner pre ---- *)
    assert (PREK : zc_preK AI RESV ZC_STACK_Z L RNG d s LB LBL FK m1 (zw pcwr) (zw (SP - 32)) tp fc lo
                     ZcStmtA.ZC_DMALLOCS A_d2wStmt.D2W_FREE_RAS ZcStmtA.ZC_VER_C).
    { unfold zc_preK. rewrite !USP. fold LBk.
      pose proof RTC1 as (_ & UAR1 & _).
      split; [exact HA1|]. split; [exact ARS|]. split; [exact HCI|]. split; [exact LBR|].
      split; [exact (aef_cells_agreeW m m1 d _ AEF AGW IMGK)|].
      split; [exact DS32|]. split; [exact DAN|]. split; [exact DAT|]. split; [exact DCF|]. split; [exact IDS|].
      split; [exact RFK|]. split; [exact UAR1|]. split; [exact SMF|]. split; [exact MI1|]. split; [exact RTC1|].
      split.
      { destruct ERR as (errv & HE). exists errv.
        apply (img_cells_agreeW m m1 _ _ _ HE AGW IMGK); [vm_compute; discriminate | cbn; vm_compute; discriminate]. }
      split; [exact (ZcC2TopA0.stk_growZ m m1 lo SP (SP - 32) STK G1 ltac:(lia) ltac:(lia))|].
      split; [exact ATL|]. split; [exact HHI|]. split; [unfold ZC_STACK_Z, ZcStmtA.ZC_STACK_A; lia|].
      split; [lia|]. split; [Z.div_mod_to_equations; lia|].
      split.
      { unfold stk_shz0 in SZ |- *. unfold ZC_STACK_Z, ZcStmtA.ZC_STACK_A in *.
        assert (S0 : shz0 S6.s6a_segs m (SP - 32 - (65536 - 64)) (65536 - 64)).
        { exact (ShadowKitA.shz0_sub psegs m (SP - 65536) 65536 (SP - 32 - (65536 - 64)) (65536 - 64)
                   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ). }
        eapply (ShadowE1.shz0_agree S6.s6a_segs _ m m1); [exact AGW | | exact S0].
        apply SHO; lia. }
      split.
      { unfold ShadowWrA.stk_shw, ShadowWrA.shw in SW |- *. unfold ZC_STACK_Z, ZcStmtA.ZC_STACK_A in *.
        apply (wr_at_pwW m m1).
        - destruct SW as (W0 & W1 & W). unfold nshz, shadow_of, SHB in *.
          rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
          rewrite Z2Nat.id in * by (Z.div_mod_to_equations; lia).
          split; [dlia_l|]. split; [Z.div_mod_to_equations; lia|].
          intros i Hi. replace ((SP - 32 - (65536 - 64)) / 8 + 2147450880 + i)
            with ((SP - 65536) / 8 + 2147450880 + (i + 4)) by (Z.div_mod_to_equations; lia).
          apply W. Z.div_mod_to_equations; lia.
        - intros x Hx Hw. exact (ShadowKitA.wmono_grow _ m m1 G1 x Hw). }
      split; [exact TP|]. split; [exact EVENW|]. split; [exact FRM|].
      split; [exact MAL|]. split; [exact MAL0|]. split; [exact FRE|].
      assert (EVP : 0 <= ZcStmtA.ZC_VER_C /\ ZcStmtA.ZC_VER_C + 1 <= AddrAU.img_hi) by (vm_compute; split; discriminate).
      split.
      { eapply (ShadowKitA.bytes_at_agree psegs _ m m1); [exact VB| exact AGW|]. intros i Hi. cbn in Hi.
        apply (IMGK ZcStmtA.ZC_VER_C 1); lia. }
      split.
      { destruct VS as (vk & HU & Hk1 & Hk2). exists vk. split; [| split; assumption].
        eapply (ShadowKitA.bytes_at_agree psegs _ m m1); [exact HU| exact AGW|]. intros i Hi. cbn in Hi.
        replace i with 0%nat by lia. rewrite Z.add_0_r. intros Hin. cbn [in_franges] in Hin.
        unfold shadow_of, SHB in Hin. rewrite Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
        Z.div_mod_to_equations. lia. }
      split; [exact RLO|]. split; [exact RLS|]. split; [exact RIM|]. exact RIS. }
    (* ---- the inner buffers ---- *)
    assert (BUFZ : zc_cbufsZ AI RNG m1 LB FK (zw (SP - 32)) dst (SP - 32) src dlen inb junk).
    { unfold zc_cbufsZ. rewrite !USP.
      split.
      { eapply (ShadowKitA.bytes_at_agree psegs _ m m1); [exact INB| exact AGW|]. intros i Hi Hin.
        cbn [in_franges] in Hin. unfold Stdio.to_bytes in Hi. rewrite length_map in Hi. unfold zlength in *. lia. }
      split; [exact INBB|]. split; [exact INL|]. split; [exact SRC0|].
      split.
      { eapply (ShadowKitA.rw_cells_agree psegs _ m m1); [exact DSTC| exact AGW|]. intros x Hx Hin.
        cbn [in_franges] in Hin. cbn [Cells.cells_size Cells.csize] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by lia.
        lia. }
      split; [exact DL|]. split; [exact DST0|].
      split.
      { apply rw8_of_wrW; [| exact C32].
        pose proof (ZcC2TopA0.stk_growZ m m1 lo SP SP STK G1 ltac:(lia) ltac:(lia)) as (_ & _ & SK).
        split; [lia|]. split; [lia|]. intros i Hi. exact (proj1 (SK (SP - 32 + i) ltac:(lia))). }
      split; [Z.div_mod_to_equations; lia|].
      split; [intros x Hx; exact (ZcC2KeepA.aclient_addr_sp _ _ SP (SP - 32) x ltac:(lia) (CSRC x Hx))|].
      split; [intros x Hx; exact (ZcC2KeepA.aclient_addr_sp _ _ SP (SP - 32) x ltac:(lia) (CDST x Hx))|].
      split; [intros x Hx; left; lia|].
      split; [exact AP1|]. split; [right; lia|]. split; [right; lia|].
      split; [exact SRCI|]. split; [exact DSTI|]. split; [lia|].
      split; [exact SRC47|]. split; [exact DST47|]. split; [lia|].
      split; [apply (slice_okA_frame RNG m m1 _ _ _ SLS AGW G1); intros P n H1 H2 H3; apply SHO; lia|].
      split; [apply (slice_okA_frame RNG m m1 _ _ _ SLD AGW G1); intros P n H1 H2 H3; apply SHO; lia|].
      split.
      { split.
        - unfold stk_shz0 in SZ. unfold ZcStmtA.ZC_STACK_A in SZ.
          assert (S0 : shz0 S6.s6a_segs m (SP - 32) 8)
            by exact (ShadowKitA.shz0_sub psegs m (SP - 65536) 65536 (SP - 32) 8
                        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ).
          eapply (ShadowE1.shz0_agree S6.s6a_segs _ m m1); [exact AGW | | exact S0]. apply SHO; lia.
        - split; [unfold amem_rng; right; unfold HIGHMEM_LO; lia|].
          split; [eapply rng_sub; [exact RLO | lia | lia]|].
          eapply rng_sub; [exact RLS | |]; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia;
            change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
      split; [exact HBS|]. split; [exact HBD|]. reflexivity. }
    (* ================= the inner call ================= *)
    eapply (implMDA_post_evtW RNG _ s _
              (fun r s' RNG' ms' => let '(res, d') := r in let '(rcv, out, dlen') := res in
                 zc_postK AI ZC_STACK_Z (zw pcwr) (zw (SP - 32)) gp tp (zw dlc)
                   (zw (dlc / 2 ^ 3 + 2147450880)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m1 lo dst dlen
                   (SP - 32) 0 rcv out dlen' 0 d' s' RNG' ms')).
    { exact (INNER L RNG d s LB LBL FK m1 (zw pcwr) (zw (SP - 32)) gp tp t0 t1 t2 (zw dlc)
               (zw (dlc / 2 ^ 3 + 2147450880)) x15 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst
               (SP - 32) src dlen level inb junk PREK TT1 DC1 CK1 BUFZ LV). }
    intros [[[rcv out] dlen'] d'] s' RNG' ms' POST. cbv beta iota in POST.
    destruct POST as (FPK & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR'
                      & fc' & m2 & junk' & -> & FRM' & ED2 & TK2 & HA2 & SO2 & AEF2 & MI2 & RT2 & ERR2 & ST2 & SZ2
                      & PR2 & OL2 & OB2 & OUT2 & DLC2 & _ & RCV & DLE & _).
    rewrite RETW. rewrite !USP in ST2, SZ2, PR2.
    (* ---- what the inner call kept of the caller's addresses ---- *)
    assert (K2 : forall a, 0 <= a < 2 ^ 64 -> AM.aclient_addr CI LBk (SP - 32) a -> AddrAU.img_hi <= a ->
                 ~ (dst <= a < dst + dlen) -> ~ (SP - 32 <= a < SP - 32 + 8) ->
                 m2 (Mem.wa a) = m1 (Mem.wa a)
                 /\ (wview psegs m1 (Mem.wa a) <> None -> wview psegs m2 (Mem.wa a) <> None)).
    { intros a Ha HC Hi H1 H2. apply PR2; [exact Ha | exact HC | apply zcXA_out; assumption]. }
    assert (KW2 : forall x : word, SP - 24 <= bv_unsigned x < SP -> m2 x = m1 x).
    { intros x Hx. pose proof (bvu64 x) as Bx.
      destruct (K2 (bv_unsigned x) Bx ltac:(left; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (E & _).
      unfold Mem.wa in E. rewrite MState.Z_to_bv_bv_unsigned in E. exact E. }
    (* the destination's block, apart from the shadow band *)
    assert (DSH : forall a, SHB <= a < HIGHMEM_LO -> ~ (dst <= a < dst + dlen)).
    { destruct HBD as (p & A & n & Hin & H1 & H2).
      assert (Hb : In (to_ablock (p, A, n)) LBk)
        by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hin).
      pose proof (AM.AI_block AI _ _ _ _ _ p A n AH Hb) as (_ & (BK & _) & _).
      intros a Ha Hd. unfold AB.ablk, AB.AIMG_HI, AB.KLS, SHB, HIGHMEM_LO in *. lia. }
    pose proof DWIN as (DAM & _). unfold amem_rng, SHB, HIGHMEM_LO in DAM.
    (* *destLen's client facts at sp - 32 *)
    assert (DCL : forall a, dlc <= a < dlc + 8 -> AM.aclient_addr CI LBk (SP - 32) a).
    { intros a Ha. right. right. left. exists (AB.mkABlock (AB.ABFake fc0) FA0 fk0). split; [exact HFKb|]. cbn. dlia_l. }
    (* ---- the epilogue's premises ---- *)
    assert (C0' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m2 (SP - 32) 8 dlen') by exact (ZdDeflRepA.rw8_cellA m2 (SP - 32) dlen' DLC2).
    assert (C8' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m2 (SP - 32 + 8) 8 (bv_unsigned s1)).
    { replace (SP - 32 + 8) with (SP - 24) by ring.
      apply (ZcC2TopA1.cell_keep_pw m1 m2); [lia | cbn; lia | | exact C24]. intros x Hx. cbn in Hx. apply KW2. lia. }
    assert (C16' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m2 (SP - 32 + 16) 8 (bv_unsigned s0)).
    { replace (SP - 32 + 16) with (SP - 16) by ring.
      apply (ZcC2TopA1.cell_keep_pw m1 m2); [lia | cbn; lia | | exact C16]. intros x Hx. cbn in Hx. apply KW2. lia. }
    assert (C24' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m2 (SP - 32 + 24) 8 (bv_unsigned ra)).
    { replace (SP - 32 + 24) with (SP - 8) by ring.
      apply (ZcC2TopA1.cell_keep_pw m1 m2); [lia | cbn; lia | | exact C8]. intros x Hx. cbn in Hx. apply KW2. lia. }
    assert (CDS2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m2 (dlc / 2 ^ 3 + 2147450880) 1 0).
    { apply ZcC2TopA0.cell1_0_of_byte; [lia|].
      assert (EX : AsanEmbed.shad dlc = dlc / 2 ^ 3 + 2147450880).
      { unfold AsanEmbed.shad, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. lia. }
      destruct (K2 (dlc / 2 ^ 3 + 2147450880) ltac:(lia)
                  ltac:(right; right; right; exists dlc; split; [right; right; exists fc0, FA0, fk0; split;
                                                                [exact HFKb| lia] | symmetry; exact EX])
                  ltac:(lia) ltac:(apply DSH; unfold SHB, HIGHMEM_LO; lia) ltac:(lia)) as (E & _).
      unfold Mem.wa in E. rewrite E.
      assert (E1 : m1 (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) = m (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880))).
      { apply AG1. change (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) with (zw (dlc / 2 ^ 3 + 2147450880)).
        rewrite u_zw_small by lia. lia. }
      rewrite E1. exact SD0. }
    assert (WD2 : forall x : word, dlc <= bv_unsigned x < dlc + 8 -> m2 x <> None).
    { intros x Hx. pose proof (bvu64 x) as Bx.
      destruct (K2 (bv_unsigned x) Bx (DCL _ Hx) ltac:(dlia_l) ltac:(dlia_l) ltac:(dlia_l)) as (E & _).
      unfold Mem.wa in E. rewrite MState.Z_to_bv_bv_unsigned in E. rewrite E, AG1 by lia. exact (DMAP x Hx). }
    assert (RS' : rng RNG' (SP - 32) 32)
      by (apply (ZcC2KeepA.rng_fpk_atop L RNG RNG' (SP - 32) 32 FPK ltac:(lia)); eapply rng_sub; [exact RLO | lia | lia]).
    assert (ZD : AFpZone.zapart L dlc 8).
    { apply (AFpZone.zapart_sub L (AB.al_fake L) 11571200); [| dlia_l | dlia_l].
      apply AFpZone.zapart_sclr. exact (AM.AI_fakez AI _ _ _ _ _ AH). }
    assert (RD' : rng RNG' dlc 8) by exact (AFpZone.rng_fpk L RNG RNG' dlc 8 FPK DRNG ZD).
    assert (RDS' : rng RNG' (dlc / 2 ^ 3 + 2147450880) 1).
    { apply (ZcC2KeepA.rng_fpk_fake L RNG RNG' _ 1 FPK); [| | exact RDS];
        unfold AsanEmbed.shad, AsanEmbed.ASHOFF; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia. }
    assert (DLN' : 0 <= dlen' < 2 ^ 64) by (pose proof (ZIface.zlength_nonneg out); dlia_l).
    (* ================= the epilogue ================= *)
    refine (EPI _ RNG' m2 FR' fc' gp tp t0' t1' t2' (wz rcv) a1' a2' a3' a4' a5' a6' a7'
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' (SP - 32) dlc dlen' (bv_unsigned ra) (bv_unsigned s0)
              (bv_unsigned s1) ltac:(dlia_l) ltac:(dlia_l) ltac:(Z.div_mod_to_equations; dlia_l) DLCI ltac:(dlia_l) D8
              ltac:(right; dlia_l) DLN' (bvu64 ra) RA2 (bvu64 s0) (bvu64 s1) CDS2 C0' C8' C16' C24' WD2 RS' RD' RDS' _).
    intros m3 a1'' CD3 AG3 G3.
    apply evtF_done. cbv beta iota. unfold ZcStmtA.zc_postA.
    split; [exact FPK|].
    exists t0', t1', t2', a1'', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m3, junk'.
    split.
    { replace (SP - 32 + 32) with SP by ring. unfold SP. rewrite !zw_u.
      assert (RP : ret_pc ra = ra).
      { rewrite <- (zw_u ra). unfold zw. apply MState.ret_pc_even; [exact (bvu64 ra) | exact RA2]. }
      rewrite RP. reflexivity. }
    split; [exact FRM'|]. split; [exact ED2|]. split; [exact TK2|].
    assert (AG3' : agree_out [(dlc, 8)] m2 m3).
    { intros x Hx. apply AG3. intros Hin. apply Hx. cbn [in_franges]. left. lia. }
    assert (IMGK3 : forall A n, 0 <= A -> A + n <= AddrAU.img_hi -> disj_franges [(dlc, 8)] A n).
    { intros A n HA0 HAn x Hx Hin. cbn [in_franges] in Hin. lia. }
    split.
    { eapply (AM.AI_frame AI L RNG' (psa_m s') _ m2 m3 [(dlc, dlc + 8)] HA2).
      - intros x Hx. cbn [outside] in Hx. apply AG3. lia.
      - exact (ShadowKitA.wmono_grow _ m2 m3 G3).
      - constructor; [| constructor]. cbn [fst snd]. right. left.
        exists (AB.mkABlock (AB.ABFake fc0) FA0 fk0). split; [exact HFKb|]. cbn. lia. }
    split; [exact SO2|].
    split; [exact (aef_cells_agreeW m2 m3 d' _ AEF2 AG3' IMGK3)|].
    split.
    { eapply IbRt6a.mem_inv_agree; [exact AG3' | | exact MI2]. intros x Hx. cbn [in_franges] in Hx. apply WD2. lia. }
    split; [exact (IbRt6a.rt_cellsA_agree _ m2 m3 AG3' (IMGK3 0 AddrAU.img_hi ltac:(lia) ltac:(lia)) RT2)|].
    split.
    { destruct ERR2 as (errv & HE). exists errv.
      apply (img_cells_agreeW m2 m3 _ _ _ HE AG3' IMGK3); [vm_compute; discriminate | cbn; vm_compute; discriminate]. }
    split.
    { assert (STa : stk psegs m2 lo SP).
      { apply (stk_merge psegs m2 lo (SP - 32) SP ST2); [| lia].
        apply (stk_merge psegs m2 (SP - 32) (SP - 24) SP).
        - pose proof (stk_of_rw_cells psegs m2 _ _ DLC2) as SB.
          match type of SB with stk _ _ _ ?B => replace B with (SP - 24) in SB by (cbn; lia) end. exact SB.
        - pose proof (ZcC2TopA0.stk_growZ m m1 lo SP SP STK G1 ltac:(lia) ltac:(lia)) as SK1.
          destruct (stk_split psegs m1 lo (SP - 24) SP SK1 ltac:(lia)) as (_ & SK1').
          apply (stk_keep_grow m1 m2 (SP - 24) SP SK1' ltac:(lia) ltac:(lia)).
          intros a Ha. apply K2; [dlia_l | left; dlia_l | dlia_l | dlia_l | dlia_l].
        - lia. }
      apply (stk_keep_grow m2 m3 lo SP STa ltac:(lia) ltac:(lia)).
      intros a Ha. split.
      - apply AG3. rewrite Mem.wa_unsigned by dlia_l. lia.
      - intros W. exact (ShadowKitA.wmono_grow _ m2 m3 G3 _ W). }
    split.
    { unfold stk_shz0 in SZ |- *. unfold ZcStmtA.ZC_STACK_A in *.
      apply (ZcC2KeepA.shz0_keep_pw m m3 (SP - 65536) 65536);
        [unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia
        | unfold nshz, shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia
        | | exact SZ].
      intros x Hx. pose proof (bvu64 x) as Bx.
      unfold nshz, shadow_of, SHB in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
      rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia).
      assert (XS : SHB <= bv_unsigned x < HIGHMEM_LO) by (unfold SHB, HIGHMEM_LO; Z.div_mod_to_equations; lia).
      assert (HCx : AM.aclient_addr CI LBk (SP - 32) (bv_unsigned x)).
      { right. right. right. exists (8 * (bv_unsigned x - AsanEmbed.ASHOFF)).
        split; [left; unfold AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia|].
        symmetry. apply AM.shad_unshad. }
      destruct (K2 (bv_unsigned x) Bx HCx ltac:(unfold SHB, HIGHMEM_LO in XS; dlia_l) (DSH _ XS)
                  ltac:(unfold SHB, HIGHMEM_LO in XS; dlia_l)) as (E2 & _).
      unfold Mem.wa in E2. rewrite MState.Z_to_bv_bv_unsigned in E2.
      rewrite AG3 by (unfold SHB, HIGHMEM_LO in XS; dlia_l). rewrite E2. apply AG1.
      unfold SHB, HIGHMEM_LO in XS. dlia_l. }
    split.
    { intros a Ha HC NX.
      assert (NS : a < SP - 32 \/ SP <= a).
      { destruct (Z_lt_le_dec a SP) as [L1|L1]; [left | right; exact L1].
        pose proof (client_below_sp AI _ _ _ _ _ SP lo a AH ATL HHI HC L1). lia. }
      assert (NXo : ~ ZcStmtA.zcXA dst dlen (SP - 32) 0 a).
      { intros X. apply NX. unfold ZcStmtA.zcXA in X |- *.
        destruct X as [X|[X|[X|X]]]; [left; exact X | lia | right; right; left; exact X | right; right; right; exact X]. }
      pose proof (PR2 a Ha (ZcC2KeepA.aclient_addr_sp _ _ SP (SP - 32) a ltac:(lia) HC) NXo) as (E2 & W2).
      assert (NXd : ~ (dlc <= a < dlc + 8)) by (intros X; apply NX; unfold ZcStmtA.zcXA; right; left; exact X).
      assert (E1 : m1 (Mem.wa a) = m (Mem.wa a)) by (apply AG1; rewrite Mem.wa_unsigned by dlia_l; dlia_l).
      assert (E3 : m3 (Mem.wa a) = m2 (Mem.wa a)) by (apply AG3; rewrite Mem.wa_unsigned by lia; lia).
      split; [rewrite E3, E2, E1; reflexivity|].
      intros W. apply (ShadowKitA.wmono_grow _ m2 m3 G3). apply W2. exact (ShadowKitA.wmono_grow _ m m1 G1 _ W). }
    split; [exact OL2|]. split; [exact OB2|].
    split.
    { change (rw_cells psegs m3 dst [CB (length out) (Stdio.to_bytes out); CB (Z.to_nat (dlen - zlength out)) junk']).
      eapply (ShadowKitA.rw_cells_agree psegs _ m2 m3); [exact OUT2| exact AG3'|]. intros x Hx Hin.
      cbn [in_franges] in Hin. cbn [Cells.cells_size Cells.csize] in Hx.
      rewrite Nat.add_0_r, Nat2Z.inj_add, Z2Nat.id in Hx by lia. unfold zlength in *. lia. }
    split.
    { apply rw8_of_wrW; [| exact CD3].
      destruct DLC as (_ & WD0). cbn [Cells.cells_size Cells.csize] in WD0.
      apply (wr_at_pwW m m3 dlc 8 WD0). intros x Hx W. pose proof (bvu64 x) as Bx.
      apply (ShadowKitA.wmono_grow _ m2 m3 G3).
      destruct (K2 (bv_unsigned x) Bx (DCL _ Hx) ltac:(dlia_l) ltac:(dlia_l) ltac:(dlia_l)) as (_ & W2).
      unfold Mem.wa in W2. rewrite MState.Z_to_bv_bv_unsigned in W2. apply W2.
      exact (ShadowKitA.wmono_grow _ m m1 G1 _ W). }
    split; [intros C; exfalso; exact (C eq_refl)|].
    split; [exact RCV|]. split; [exact DLE|]. lia.
  Qed.
End Gen.

Section Inst.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : AM.AMallocIface.
  Variable RESV : list (Z * Z).

  (** compress2 (the arms' statement, unchanged) from the inner statement *)
  Theorem compress2_of_z : compress2z_stmtA AI RESV -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.compress2_stmtA AI RESV.
  Proof.
    intros INNER. unfold ZcStmtA.compress2_stmtA.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
      lo dst dlc src dlen level inb junk PRE TT DC CK BUF LV.
    exact (wrap_of_z AI RESV ZcC2EpiA.pcz_c2w ZcC2EpiA.pcz_c2wr (fun w => w) ret_pc_c2wr even_c2wr c2w_top_pro c2w_top_epi INNER
             L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 (wz level) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk PRE TT DC CK BUF LV eq_refl).
  Qed.

  (** compress (zlib 1.4: its own wrapper, level -1 = Z_DEFAULT_COMPRESSION) from the same inner statement *)
  Theorem compress_of_z : compress2z_stmtA AI RESV -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.compress_stmtA AI RESV.
  Proof.
    intros INNER. unfold ZcStmtA.compress_stmtA, Deflate.compress_m.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
      lo dst dlc src dlen inb junk PRE TT DC CK BUF.
    exact (wrap_of_z AI RESV ZcC2EpiA.pcz_cw ZcC2EpiA.pcz_cwr (fun _ => Z_to_bv 64 (-1)) ret_pc_cwr even_cwr cw_top_pro
             cw_top_epi INNER L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6 FR fc lo dst dlc src dlen ZIface.Z_DEFAULT_COMPRESSION inb junk PRE TT DC CK BUF
             ltac:(unfold ZIface.Z_DEFAULT_COMPRESSION; lia) eq_refl).
  Qed.
End Inst.
