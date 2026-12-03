(* pc-inflate (ASan inflate API ring,           item 2): the walks of DUA/Zi/A_i2Stmt, inflateInit2_ on the dsl ASan
   image in the footprint form (A_iinitF's checks; A_ir2F's windowBits reading).
   zlib 1.4 (                 ): re-walked on the 1.4 image ([a1115] .. [a1115],                                 ):
   frame 112 with 13 saves; ai2A_zaS is three steps, as deflateInit2_'s adiA_sS (DUA/Zd/A_di2F): the call's arguments
   (+ 0x13c .. + 0x158), __asan_memset(S + 8, 0, 7168) through DUA/Zd/A_dkitF.amsR, and the set-up stores with the
   windowBits reading (ai2_sS2, + 0x15c on) over the zeroed grant as pieces (i2_zpieces), so each store replaces one
   piece. *)
(*                   (round m68: this text ran into the box's 1200 s cap again; it was a true 462 s text in the
   twin): SPLIT by                    and made FAST by                   (the side conditions of nshz_al, 365 of
   ai2_sS2's 395 s, are handed over as hypotheses: the kit's nshz_al8). The walks now live in DUA/Zi/A_i2Fk (the kit),
   A_i2Fa (enter / za0 / zf / ir), A_i2Fb (ai2_rej, ai2_acc), A_i2Fc (ai2_sS2), A_i2Fd (ai2A_zaS_ok), which
   build in parallel (about 80 s together); this text keeps the five names its citers use, with their statements
   unchanged. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require InitMem.   (* rw_cells_recast *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_dkitF.   (* amsR, shz0_transport, win_nshzG, .. (qualified) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_updwinF A_iendF A_iinitF A_rkKitA A_iinitStmt A_irStmt A_ir2Stmt A_ir2F A_i2Stmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_i2Fa A_i2Fd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section Walk.
Context {rc : runConstT}.

Lemma ai2A_enter_ok : ai2A_enter.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2Fa.ai2A_enter_ok. Qed.

Lemma ai2A_za0_ok : ai2A_za0.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2Fa.ai2A_za0_ok. Qed.

Lemma ai2A_zf_ok : ai2A_zf.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2Fa.ai2A_zf_ok. Qed.

Lemma ai2A_ir_ok : ai2A_ir.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2Fa.ai2A_ir_ok. Qed.

Lemma ai2A_zaS_ok : ai2A_zaS.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2Fd.ai2A_zaS_ok. Qed.

End Walk.
