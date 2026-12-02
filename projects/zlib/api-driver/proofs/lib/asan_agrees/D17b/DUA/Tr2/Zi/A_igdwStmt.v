(*                          (            ,        row 33): r2 port of         D17b/DUA/Zi/A_igdwStmt.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmt. *)
(*        (ASan arm 17 [inf_getdict],           item 3b,        's        plan; r0 STATEMENT           ):
   inflateGetDictionary on a slot's stream at ZiRepA.srep_infA, the ASan twin of               's
   inflateGetDictionary_stmtU, in A_irwStmt's PURE-call form (zi_preA / zi_apartA / zi_fpA / zi_retA, as ZiPureStmtA)
   with the dictionary / dictLength cells of ZdStmt2A.deflateGetDictionary_stmtA (arm 7's call, the deflate twin):
   - the dictionary dp has room for dcap >= 32768 bytes (the staged sc_dict); dictLength lp is a 4-byte cell (dsl.c's
     dlen in dsl_step's fake frame); both lie above the image, apart from the free stack and from the stream, with their
     shadow facts (slice_okIA);
   - r1: the slot's carrier InflateCarDef.CAR (U had GD_WHAVE32 only): with SEQ's WDW it gives a window 8 <= wbits <= 15,
     so the live bytes fit the 32 KiB buffer and the window's shadow is zero (agdA reads it as shz0);
   - the stream is kept at (z, ist); dictLength gets the dictionary's length iff rc = Z_OK; the dictionary's first
     |d| bytes are d, the rest is junk.
   The machine contract is pc-inflate's A_igdStmt.agdA (proved by A_igdF.agdA_ok); its 64-byte frame and
   __asan_memcpy's stack make the stack IGDW_STACK_A. Statement only. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState InflateApi2 InflateCarDef.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_irwStmt A_igdStmt.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** the stack inflateGetDictionary uses below its sp: A_irStmt's 64-byte frame and __asan_memcpy's *)
Definition IGDW_STACK_A : Z := 64 + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.

Section IgdwStmt.
  Context {rc : runConstT}.

  (** inflateGetDictionary(strm = pv, dictionary = dp with room for dcap bytes, dictLength = lp), OP_INF_GETDICT:
      read-only on the stream. THE MODEL InflateApi2.inflateGetDictionary_m ist *)
  Definition inflateGetDictionary_stmtA : Prop :=
    forall (RNG : footprint) (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv dp lp dcap : Z) (z : zstrm) (ist : inflate_state) (junk : list byte) (jl : word),
      ZiRepA.srep_infA m L HA pv z ist -> A_irwStmt.zi_preA m lo sp ra fc IGDW_STACK_A ->
      A_irwStmt.zi_apartA L pv ist lo sp -> A_irwStmt.zi_fpA RNG m L pv ist sp IGDW_STACK_A ->
      (* r1: the slot's carrier (U's GD_WHAVE32 and more): a window has 8 <= wbits <= 15 (WCL: wbits 0 has none; LXSw;
         wbits <= 15), so its live bytes fit the 32 KiB buffer and its shadow is zero, as agdA reads it *)
      InflateCarDef.CAR ist ->
      (* the dictionary and dictLength: above the image, apart from the free stack and from the stream *)
      rw_cells psegs m dp [CB (Z.to_nat dcap) junk] -> 32768 <= dcap < 2^32 -> 0 < dp ->
      rw_cells psegs m lp [C4 jl] -> AddrA.img_hi <= dp -> AddrA.img_hi <= lp ->
      (dp + dcap <= lo \/ bv_unsigned sp <= dp) -> (lp + 4 <= lo \/ bv_unsigned sp <= lp) ->
      (forall a, (dp <= a < dp + dcap \/ lp <= a < lp + 4) ->
                 ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.inf_blksA ist) a) ->
      (lp + 4 <= dp \/ dp + dcap <= lp) ->
      A_irwStmt.slice_okIA RNG m dp dcap -> A_irwStmt.slice_okIA RNG m lp 4 ->
      evtF psegs RNG
        (fun ms' => let '(rcv, d) := InflateApi2.inflateGetDictionary_m ist in
           A_irwStmt.zi_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
             [(dp, dp + dcap); (lp, lp + 4)] IGDW_STACK_A m rcv
             (fun m' => ZiRepA.srep_infA m' L HA pv z ist
                        /\ rw_cells psegs m' lp [C4 (if rcv =? Z_OK then wz (zlength d) else jl)]
                        /\ zlength d <= dcap /\ Forall (fun b => 0 <= b < 256) d
                        /\ exists junk', rw_cells psegs m' dp [CB (length d) (Stdio.to_bytes d);
                                                              CB (Z.to_nat (dcap - zlength d)) junk']) ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz dp) (wz lp) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz A_igdStmt.A_IGD) fc None m (seg_rom psegs)).
End IgdwStmt.
