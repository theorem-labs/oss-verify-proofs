(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateApi2 Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require RtCellsA DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zd Require ZdRepA ZdDeflRepA ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zd Require Import ZdStmt2A.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.

Section ZdStmt2GDA.
Context {rc : runConstT}.



Definition deflateGetDictionary_stmtA2 : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv dp lp dcap : Z) (z : zstrm) (ds : deflate_state) (junk : list byte) (jl : word),
    ZdRepA.srep_defA m L HA pv z ds -> ZdStmtA.zd_preA m lo sp ra fc GETDICT_STACK_A ->
    ZdStmtA.stk_apartA L pv ds lo sp -> ZdStmtA.zd_fpA RNG m L pv ds sp GETDICT_STACK_A ->
    rw_cells psegs m dp [CB (Z.to_nat dcap) junk] -> 32768 <= dcap < 2^32 -> 0 < dp ->
    rw_cells psegs m lp [C4 jl] -> lp mod 4 = 0 ->
    (AddrA.img_hi <= dp \/ (AddrA.d_fa_n <= dp /\ dp + dcap <= AddrA.d_environ)) ->    
    (AddrA.img_hi <= lp \/ (AddrA.d_fa_n <= lp /\ lp + 4 <= AddrA.d_environ)) ->       
    (dp + dcap <= lo \/ bv_unsigned sp <= dp) -> (lp + 4 <= lo \/ bv_unsigned sp <= lp) ->
    (forall a, (dp <= a < dp + dcap \/ lp <= a < lp + 4) ->
               ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA ds) a) ->
    (lp + 4 <= dp \/ dp + dcap <= lp) ->
    ZdStmtA.slice_okA RNG m dp dcap -> ZdStmtA.slice_okA RNG m lp 4 ->
    ds_strstart ds + ds_lookahead ds <= ds_high_water ds ->    
    evtF psegs RNG
      (fun ms' => let '(rcv, d) := DeflateApi2.deflateGetDictionary_m ds in
         ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
           [(dp, dp + dcap); (lp, lp + 4)] GETDICT_STACK_A m rcv
           (fun m' => ZdRepA.srep_defA m' L HA pv z ds
                      /\ rw_cells psegs m' lp [C4 (if rcv =? Z_OK then Z_to_bv 64 (zlength d) else jl)]
                      /\ zlength d <= dcap /\ Forall (fun b => 0 <= b < 256) d
                      /\ exists junk', rw_cells psegs m' dp [CB (length d) (Stdio.to_bytes d);
                                                            CB (Z.to_nat (dcap - zlength d)) junk']) ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATEGETDICTIONARY) fc None m (seg_rom psegs)).

 
Lemma deflateGetDictionary_stmtA2_to : deflateGetDictionary_stmtA2 -> deflateGetDictionary_stmtA.
Proof.
  unfold deflateGetDictionary_stmtA2, deflateGetDictionary_stmtA. intros H; intros.
  eapply H; try eassumption; left; eassumption.
Qed.

End ZdStmt2GDA.
