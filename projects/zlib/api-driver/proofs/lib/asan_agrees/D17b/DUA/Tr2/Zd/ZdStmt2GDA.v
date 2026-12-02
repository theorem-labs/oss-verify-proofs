(*                       (             's        on             's                     ; one wording with            's
   AU twin): an ADDITIVE edition of ZdStmt2A.deflateGetDictionary_stmtA. ZdStmt2A is unchanged.
   The ONE change: ZdStmt2A's r2 premises `AddrA.img_hi <= dp -> AddrA.img_hi <= lp ->` also allow buffers that lie
   inside dsl.c's statics band [AddrA.d_fa_n, AddrA.d_environ) (the values of ArmStmtA.A_DSLC_LO / A_DSLC_HI, written
   inline so that no shared home or ArmStmtA import is needed). dsl_serialize passes dp = ser_win, a dsl.c static
   inside the image, at its deflateGetDictionary call. The band is apart from the runtime's cells (RtCellsA), which is
   the reason ZdStmt2A's r2 note gives for the premise, so the post is kept word for word. Every other premise is word
   for word. A wider premise is a stronger contract: deflateGetDictionary_stmtA2_to gives back the old edition for rows
   that cite it. Statement only. Module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2GDA. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Deflate DeflateApi2 Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdDeflRepA ZdStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import ZdStmt2A.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

Section ZdStmt2GDA.
Context {rc : runConstT}.

(** deflateGetDictionary(strm = pv, dictionary = dp with room for dcap bytes, dictLength = lp), OP_DEF_GETDICT:
    THE MODEL deflateGetDictionary_m ds; dp / lp above the image OR inside dsl.c's statics band *)
Definition deflateGetDictionary_stmtA2 : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv dp lp dcap : Z) (z : zstrm) (ds : deflate_state) (junk : list byte) (jl : word),
    ZdRepA.srep_defA m L HA pv z ds -> ZdStmtA.zd_preA m lo sp ra fc GETDICT_STACK_A ->
    ZdStmtA.stk_apartA L pv ds lo sp -> ZdStmtA.zd_fpA RNG m L pv ds sp GETDICT_STACK_A ->
    rw_cells psegs m dp [CB (Z.to_nat dcap) junk] -> 32768 <= dcap < 2^32 -> 0 < dp ->
    rw_cells psegs m lp [C4 jl] -> lp mod 4 = 0 ->
    (AddrA.img_hi <= dp \/ (AddrA.d_fa_n <= dp /\ dp + dcap <= AddrA.d_environ)) ->   (* GETD band *)
    (AddrA.img_hi <= lp \/ (AddrA.d_fa_n <= lp /\ lp + 4 <= AddrA.d_environ)) ->      (* GETD band *)
    (dp + dcap <= lo \/ bv_unsigned sp <= dp) -> (lp + 4 <= lo \/ bv_unsigned sp <= lp) ->
    (forall a, (dp <= a < dp + dcap \/ lp <= a < lp + 4) ->
               ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA ds) a) ->
    (lp + 4 <= dp \/ dp + dcap <= lp) ->
    ZdStmtA.slice_okA RNG m dp dcap -> ZdStmtA.slice_okA RNG m lp 4 ->
    ds_strstart ds + ds_lookahead ds <= ds_high_water ds ->   (* U's DEQs r3: patch 13x's guard, false at the call *)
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

(** the wider edition gives the old one (its premise is the left disjunct) *)
Lemma deflateGetDictionary_stmtA2_to : deflateGetDictionary_stmtA2 -> deflateGetDictionary_stmtA.
Proof.
  unfold deflateGetDictionary_stmtA2, deflateGetDictionary_stmtA. intros H; intros.
  eapply H; try eassumption; left; eassumption.
Qed.

End ZdStmt2GDA.
