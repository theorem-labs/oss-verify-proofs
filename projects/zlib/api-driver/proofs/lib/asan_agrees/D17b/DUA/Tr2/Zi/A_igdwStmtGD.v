(*                       (             's        on             's                     ; one wording with            's
   AU twin): an ADDITIVE edition of A_igdwStmt.inflateGetDictionary_stmtA. A_igdwStmt is unchanged.
   The ONE change: the premises `AddrA.img_hi <= dp -> AddrA.img_hi <= lp ->` also allow buffers that lie inside
   dsl.c's statics band [AddrA.d_fa_n, AddrA.d_environ) (the values of ArmStmtA.A_DSLC_LO / A_DSLC_HI, written inline
   so that no shared home or ArmStmtA import is needed). dsl_serialize passes dp = ser_win, a dsl.c static inside the
   image, at its inflateGetDictionary call. The band is apart from the runtime's cells (RtCellsA). Every other premise
   and the post are word for word. A wider premise is a stronger contract: inflateGetDictionary_stmtA2_to gives back
   the old edition for rows that cite it. Statement only. Module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmtGD. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_irwStmt A_igdStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_igdwStmt.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Section IgdwStmtGD.
  Context {rc : runConstT}.

  (** inflateGetDictionary(strm = pv, dictionary = dp with room for dcap bytes, dictLength = lp), OP_INF_GETDICT:
      read-only on the stream. THE MODEL InflateApi2.inflateGetDictionary_m ist; dp / lp above the image OR inside
      dsl.c's statics band *)
  Definition inflateGetDictionary_stmtA2 : Prop :=
    forall (RNG : footprint) (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv dp lp dcap : Z) (z : zstrm) (ist : inflate_state) (junk : list byte) (jl : word),
      ZiRepA.srep_infA m L HA pv z ist -> A_irwStmt.zi_preA m lo sp ra fc IGDW_STACK_A ->
      A_irwStmt.zi_apartA L pv ist lo sp -> A_irwStmt.zi_fpA RNG m L pv ist sp IGDW_STACK_A ->
      InflateCarDef.CAR ist ->
      rw_cells psegs m dp [CB (Z.to_nat dcap) junk] -> 32768 <= dcap < 2^32 -> 0 < dp ->
      rw_cells psegs m lp [C4 jl] ->
      (AddrA.img_hi <= dp \/ (AddrA.d_fa_n <= dp /\ dp + dcap <= AddrA.d_environ)) ->   (* GETD band *)
      (AddrA.img_hi <= lp \/ (AddrA.d_fa_n <= lp /\ lp + 4 <= AddrA.d_environ)) ->      (* GETD band *)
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

  (** the wider edition gives the old one (its premise is the left disjunct) *)
  Lemma inflateGetDictionary_stmtA2_to : inflateGetDictionary_stmtA2 -> inflateGetDictionary_stmtA.
  Proof.
    unfold inflateGetDictionary_stmtA2, inflateGetDictionary_stmtA. intros H; intros.
    eapply H; try eassumption; left; eassumption.
  Qed.
End IgdwStmtGD.
