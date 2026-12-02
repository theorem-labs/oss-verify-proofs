From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzLibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA4c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzNamA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzNamA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzNamA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzNamA4c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzNamA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflArmT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzCom1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzComM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzNameM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzHcrc3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac iaA_clr := repeat match goal with H : _ |- _ => clear H end.
Local Ltac iaA_feed1 W :=
  match type of W with
  | forall _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint, _ => match goal with R_ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint |- _ => specialize (W R_) end
  | ?P -> _ => let H := fresh "Hfeed" in
               assert (H : P) by first [iaA_sa | (iaA_keepr; iaA_sa) | iaA_arith | (iaA_keepr; iaA_arith)
                                       | eassumption | (iaA_keepr; eassumption)];
               specialize (W H); clear H
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section CN.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation R0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_R0 v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation FK := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_FK v).
  Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK).

  (** NAME's tail stores: state->length := 0, mode := COMMENT, then next into the frame cell 536, over LMEMA, the
      frame and crc32's tables *)
  Lemma nam_tail_mem : forall (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r r' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (Mb : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r <= NO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_length s 0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.COMMENT) c r')
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108)) (Z_to_le_bytes 4 0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16187))
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r')))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) Mb
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108)) (Z_to_le_bytes 4 0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16187))
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r')))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108)) (Z_to_le_bytes 4 0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16187))
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r'))).
  Proof using C.
    intros s c r r' Mb HM Hput TB Ep Eo Er El.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & _).
    pose proof (lmemA_upd_length v (mkW s c r) Mb 0 C HM ltac:(cbn [w_r]; lia)) as HMa.
    cbn [wset_s w_s w_c w_r] in HMa.
    pose proof (lmemA_upd_mode v (mkW (iset_length s 0) c r) _ COMMENT C HMa ltac:(cbn [w_r]; lia)) as HM1.
    cbn [wset_s w_s w_c w_r] in HM1. change (Z_to_le_bytes 4 COMMENT) with (Z_to_le_bytes 4 16187) in HM1.
    pose proof (lmemA_next v (mkW (iset_mode (iset_length s 0) COMMENT) c r) r' _ C HM1 Ep Eo Er El
                  ltac:(cbn [w_r]; lia)) as HM2.
    cbn [wset_r] in HM2.
    split; [exact HM2|]. split.
    - apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply (mfa0_S v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia].
    - apply (ck_tabs_client Mb _ [(S + 108, 4); (S + 8, 4); (FA + 536, 8)]); [| | exact TB].
      + intros y Hy. cbn [in_franges] in Hy.
        assert (K : S <= y < S + 7176 \/ FA <= y < FA + 672) by lia.
        destruct K as [K|K]; [exists S, 7176 | exists FA, 672]; (split; [assumption | exact K]).
      + apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
        * apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
          -- apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
             intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia.
          -- intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia.
        * intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia.
  Qed.

  (** NAME's code from its entry with no record: LMEMA (next in the frame cell 536), the (S + 108) >> 3 cell (frame
      512), LFIXA, LVARSA, t4 = (S + 56) >> 3 and crc32's tables' shadow *)
  Lemma nam_coreA : forall (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (Rb : bvmap 5 word) (Mb : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.NAME -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check s < 2 ^ 64 ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.NAME)) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_NAME (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)) R' M' pc'.
  Proof using C FP.
    intros s c r Rb Mb HD0 Hm TB HM C512s HX HF HV G29 RG Hck.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    clear DZS DZF.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X.
    destruct X as (Xwrap & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (Hw : 0 <= is_wrap s < 8) by (clear - Xwrap; lia). clear Xwrap.
    assert (NH : is_mode s <> HEAD) by (rewrite Hm; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hm; cbv; discriminate).
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_flags _ _ _ _ _ _ _ Sc) as CF. cbn [iset_head is_flags] in CF.
    assert (CF32 : cell s6a_segs Mb (S + 28) 4 (is_flags s mod 2 ^ 32)).
    { apply (cell_mod s6a_segs Mb _ 4 (is_flags s)); [exact CF|]. change (8 * Z.of_nat 4) with 32. apply Z.mod_mod. lia. }
    set (fl := is_flags s mod 2 ^ 32) in CF32.
    assert (Hfl : 0 <= fl < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    set (fb := (fl / 256) mod 256).
    assert (Hfb : 0 <= fb < 256) by (apply Z.mod_pos_bound; lia).
    assert (C25 : cell s6a_segs Mb (S + 29) 1 fb).
    { replace (S + 29) with (S + 28 + 1) by lia. apply (cell_mod s6a_segs Mb _ 1 (fl / 256)); [exact (cell_b1A _ _ _ CF32)|].
      change (2 ^ (8 * Z.of_nat 1)) with 256. unfold fb. apply Z.mod_mod. lia. }
    assert (EF8 : Z.land fb 8 = 0 <-> Z.land (is_flags s) 2048 = 0).
    { rewrite <- (hcA_land_mod32 (is_flags s) 2048) by lia. fold fl.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzCom1.flagb1_bit fl 3 ltac:(lia)). }
    assert (G29' : getr Rb 29 = zw ((S + 56) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact G29).
    assert (C512 : cell s6a_segs Mb (FA + 512) 8 ((S + 108) / 2 ^ 3))
      by (rewrite <- Z.shiftr_div_pow2 by lia; exact C512s).
    pose proof (isl_head _ _ _ _ _ _ _ Sc) as C48. cbn [iset_head is_head w_s] in C48. rewrite HD0 in C48.
    pose proof (ia_fs v _ _ 528 _ HM ltac:(unfold ia_fslots; ia_inl)) as C528.
    pose proof (ia_fs v _ _ 520 _ HM ltac:(unfold ia_fslots; ia_inl)) as C520.
    pose proof (ia_fs v _ _ 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
    pose proof (ia_fs v _ _ 488 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    pose proof (ia_fs v _ _ 504 _ HM ltac:(unfold ia_fslots; ia_inl)) as C504.
    rewrite ShadowSym.shadow_of_div in C504. unfold SHB in C504.
    pose proof (ia_fs v _ _ 416 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
    rewrite ShadowSym.shadow_of_div in C416. unfold SHB in C416.
    pose proof (la_nextc _ _ _ HM) as C536. cbn [w_r] in C536.
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mb y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    assert (WS108 : forall y : word, S + 108 <= bv_unsigned y < S + 112 -> Mb y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    assert (W232 : forall y : word, FA + 232 <= bv_unsigned y < FA + 240 -> Mb y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (W320 : forall y : word, FA + 320 <= bv_unsigned y < FA + 328 -> Mb y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    assert (Hx0 : 0 <= I0 + ir_next r < 2 ^ 64) by lia.
    replace (pca_arm NAME) with inm_A by (vm_compute; reflexivity).
    destruct (Z.eq_dec (Z.land (is_flags s) 2048) 0) as [Fn0|Fn1].
    { (* ======== FNAME clear: length := 0, mode := COMMENT, next into the cell 536 again, COMMENT's code ======== *)
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzNameM.arm_NAME_skip_run s c r Fn0).
      pose proof (proj2 EF8 Fn0) as FB0.
      pose proof (inm_skip0 Mb Rb FA S ZP fb) as W. do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W. specialize (W (I0 + ir_next r)). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W.
      destruct W as (R1 & MS1 & B13 & B25 & Fr1).
      set (s1 := iset_mode (iset_length s 0) COMMENT).
      destruct (nam_tail_mem s c r r Mb HM Hput TB eq_refl eq_refl eq_refl eq_refl) as (HM1 & MF1 & TB1).
      fold s1 in HM1.
      set (M1 := wbytes (wbytes (wbytes Mb (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16187))
                        (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r))) in *.
      assert (HX1 : LXA v (mkW s1 c r)).
      { apply (LXA_chg v s c r _ _ _ HX NH NB);
          first [ reflexivity | lia
                | (cbn [is_mode iset_mode s1]; unfold live_modeA, COMMENT, SYNC; lia)
                | (cbn [is_mode iset_mode s1]; unfold bk_okA, COMMENT, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s1]; unfold COMMENT, FLAGS; lia) ]. }
      destruct (com_coreA v C RNG FP s1 c r R1 M1 HD0 eq_refl TB1 HM1 HX1
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                  ltac:(iaA_keepr; exact G29) RG Hck)
        as (R2 & M2 & pc2 & MS2 & HP2).
      exists R2, M2, pc2. split.
      { replace inm_H with (pca_arm COMMENT) in MS1 by (vm_compute; reflexivity).
        eapply mstepsF_trans; [exact MS1 | exact MS2]. }
      apply (arm_postA_chain v (mkW s c r) (mkW s1 c r) Mb M1);
        [split; [reflexivity | split; reflexivity] | | exact HP2].
      cbn [w_r]. apply MFRAMEA_of0. exact MF1. }
    pose proof (fun E => Fn1 (proj1 EF8 E)) as FB1.
    pose proof (la_retc _ _ _ HM) as C264. cbn [w_r] in C264.
    pose proof (cell_mod s6a_segs Mb (FA + 264) 8 _ (ir_ret r mod 2 ^ 64) C264
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C264'.
    assert (Hrt : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    destruct (Z.eq_dec (ir_have r) 0) as [Hh0|Hh1].
    { (* ======== FNAME set, no input: have = 0 into the frame cell 232, inf_leave ======== *)
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzNameM.arm_NAME_dry_run s c r Fn1 Hh0).
      assert (G17 : getr Rb 17 = zw 0) by (rewrite V17, Hh0; reflexivity).
      pose proof (inm_dry Mb Rb FA S ZP fb) as W. do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W. specialize (W (ir_ret r mod 2 ^ 64)).
      do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W. destruct W as (R1 & MS1 & B26 & Fr1).
      set (M1 := wbytes Mb (zw (FA + 232)) (Z_to_le_bytes 8 0)) in MS1.
      pose proof (lmemA_tmp v C (mkW s c r) Mb 232 0 HM ltac:(lia) ltac:(lia) ltac:(cbn [w_r]; lia)) as HM1.
      fold M1 in HM1.
      exists R1, M1, pca_leave. split; [exact MS1|].
      cbn [arm_postA]. split; [reflexivity|].
      split.
      - unfold loop_postA.
        split; [exists (ir_ret r); cbn [InflCallC.lfix w_r];
                assert (Eta : forall r', LMEMA v (mkW s c r') M1 -> LMEMA v (mkW s c (irset_ret r' (ir_ret r'))) M1)
                  by (intros [] H; exact H);
                exact (Eta r HM1)|].
        split; [exact HX|]. split; [apply sbA_refl|].
        cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
        split; [iaA_keepr; repeat split; assumption|].
        split; [iaA_keepr; repeat split; assumption|].
        rewrite B26. apply zw_neg_mod.
      - cbn [w_r]. apply MFRAMEA_of0. unfold M1.
        apply (mfa0_F v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    (* ======== the scan ======== *)
    destruct (scan_zero (ic_input c) (ir_next r) (ir_have r)) as [copy len] eqn:Esz.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzNameM.arm_NAME_scan_run s c r copy len Fn1 Hh1 Esz).
    pose proof (inm_entry Mb Rb FA S ZP fb) as W. do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W.
    specialize (W (I0 + ir_next r) (ir_have r) (ir_bits r)).
    do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W. destruct W as (R1 & MS1 & E11 & E25 & E20 & E19 & E26 & E14 & E13 & Fr1).
    set (M1 := wbytes (wbytes Mb (zw (FA + 232)) (Z_to_le_bytes 8 (ir_have r)))
                      (zw (FA + 320)) (Z_to_le_bytes 8 (ir_bits r))) in MS1.
    pose proof (lmemA_tmp v C (mkW s c r) Mb 232 (ir_have r) HM ltac:(lia) ltac:(lia) ltac:(cbn [w_r]; lia)) as HM1a.
    pose proof (lmemA_tmp v C (mkW s c r) _ 320 (ir_bits r) HM1a ltac:(lia) ltac:(lia) ltac:(cbn [w_r]; lia)) as HM1.
    fold M1 in HM1.
    assert (TB1 : ck_tabs_shz0 M1).
    { apply (ck_tabs_client Mb M1 [(FA + 232, 8); (FA + 320, 8)]); [| | exact TB].
      - intros y Hy. exists FA, 672. cbn [in_franges] in Hy. split; [exact AmF | lia].
      - unfold M1. apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
        + apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
          intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia.
        + intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
    assert (C320 : cell s6a_segs M1 (FA + 320) 8 (ir_bits r))
      by (unfold M1; apply cell_write_same; [lia | cbn; lia]).
    assert (C232 : cell s6a_segs M1 (FA + 232) 8 (ir_have r)).
    { unfold M1. apply cell_write_other; [apply cell_write_same; [lia | cbn; lia] | ..];
        first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]. }
    assert (C512a : cell s6a_segs M1 (FA + 512) 8 ((S + 108) / 2 ^ 3)).
    { unfold M1. apply cell_write_other; [apply cell_write_other; [exact C512 | ..] | ..];
        first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]. }
    assert (HL1 : cmL v r 0 R1).
    { unfold cmL, cmA, LFIXcp. repeat match goal with |- _ /\ _ => split end;
        first [ assumption | (iaA_keepr; assumption) | (rewrite E25; f_equal; lia) | (rewrite E11; f_equal; lia)
              | match goal with |- ?G => idtac "HL1" G end ]. }
    destruct (nm0_loop v C RNG FP (Z.to_nat (ir_have r)) s c r 0 0 R1 M1 HM1 HD0 RG ltac:(lia) ltac:(lia) HL1)
      as (R2 & MS2 & HA2 & H22 & Hcp & Hln).
    rewrite Z.sub_0_r, <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzCom1.scan_zero_sz, Esz in HA2, H22, Hcp, Hln. cbn [fst snd] in HA2, H22, Hcp, Hln.
    destruct (nam_join v C RNG FP s c r copy len (ir_have r) (ir_bits r) R2 M1 HM1 HX RG TB1 Hck HA2 H22 ltac:(lia) Hln
                C512a C232 C320)
      as (R3 & M3 & MS3 & HJ3 & HM3 & MF3 & Hck3 & D232 & D320 & D512 & TB3).
    set (s1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1 s c r copy) in *. set (r1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_r1 r copy).
    assert (Es1w : is_wrap s1 = is_wrap s) by (subst s1; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1b : is_wbits s1 = is_wbits s) by (subst s1; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1f : is_flags s1 = is_flags s) by (subst s1; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1m : is_mode s1 = is_mode s) by (subst s1; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1h : is_havedict s1 = is_havedict s) by (subst s1; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1k : is_back s1 = is_back s) by (subst s1; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (SB1 : same_blocksA s s1)
      by (subst s1; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1, same_blocksA; destruct (hcrc_on s); (split; [reflexivity | split; reflexivity])).
    assert (E1h : ir_have r1 = ir_have r - copy) by (unfold r1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_r1; cbn; apply wrap32_id; lia).
    assert (E1n : ir_next r1 = ir_next r + copy) by reflexivity.
    pose proof (rga_cm_r1 v C s c r copy RG ltac:(lia)) as RG1.
    pose proof HJ3 as (HF3 & J23 & J25 & J19 & J26 & J20 & J29 & J22).
    pose proof HF3 as (K2 & K8 & K9 & K18 & K21 & K27 & K24 & K3 & K4 & K1).
    assert (J25' : getr R3 25 = zw (I0 + ir_next r1)) by (rewrite J25; f_equal; rewrite E1n; lia).
    assert (Hxn : 0 <= I0 + ir_next r1 < 2 ^ 64) by (rewrite E1n; first [ (clear - HI0 Rn Hcp Rnh I47; lia) | lia ]).
    pose proof (la_sh _ _ _ HM3) as (Zs3 & Zz3 & _).
    pose proof (ia_fs v _ M3 488 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C488c. unfold BAD in C488c.
    pose proof (ia_fs v _ M3 480 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C480c.
    pose proof (ia_fs v _ M3 448 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C448c.
    pose proof (ia_fs v _ M3 520 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C520c.
    pose proof (ia_fs v _ M3 504 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C504c.
    rewrite ShadowSym.shadow_of_div in C504c. unfold SHB in C504c.
    pose proof (ia_fs v _ M3 416 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C416c.
    rewrite ShadowSym.shadow_of_div in C416c. unfold SHB in C416c.
    pose proof (la_retc _ _ _ HM3) as C264c. cbn [w_r] in C264c.
    pose proof (cell_mod s6a_segs M3 (FA + 264) 8 _ (ir_ret r mod 2 ^ 64) C264c
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C264c'.
    assert (C25c : cell s6a_segs M3 (S + 29) 1 fb).
    { assert (CFc : cell s6a_segs M3 (S + 28) 4 (is_flags s)).
      { rewrite <- Es1f. exact (isl_flags _ _ _ _ _ _ _ (la_sc _ _ _ HM3)). }
      assert (CF32c : cell s6a_segs M3 (S + 28) 4 fl).
      { apply (cell_mod s6a_segs M3 _ 4 (is_flags s)); [exact CFc|]. change (8 * Z.of_nat 4) with 32. unfold fl.
        apply Z.mod_mod. lia. }
      replace (S + 29) with (S + 28 + 1) by lia. apply (cell_mod s6a_segs M3 _ 1 (fl / 256)); [exact (cell_b1A _ _ _ CF32c)|].
      change (2 ^ (8 * Z.of_nat 1)) with 256. unfold fb. apply Z.mod_mod. lia. }
    assert (WS8c : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M3 y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM3); lia).
    assert (WS108c : forall y : word, S + 108 <= bv_unsigned y < S + 112 -> M3 y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM3); lia).
    assert (W536c : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> M3 y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM3); lia).
    assert (MF13 : MFRAMEA0 v (ir_put r) (ir_put r) Mb M3).
    { apply (mfa0_trans v _ Mb M1 M3); [| exact MF3]. unfold M1.
      apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply (mfa0_F v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    assert (HX1 : LXA v (mkW s1 c r1)).
    { apply (LXA_chg v s c r s1 c r1 HX NH NB); first [ exact Es1w | exact Es1b | exact Es1f | exact Es1h
        | (rewrite Es1m; unfold live_modeA; rewrite Hm; cbv; discriminate)
        | (rewrite Es1m, Es1k; unfold bk_okA; rewrite Hm; split; intros Y; discriminate Y)
        | (rewrite Es1m, Hm; cbv; discriminate) | reflexivity | lia
        | (unfold r1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_r1; cbn [ir_ret irset_next irset_have]; lia) ]. }
    assert (Hbt : 0 <= ir_bits r < 2 ^ 64) by lia.
    destruct (Z.eq_dec len 0) as [L0|L1].
    - (* ======== the name ends here: length := 0, mode := COMMENT, next into the cell 536, COMMENT's code ======== *)
      subst len. cbn [Z.eqb negb].
      pose proof (inm_fin0 M3 R3 FA S ZP fb) as W. do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W.
      specialize (W (I0 + ir_next r) copy (I0 + ir_next r1) (ir_have r) (ir_bits r)). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W.
      destruct W as (R4 & MS4 & D17 & D15 & D5 & Fr4).
      set (s2 := iset_mode (iset_length s1 0) COMMENT).
      destruct (nam_tail_mem s1 c r r1 M3 HM3 Hput TB3 eq_refl eq_refl eq_refl eq_refl) as (HM4 & MF4 & TB4).
      fold s2 in HM4.
      set (M4 := wbytes (wbytes (wbytes M3 (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16187))
                        (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
      assert (HX2 : LXA v (mkW s2 c r1)).
      { apply (LXA_chg v s1 c r1 _ _ _ HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB));
          lazymatch goal with
          | |- live_modeA _ => first [ (cbn [is_mode iset_mode s2]; unfold live_modeA, HCRC, SYNC; iaA_clr; lia) | first [ reflexivity | lia
                | (cbn [is_mode iset_mode s2]; unfold live_modeA, COMMENT, SYNC; lia)
                | (cbn [is_mode iset_mode s2]; unfold bk_okA, COMMENT, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s2]; unfold COMMENT, FLAGS; lia)
                | (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; tauto) ] ]
          | |- bk_okA _ _ => first [ (cbn [is_mode iset_mode s2]; unfold bk_okA, HCRC, LENEXT, DIST; iaA_clr; split; intros Y; discriminate Y) | first [ reflexivity | lia
                | (cbn [is_mode iset_mode s2]; unfold live_modeA, COMMENT, SYNC; lia)
                | (cbn [is_mode iset_mode s2]; unfold bk_okA, COMMENT, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s2]; unfold COMMENT, FLAGS; lia)
                | (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; tauto) ] ]
          | |- _ <> FLAGS => first [ (cbn [is_mode iset_mode s2]; unfold HCRC, FLAGS; iaA_clr; lia) | first [ reflexivity | lia
                | (cbn [is_mode iset_mode s2]; unfold live_modeA, COMMENT, SYNC; lia)
                | (cbn [is_mode iset_mode s2]; unfold bk_okA, COMMENT, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s2]; unfold COMMENT, FLAGS; lia)
                | (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; tauto) ] ]
          | |- _ => first [ reflexivity | solve [ pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; cbv beta zeta in Y; do 5 apply proj2 in Y; first [ exact (proj1 Y) | (apply proj2 in Y; exact (proj1 Y)) ] ] | solve [ pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; clear - Y; tauto ] | first [ reflexivity | lia
                | (cbn [is_mode iset_mode s2]; unfold live_modeA, COMMENT, SYNC; lia)
                | (cbn [is_mode iset_mode s2]; unfold bk_okA, COMMENT, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s2]; unfold COMMENT, FLAGS; lia)
                | (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; tauto) ] ]
          end. }
      destruct (com_coreA v C RNG FP s2 c r1 R4 M4 HD0 eq_refl TB4 HM4 HX2
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; first [assumption | exact D15])
                  ltac:(unfold LVARSA; cbn [w_r]; rewrite E1h; repeat split;
                        first [exact D17 | exact D5 | (iaA_keepr; exact J23)])
                  ltac:(iaA_keepr; rewrite J29, Z.shiftr_div_pow2 by lia; reflexivity) (RG1 s2)
                  ltac:(cbn [is_check iset_mode iset_length s2]; exact Hck3))
        as (R5 & M5 & pc5 & MS5 & HP5).
      exists R5, M5, pc5. split.
      { replace inm_H with (pca_arm COMMENT) in MS4 by (vm_compute; reflexivity).
        eapply mstepsF_trans; [exact MS1|]. eapply mstepsF_trans; [exact MS2|]. eapply mstepsF_trans; [exact MS3|].
        eapply mstepsF_trans; [exact MS4 | exact MS5]. }
      apply (arm_postA_chain v (mkW s c r) (mkW s2 c r1) Mb M4); [exact SB1 | | exact HP5].
      cbn [w_r]. apply MFRAMEA_of0. exact (mfa0_trans v _ Mb M3 M4 MF13 MF4).
    - (* ======== the name goes on: next into the frame cell 536, inf_leave ======== *)
      rewrite (proj2 (Z.eqb_neq _ _) L1). cbn [negb].
      pose proof (inm_finl M3 R3 FA S ZP fb) as W. do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W.
      specialize (W (I0 + ir_next r) copy (I0 + ir_next r1) (ir_have r) len (ir_bits r) (ir_ret r mod 2 ^ 64)).
      do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W. destruct W as (R4 & MS4 & D17 & D26 & D5 & Fr4).
      set (M4 := wbytes M3 (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
      assert (HM4 : LMEMA v (mkW s1 c r1) M4).
      { exact (lmemA_next v (mkW s1 c r) r1 M3 C HM3 eq_refl eq_refl eq_refl eq_refl ltac:(cbn [w_r]; lia)). }
      assert (MF14 : MFRAMEA0 v (ir_put r) (ir_put r) Mb M4).
      { unfold M4. apply (mfa0_F v C); [exact MF13 | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
      exists R4, M4, pca_leave. split.
      { eapply mstepsF_trans; [exact MS1|]. eapply mstepsF_trans; [exact MS2|]. eapply mstepsF_trans; [exact MS3 | exact MS4]. }
      cbn [arm_postA]. split; [reflexivity|]. split; [| cbn [w_r]; apply MFRAMEA_of0; exact MF14].
      unfold loop_postA.
      split; [exists (ir_ret r1); cbn [InflCallC.lfix w_r];
              assert (Eta : forall r', LMEMA v (mkW s1 c r') M4 -> LMEMA v (mkW s1 c (irset_ret r' (ir_ret r'))) M4)
                by (intros [] H; exact H);
              exact (Eta r1 HM4)|].
      split; [exact HX1|]. split; [exact SB1|].
      cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
      split; [iaA_keepr; repeat split; assumption|].
      split; [rewrite E1h; repeat split; first [exact D17 | exact D5 | (iaA_keepr; exact J23)]|].
      rewrite D26. change (ir_ret r1) with (ir_ret r). apply zw_neg_mod.
  Qed.
End CN.

(** NAME's arm with no gz_header, crc32's tables' shadow at its entry (InflArmT6a,           route (a)) *)
Theorem arm_NAME_simAT_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtA0TN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.NAME.
Proof.
  intros v RNG w Rb Mb NPw TB HD0 C FP Hm HE HP. destruct w as [s c r]. cbn [w_s] in Hm.
  pose proof NPw as N4. unfold InflArmN6a.NPA in N4.   (* HNE-2 A7 *)
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
  change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.arm_for ivar_16 (ca_flush v) NAME) with arm_NAME.
  destruct HE as (HM & HX & (HF & HV & _) & C512s & H29).
  pose proof (InflA_LlLib.RGA_of_pinvc v _ HP N4) as RG. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_pinv HP.
  exact (nam_coreA v C RNG FP s c r Rb Mb HD0 Hm TB HM C512s HX HF HV H29 RG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzHcrc3.hc_sr_check s SR)).
Qed.
(* NPA is pinvc's own bound here *)
Theorem arm_NAME_simAT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.arm_stmtA0T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.NAME.
Proof. exact (InflArmN6a.arm_stmtA0T_of_N NAME arm_NAME_simAT_N). Qed.
End FXG.
