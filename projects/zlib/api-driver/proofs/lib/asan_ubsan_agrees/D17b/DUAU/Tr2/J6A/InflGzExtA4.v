From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require FillWinMem.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzLibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHcrcA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA4c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzNamA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExtA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExtA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExtA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflArmT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzExlA5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzCom1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzComM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzExtM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzHcrc3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdCom2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Set Keyed Unification.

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

Section XC.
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

  (** EXTRA's tail stores on both: state->length := 0, mode := NAME, then next (of the tail's iregs r') back into the
      frame cell 536, over LMEMA, the frame, crc32's tables and the frame cell 512 *)
  Lemma ext_tail_mem : forall (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r r' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (Mb : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r <= NO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 ((S + 108) / 2 ^ 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_length s 0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.NAME) c r')
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108)) (Z_to_le_bytes 4 0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16186))
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r')))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) Mb
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108)) (Z_to_le_bytes 4 0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16186))
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r')))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108)) (Z_to_le_bytes 4 0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16186))
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r')))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108)) (Z_to_le_bytes 4 0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16186))
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r')))
         (FA + 512) 8 (Z.shiftr (S + 108) 3).
  Proof using C.
    intros s c r r' Mb HM Ep Eo Er El Hput TB C512.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof (lmemA_upd_length v (mkW s c r) Mb 0 C HM ltac:(cbn [w_r]; lia)) as HMa.
    cbn [wset_s w_s w_c w_r] in HMa.
    pose proof (lmemA_upd_mode v (mkW (iset_length s 0) c r) _ NAME C HMa ltac:(cbn [w_r]; lia)) as HMb.
    cbn [wset_s w_s w_c w_r] in HMb. change (Z_to_le_bytes 4 NAME) with (Z_to_le_bytes 4 16186) in HMb.
    pose proof (lmemA_next v (mkW (iset_mode (iset_length s 0) NAME) c r) r' _ C HMb Ep Eo Er El
                  ltac:(cbn [w_r]; lia)) as HM1.
    cbn [wset_r] in HM1.
    assert (AG : agree_out [(S + 108, 4); (S + 8, 4); (FA + 536, 8)] Mb
                   (wbytes (wbytes (wbytes Mb (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186))
                           (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r')))).
    { apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
      - apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
        + apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
          intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia.
        + intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia.
      - intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
    split; [exact HM1|]. split.
    - apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply (mfa0_S v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia].
    - split.
      + apply (ck_tabs_client Mb _ [(S + 108, 4); (S + 8, 4); (FA + 536, 8)]); [| exact AG | exact TB].
        intros y Hy. cbn [in_franges] in Hy. destruct Hy as [Hy|[Hy|[Hy|[]]]].
        * exists S, 7176. split; [exact AmS | lia].
        * exists S, 7176. split; [exact AmS | lia].
        * exists FA, 672. split; [exact AmF | lia].
      + rewrite Z.shiftr_div_pow2 by lia.
        eapply (cell_agree_out _ _ Mb _); [exact AG | | lia | lia | exact C512].
        intros y Hy Hin. cbn [in_franges] in Hin. lia.
  Qed.

  (** a length store written by `sw` of a sign-extended 32-bit value is the store of its wrap32 *)
  Lemma sw_wrap32 : forall x, Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 x) = Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 x).
  Proof using.
    intros x. apply FillWinMem.Z_to_le_bytes_eqm. change (8 * Z.of_nat 4) with 32. unfold szwrap, wrap32.
    change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. rewrite Z.mod_mod by lia.
    change (2 ^ (32 - 1)) with 2147483648. change (2 ^ 32) with 4294967296. Z.div_mod_to_equations. lia.
  Qed.

  (** EXTRA's code from its entry with no record *)
  Lemma ext_coreA : forall (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (Rb : bvmap 5 word) (Mb : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXTRA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check s < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length s < 2 ^ 32 ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXTRA)) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_EXTRA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)) R' M' pc'.
  Proof using C FP.
    intros s c r Rb Mb HD0 Hm TB HM HX HF HV H29 H512 RG Hck Hlr.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    pose proof RG as (Rn & Rh & Rnh & Rbt & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rbt, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    clear DZS DZF.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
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
    assert (EF4 : Z.land fb 4 = 0 <-> Z.land (is_flags s) 1024 = 0).
    { rewrite <- (hcA_land_mod32 (is_flags s) 1024) by lia. fold fl.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzCom1.flagb1_bit fl 2 ltac:(lia)). }
    assert (C512 : cell s6a_segs Mb (FA + 512) 8 ((S + 108) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact H512).
    assert (G29 : getr Rb 29 = zw ((S + 56) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact H29).
    pose proof (isl_head _ _ _ _ _ _ _ Sc) as C48. cbn [iset_head is_head w_s] in C48. rewrite HD0 in C48.
    pose proof (isl_length _ _ _ _ _ _ _ Sc) as C92. cbn [iset_head is_length w_s] in C92.
    pose proof (ia_fs v _ _ 488 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    pose proof (ia_fs v _ _ 504 _ HM ltac:(unfold ia_fslots; ia_inl)) as C504.
    rewrite ShadowSym.shadow_of_div in C504. unfold SHB in C504.
    pose proof (ia_fs v _ _ 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
    pose proof (ia_fs v _ _ 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ _ 520 _ HM ltac:(unfold ia_fslots; ia_inl)) as C520.
    pose proof (ia_fs v _ _ 528 _ HM ltac:(unfold ia_fslots; ia_inl)) as C528.
    pose proof (ia_fs v _ _ 416 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
    rewrite ShadowSym.shadow_of_div in C416. unfold SHB in C416.
    pose proof (la_nextc _ _ _ HM) as C536. cbn [w_r] in C536.
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mb y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    assert (WS92 : forall y : word, S + 108 <= bv_unsigned y < S + 112 -> Mb y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    pose proof (la_retc _ _ _ HM) as C264. cbn [w_r] in C264.
    pose proof (cell_mod s6a_segs Mb (FA + 264) 8 _ (ir_ret r mod 2 ^ 64) C264
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C264'.
    assert (Hrt : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    (* NAME's code at the tail's end, from a state s1 with no record *)
    assert (TONAME : forall (s1 : inflate_state) (r1 : iregs) (R1 : bvmap 5 word) (M1 : word -> option byte),
               is_mode s1 = NAME -> LMEMA v (mkW s1 c r1) M1 -> cell s6a_segs M1 (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
               ck_tabs_shz0 M1 -> LXA v (mkW s1 c r1) -> LFIXA v R1 -> LVARSA v (mkW s1 c r1) R1 ->
               getr R1 29 = zw (Z.shiftr (S + 56) 3) -> RGA v (mkW s1 c r1) -> 0 <= is_check s1 < 2 ^ 64 ->
               exists R' M' pc', mstepsF s6a_segs RNG (mkst R1 (zw iex_N) M1 s6a_rom) (mkst R' (zw pc') M' s6a_rom)
                 /\ arm_postA v (mkW s1 c r1) M1 (arm_NAME (mkW s1 c r1)) R' M' pc').
    { intros s1 r1 R1 M1 Hm1 HM1 C5121 TB1 HX1 HF1 HV1 H291 RG1 Hck1.
      replace iex_N with (pca_arm NAME) by (vm_compute; reflexivity).
      exact (nam_coreA v C RNG FP s1 c r1 R1 M1 HD0 Hm1 TB1 HM1 C5121 HX1 HF1 HV1 H291 RG1 Hck1). }
    (* a leave at the arm's state r1 after next's store into the frame cell 536 *)
    assert (LEAVE : forall (s1 : inflate_state) (r1 : iregs) (R1 : bvmap 5 word) (M1 : word -> option byte),
               LMEMA v (mkW s1 c r1) M1 -> LXA v (mkW s1 c r1) -> same_blocksA s s1 -> LREGA_leave v (mkW s1 c r1) R1 ->
               MFRAMEA v (ir_put r) (ir_put r1) Mb M1 ->
               arm_postA v (mkW s c r) Mb (ALeave (mkW s1 c r1)) R1 M1 pca_leave).
    { intros s1 r1 R1 M1 HM1 HX1 SB1 LR1 MF1.
      cbn [arm_postA]. split; [reflexivity|]. split; [| exact MF1].
      unfold loop_postA.
      split; [exists (ir_ret r1); cbn [InflCallC.lfix w_r];
              assert (Eta : forall r', LMEMA v (mkW s1 c r') M1 -> LMEMA v (mkW s1 c (irset_ret r' (ir_ret r'))) M1)
                by (intros [] H; exact H);
              exact (Eta r1 HM1)|].
      split; [exact HX1|]. split; [exact SB1 | exact LR1]. }
    replace (pca_arm EXTRA) with iex_A by (vm_compute; reflexivity).
    destruct (Z.eq_dec (Z.land (is_flags s) 1024) 0) as [Fx0|Fx1].
    { (* ======== FEXTRA clear: length := 0, mode := NAME, next back, NAME's code ======== *)
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExtM.arm_EXTRA_skip_run s c r Fx0).
      pose proof (proj2 EF4 Fx0) as FB0.
      pose proof (iex_skip Mb Rb FA S ZP fb (I0 + ir_next r)) as W. do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W. destruct W as (R1 & MS1 & B20 & Fr1).
      set (s1 := iset_mode (iset_length s 0) NAME).
      destruct (ext_tail_mem s c r r Mb HM eq_refl eq_refl eq_refl eq_refl Hput TB C512) as (HM1 & MF1 & TB1 & C5121).
      fold s1 in HM1.
      set (M1 := wbytes (wbytes (wbytes Mb (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186))
                        (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r))) in *.
      assert (HX1 : LXA v (mkW s1 c r)).
      { apply (LXA_chg v s c r _ _ _ HX NH NB);
          first [ reflexivity | lia
                | (cbn [is_mode iset_mode s1]; unfold live_modeA, NAME, SYNC; lia)
                | (cbn [is_mode iset_mode s1]; unfold bk_okA, NAME, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s1]; unfold NAME, FLAGS; lia) ]. }
      destruct (TONAME s1 r R1 M1 eq_refl HM1 C5121 TB1 HX1
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                  ltac:(iaA_keepr; exact H29) RG Hck)
        as (R2 & M2 & pc2 & MS2 & HP2).
      exists R2, M2, pc2. split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
      apply (arm_postA_chain v (mkW s c r) (mkW s1 c r) Mb M1);
        [split; [reflexivity | split; reflexivity] | | exact HP2].
      cbn [w_r]. apply MFRAMEA_of0. exact MF1. }
    pose proof (fun E => Fx1 (proj1 EF4 E)) as FB1.
    set (copy := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExtM.ex_copy s r).
    assert (Ecp : copy = (if ir_have r <? is_length s then ir_have r else is_length s)) by reflexivity.
    destruct (Z.eq_dec copy 0) as [Hc0|Hc1].
    { (* ======== FEXTRA set, nothing to take ======== *)
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExtM.arm_EXTRA_zero_run s c r Fx1 Hc0).
      destruct (Z.eq_dec (is_length s) 0) as [L0|L1].
      - (* length = 0: length := 0, mode := NAME, next back, NAME's code *)
        rewrite L0. cbn [Z.eqb negb]. rewrite L0 in C92.
        pose proof (iex_zero0 Mb Rb FA S ZP fb (I0 + ir_next r)) as W. do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W. specialize (W (ir_have r)).
        do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W. destruct W as (R1 & MS1 & B20 & Fr1).
        set (s1 := iset_mode (iset_length s 0) NAME).
        destruct (ext_tail_mem s c r r Mb HM eq_refl eq_refl eq_refl eq_refl Hput TB C512) as (HM1 & MF1 & TB1 & C5121).
        fold s1 in HM1.
        set (M1 := wbytes (wbytes (wbytes Mb (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186))
                          (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r))) in *.
        assert (HX1 : LXA v (mkW s1 c r)).
        { apply (LXA_chg v s c r _ _ _ HX NH NB);
            first [ reflexivity | lia
                  | (cbn [is_mode iset_mode s1]; unfold live_modeA, NAME, SYNC; lia)
                  | (cbn [is_mode iset_mode s1]; unfold bk_okA, NAME, LENEXT, DIST; split; intros Y; discriminate Y)
                  | (cbn [is_mode iset_mode s1]; unfold NAME, FLAGS; lia) ]. }
        destruct (TONAME s1 r R1 M1 eq_refl HM1 C5121 TB1 HX1
                    ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                    ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                    ltac:(iaA_keepr; exact H29) RG Hck)
          as (R2 & M2 & pc2 & MS2 & HP2).
        exists R2, M2, pc2. split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
        apply (arm_postA_chain v (mkW s c r) (mkW s1 c r) Mb M1);
          [split; [reflexivity | split; reflexivity] | | exact HP2].
        cbn [w_r]. apply MFRAMEA_of0. exact MF1.
      - (* length <> 0, so have = 0: next back, inf_leave *)
        rewrite (proj2 (Z.eqb_neq _ _) L1). cbn [negb].
        assert (Hh0 : ir_have r = 0) by (rewrite Ecp in Hc0; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
        assert (G17 : getr Rb 17 = zw 0) by (rewrite V17, Hh0; reflexivity).
        pose proof (iex_zerol Mb Rb FA S ZP fb (I0 + ir_next r)) as W. do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W.
        specialize (W (is_length s) (ir_ret r mod 2 ^ 64)). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W. destruct W as (R1 & MS1 & B26 & Fr1).
        pose proof (lmemA_next v (mkW s c r) r Mb C HM eq_refl eq_refl eq_refl eq_refl ltac:(cbn [w_r]; lia)) as HMw.
        cbn [wset_r] in HMw.
        exists R1, (wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r))), pca_leave.
        split; [exact MS1|].
        apply (LEAVE s r R1 _ HMw HX (sbA_refl s)).
        + cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
          split; [iaA_keepr; repeat split; assumption|].
          split; [iaA_keepr; repeat split; assumption|].
          rewrite B26. apply zw_neg_mod.
        + apply MFRAMEA_w; [lia | cbn; lia | intros y Hy; cbn in Hy; left; lia]. }
    (* ======== FEXTRA set, copy <> 0 bytes taken (head NULL) ======== *)
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExtM.arm_EXTRA_copy_run s c r Fx1 Hc1). fold copy.
    assert (Hcp : 0 < copy <= ir_have r /\ copy <= is_length s)
      by (rewrite Ecp in Hc1 |- *; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
    assert (W232 : forall y : word, FA + 232 <= bv_unsigned y < FA + 240 -> Mb y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (W320 : forall y : word, FA + 320 <= bv_unsigned y < FA + 328 -> Mb y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    pose proof (iex_cpy Mb Rb FA S ZP fb (I0 + ir_next r)) as W. do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W.
    specialize (W (ir_have r) (is_length s) copy (ir_bits r)). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W.
    destruct W as (R1 & MS1 & B19 & B26 & B20 & Fr1).
    set (M1 := wbytes (wbytes Mb (zw (FA + 232)) (Z_to_le_bytes 8 (ir_have r)))
                      (zw (FA + 320)) (Z_to_le_bytes 8 (ir_bits r))) in MS1.
    pose proof (lmemA_tmp v C (mkW s c r) Mb 232 (ir_have r) HM ltac:(lia) ltac:(lia) ltac:(cbn [w_r]; lia)) as HM1a.
    pose proof (lmemA_tmp v C (mkW s c r) _ 320 (ir_bits r) HM1a ltac:(lia) ltac:(lia) ltac:(cbn [w_r]; lia)) as HM1.
    fold M1 in HM1.
    assert (AG1 : agree_out [(FA + 232, 8); (FA + 320, 8)] Mb M1).
    { unfold M1. apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
      - apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
        intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia.
      - intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
    assert (MF1 : MFRAMEA0 v (ir_put r) (ir_put r) Mb M1).
    { unfold M1. apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply (mfa0_F v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    assert (TB1 : ck_tabs_shz0 M1).
    { apply (ck_tabs_client Mb M1 [(FA + 232, 8); (FA + 320, 8)]); [| exact AG1 | exact TB].
      intros y Hy. exists FA, 672. cbn [in_franges] in Hy. split; [exact AmF | lia]. }
    assert (C232m : cell s6a_segs M1 (FA + 232) 8 (ir_have r)).
    { unfold M1. apply cell_write_other; [apply cell_write_same | ..];
        first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]. }
    assert (C320m : cell s6a_segs M1 (FA + 320) 8 (ir_bits r)) by (unfold M1; apply cell_write_same; [lia | cbn; lia]).
    assert (C512m : cell s6a_segs M1 (FA + 512) 8 ((S + 108) / 2 ^ 3)).
    { eapply (cell_agree_out _ _ Mb M1); [exact AG1 | | lia | lia | exact C512].
      intros y Hy Hin. cbn [in_franges] in Hin. lia. }
    assert (HP1 : exP v r copy R1).
    { unfold exP, LFIXcp. repeat match goal with |- _ /\ _ => split end;
        first [ assumption | (iaA_keepr; assumption) | match goal with |- ?G => idtac "XP" G end ]. }
    destruct (ext_join v C RNG FP s c r copy (ir_have r) (ir_bits r) R1 M1 HM1 HX RG TB1 Hck HP1 ltac:(lia)
                C232m C320m C512m)
      as (R2 & M2 & MS2 & HU2 & HM2 & MF2 & Hck2 & D232 & D320 & D512 & TB2).
    pose proof HU2 as (HF2 & U23 & U19 & U26 & U29).
    pose proof HF2 as (K2 & K8 & K9 & K18 & K21 & K27 & K24 & K3 & K4 & K1).
    set (sc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1 s c r copy) in *. set (r1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_r1 r copy).
    set (s1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExtM.ex_s1 s c r copy).
    assert (Esl : is_length sc = is_length s) by (subst sc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1 : s1 = iset_length sc (wrap32 (is_length s - copy))) by (unfold s1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExtM.ex_s1; rewrite Esl; reflexivity).
    assert (Es1l : is_length s1 = wrap32 (is_length s - copy)) by (rewrite Es1; reflexivity).
    assert (Es1w : is_wrap s1 = is_wrap s) by (rewrite Es1; subst sc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1b : is_wbits s1 = is_wbits s) by (rewrite Es1; subst sc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1f : is_flags s1 = is_flags s) by (rewrite Es1; subst sc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1m : is_mode s1 = is_mode s) by (rewrite Es1; subst sc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1h : is_havedict s1 = is_havedict s)
      by (rewrite Es1; subst sc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1k : is_back s1 = is_back s) by (rewrite Es1; subst sc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1c : is_check s1 = is_check sc) by (rewrite Es1; reflexivity).
    assert (SB1 : same_blocksA s s1)
      by (rewrite Es1; subst sc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1, same_blocksA; destruct (hcrc_on s); (split; [reflexivity | split; reflexivity])).
    assert (E1h : ir_have r1 = ir_have r - copy) by (unfold r1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_r1; cbn; apply wrap32_id; lia).
    assert (E1n : ir_next r1 = ir_next r + copy) by reflexivity.
    pose proof (rga_cm_r1 v C s c r copy RG ltac:(lia)) as RG1.
    (* the length store, as the model's *)
    pose proof (la_sc _ _ _ HM2) as Sc2.
    pose proof (isl_length _ _ _ _ _ _ _ Sc2) as C92b. cbn [iset_head is_length w_s] in C92b. rewrite Esl in C92b.
    pose proof (la_sh _ _ _ HM2) as (Zs2 & Zz2 & _).
    pose proof (ia_fs v _ M2 488 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C488b. unfold BAD in C488b.
    pose proof (ia_fs v _ M2 504 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C504b.
    rewrite ShadowSym.shadow_of_div in C504b. unfold SHB in C504b.
    pose proof (ia_fs v _ M2 448 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C448b.
    pose proof (ia_fs v _ M2 480 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C480b.
    pose proof (ia_fs v _ M2 520 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C520b.
    pose proof (ia_fs v _ M2 416 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C416b.
    rewrite ShadowSym.shadow_of_div in C416b. unfold SHB in C416b.
    pose proof (la_nextc _ _ _ HM2) as C536b. cbn [w_r] in C536b.
    pose proof (la_retc _ _ _ HM2) as C264b. cbn [w_r] in C264b.
    pose proof (cell_mod s6a_segs M2 (FA + 264) 8 _ (ir_ret r mod 2 ^ 64) C264b
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C264b'.
    assert (C25b : cell s6a_segs M2 (S + 29) 1 fb).
    { pose proof (isl_flags _ _ _ _ _ _ _ Sc2) as CF2. cbn [iset_head is_flags w_s] in CF2.
      assert (Esf : is_flags sc = is_flags s) by (subst sc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
      rewrite Esf in CF2.
      assert (CF32b : cell s6a_segs M2 (S + 28) 4 fl).
      { apply (cell_mod s6a_segs M2 _ 4 (is_flags s)); [exact CF2|]. change (8 * Z.of_nat 4) with 32.
        apply Z.mod_mod. lia. }
      replace (S + 29) with (S + 28 + 1) by lia.
      apply (cell_mod s6a_segs M2 _ 1 (fl / 256)); [exact (cell_b1A _ _ _ CF32b)|].
      change (2 ^ (8 * Z.of_nat 1)) with 256. unfold fb. apply Z.mod_mod. lia. }
    assert (W536b : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> M2 y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM2); lia).
    assert (WS8b : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M2 y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM2); lia).
    assert (WS92b : forall y : word, S + 108 <= bv_unsigned y < S + 112 -> M2 y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM2); lia).
    pose proof (lmemA_upd_length v (mkW sc c r) M2 (wrap32 (is_length s - copy)) C HM2
                  ltac:(cbn [w_r]; lia)) as HM3.
    cbn [wset_s w_s w_c w_r] in HM3. rewrite <- Es1 in HM3. rewrite <- sw_wrap32 in HM3.
    set (M3 := wbytes M2 (zw (S + 108)) (Z_to_le_bytes 4 (szwrap 32 (is_length s - copy)))) in HM3.
    assert (MF3 : MFRAMEA0 v (ir_put r) (ir_put r) Mb M3).
    { apply (mfa0_trans v _ Mb M2 M3); [exact (mfa0_trans v _ Mb M1 M2 MF1 MF2)|]. unfold M3.
      apply (mfa0_S v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    assert (D512c : cell s6a_segs M3 (FA + 512) 8 ((S + 108) / 2 ^ 3)).
    { unfold M3. apply cell_write_other; [exact D512 | ..]; first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]. }
    assert (TB3 : ck_tabs_shz0 M3).
    { apply (ck_tabs_client M2 M3 [(S + 108, 4)]); [| | exact TB2].
      - intros y Hy. exists S, 7176. cbn [in_franges] in Hy. split; [exact AmS | lia].
      - unfold M3. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
        intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
    assert (HX1 : LXA v (mkW s1 c r1)).
    { apply (LXA_chg v s c r s1 c r1 HX NH NB); first [ exact Es1w | exact Es1b | exact Es1f | exact Es1h
        | (rewrite Es1m; unfold live_modeA; rewrite Hm; cbv; discriminate)
        | (rewrite Es1m, Es1k; unfold bk_okA; rewrite Hm; split; intros Y; discriminate Y)
        | (rewrite Es1m, Hm; cbv; discriminate) | reflexivity | lia
        | (unfold r1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_r1; cbn [ir_ret irset_next irset_have]; lia) ]. }
    assert (Ex1 : copy + (I0 + ir_next r) = I0 + ir_next r1) by (rewrite E1n; lia).
    assert (Fq63 : 0 < I0 + ir_next r < 2 ^ 63) by (clear - HI0 Rn Rh Rnh I47; lia).
    assert (Fq64 : 0 <= I0 + ir_next r < 2 ^ 64) by (clear - HI0 Rn Rh Rnh I47; lia).
    assert (Fh31 : ir_have r < 2 ^ 31) by (clear - Rnh Rn HNI; lia).
    assert (Fh31b : 0 <= ir_have r < 2 ^ 31) by (clear - Rnh Rn Rh HNI; lia).
    rewrite Es1l.
    destruct (Z.eq_dec (is_length s) copy) as [L0|L1].
    - (* ======== the new length 0: length := 0, mode := NAME, next + copy back, NAME's code ======== *)
      replace (wrap32 (is_length s - copy) =? 0) with true by (rewrite L0, Z.sub_diag; reflexivity). cbn [negb].
      pose proof (iex_upd0 M2 R2 FA S ZP fb) as W. do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W.
      specialize (W (is_length s) copy (I0 + ir_next r) (ir_have r) (ir_bits r)). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W.
      destruct W as (R3 & MS3 & E11 & E17 & E5 & E15 & Fr3).
      fold M3 in MS3. rewrite Ex1 in MS3.
      set (s2 := iset_mode (iset_length s1 0) NAME).
      destruct (ext_tail_mem s1 c r r1 M3 HM3 eq_refl eq_refl eq_refl eq_refl ltac:(lia) TB3 D512c)
        as (HM4 & MF4 & TB4 & C5124).
      fold s2 in HM4.
      set (M4 := wbytes (wbytes (wbytes M3 (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186))
                        (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
      assert (HX2 : LXA v (mkW s2 c r1)).
      { apply (LXA_chg v s1 c r1 _ _ _ HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB));
          lazymatch goal with
          | |- live_modeA _ => first [ (cbn [is_mode iset_mode s2]; unfold live_modeA, NAME, SYNC; iaA_clr; lia) | first [ reflexivity | lia
                | (cbn [is_mode iset_mode s2]; unfold live_modeA, NAME, SYNC; lia)
                | (cbn [is_mode iset_mode s2]; unfold bk_okA, NAME, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s2]; unfold NAME, FLAGS; lia)
                | (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; tauto) ] ]
          | |- bk_okA _ _ => first [ (cbn [is_mode iset_mode s2]; unfold bk_okA, NAME, LENEXT, DIST; iaA_clr; split; intros Y; discriminate Y) | first [ reflexivity | lia
                | (cbn [is_mode iset_mode s2]; unfold live_modeA, NAME, SYNC; lia)
                | (cbn [is_mode iset_mode s2]; unfold bk_okA, NAME, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s2]; unfold NAME, FLAGS; lia)
                | (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; tauto) ] ]
          | |- _ <> FLAGS => first [ (cbn [is_mode iset_mode s2]; unfold NAME, FLAGS; iaA_clr; lia) | first [ reflexivity | lia
                | (cbn [is_mode iset_mode s2]; unfold live_modeA, NAME, SYNC; lia)
                | (cbn [is_mode iset_mode s2]; unfold bk_okA, NAME, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s2]; unfold NAME, FLAGS; lia)
                | (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; tauto) ] ]
          | |- _ => first [ reflexivity | solve [ pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; cbv beta zeta in Y; do 5 apply proj2 in Y; first [ exact (proj1 Y) | (apply proj2 in Y; exact (proj1 Y)) ] ] | first [ reflexivity | lia
                | (cbn [is_mode iset_mode s2]; unfold live_modeA, NAME, SYNC; lia)
                | (cbn [is_mode iset_mode s2]; unfold bk_okA, NAME, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s2]; unfold NAME, FLAGS; lia)
                | (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; tauto) ] ]
          end. }
      destruct (TONAME s2 r1 R3 M4 eq_refl HM4 C5124 TB4 HX2
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r]; rewrite E1h; change (ir_hold r1) with (ir_hold r);
                        change (ir_bits r1) with (ir_bits r); iaA_keepr; repeat split; assumption)
                  ltac:(rewrite Z.shiftr_div_pow2 by lia; iaA_keepr; exact U29) (RG1 s2)
                  ltac:(cbn [is_check iset_mode iset_length s2]; rewrite Es1c; exact Hck2))
        as (R5 & M5 & pc5 & MS5 & HP5).
      exists R5, M5, pc5. split.
      { eapply mstepsF_trans; [exact MS1|]. eapply mstepsF_trans; [exact MS2|]. eapply mstepsF_trans; [exact MS3 | exact MS5]. }
      apply (arm_postA_chain v (mkW s c r) (mkW s2 c r1) Mb M4); [exact SB1 | | exact HP5].
      cbn [w_r]. apply MFRAMEA_of0. exact (mfa0_trans v _ Mb M3 M4 MF3 MF4).
    - (* ======== the new length not 0: next + copy back, inf_leave ======== *)
      assert (Hnz : wrap32 (is_length s - copy) <> 0) by (rewrite wrap32_id by lia; lia).
      rewrite (proj2 (Z.eqb_neq _ _) Hnz). cbn [negb].
      pose proof (iex_updl M2 R2 FA S ZP fb) as W. do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W.
      specialize (W (is_length s) copy (I0 + ir_next r) (ir_have r) (ir_bits r) (ir_ret r mod 2 ^ 64)). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). do 2 (try iaA_feed1 W). iaA_feedq W.
      destruct W as (R3 & MS3 & E11 & E17 & E5 & E26 & Fr3).
      fold M3 in MS3. rewrite Ex1 in MS3.
      pose proof (lmemA_next v (mkW s1 c r) r1 M3 C HM3 eq_refl eq_refl eq_refl eq_refl ltac:(cbn [w_r]; lia)) as HMw.
      cbn [wset_r] in HMw.
      exists R3, (wbytes M3 (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))), pca_leave.
      split.
      { eapply mstepsF_trans; [exact MS1|]. eapply mstepsF_trans; [exact MS2 | exact MS3]. }
      apply (LEAVE s1 r1 R3 _ HMw HX1 SB1).
      + cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
        split; [iaA_keepr; repeat split; assumption|].
        split; [rewrite E1h; change (ir_hold r1) with (ir_hold r); change (ir_bits r1) with (ir_bits r);
                iaA_keepr; repeat split; assumption|].
        rewrite E26. change (ir_ret r1) with (ir_ret r). apply zw_neg_mod.
      + cbn [w_r]. apply MFRAMEA_of0.
        apply (mfa0_F v C); [exact MF3 | lia | rewrite length_Z_to_le_bytes'; cbn; lia].
  Qed.
End XC.

(** InflHdComA3.hc_sr_length_hA, word for word *)
Lemma ext_sr_length_hA : forall s, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.SRNGq s -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length s < 2 ^ 32.
Proof. intros s H. do 14 (destruct H as [_ H]). destruct H as [H _]. exact H. Qed.

(** my both InflGzExlA5's EXTRA core, which EXLEN / OS / TIME / FLAGS take as a hypothesis *)
Theorem arm_EXTRA_coreAT_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExlA5.arm_EXTRA_coreAT.
Proof.
  intros v RNG s c r Rb Mb TB C FP HD0 Hm HM HX HF HV H29 C512 HP N4.
  pose proof (InflA_LlLib.RGA_of_pinvc v _ HP N4) as RG. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_pinv HP.
  exact (ext_coreA v C RNG FP s c r Rb Mb HD0 Hm TB HM HX HF HV H29 C512 RG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzHcrc3.hc_sr_check s SR)
           (ext_sr_length_hA s SR)).
Qed.

(** EXTRA's arm with no gz_header, crc32's tables' shadow at its entry *)
Theorem arm_EXTRA_simAT_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtA0TN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXTRA.
Proof.
  intros v RNG w Rb Mb NPw TB HD0 C FP Hm HE HP. destruct w as [s c r]. cbn [w_s] in Hm.
  pose proof (NPw : 0 <= ir_next (w_r (mkW s c r))) as N4.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
  change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.arm_for ivar_16 (ca_flush v) EXTRA) with arm_EXTRA.
  destruct HE as (HM & HX & (HF & HV & _ & _) & C512 & H29).
  exact (arm_EXTRA_coreAT_ok v RNG s c r Rb Mb TB C FP HD0 Hm HM HX HF HV H29 C512 HP N4).
Qed.
Theorem arm_EXTRA_simAT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.arm_stmtA0T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXTRA.
Proof. exact (InflArmN6a.arm_stmtA0T_of_N EXTRA arm_EXTRA_simAT_N). Qed.
End FXG.
