











From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAStr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1LibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1LnA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1LnA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1ChA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1ChA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1ChA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1ChA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1ChA6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1ChA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma ck_s3_f : forall s c r1,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA4.ck_s3 s c r1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA4.ck_s3 s c r1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA4.ck_s3 s c r1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_havedict (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA4.ck_s3 s c r1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_havedict s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA4.ck_s3 s c r1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_back (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA4.ck_s3 s c r1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_back s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_self_blk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA4.ck_s3 s c r1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_self_blk s
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window_blk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA4.ck_s3 s c r1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window_blk s.
Proof. intros s c r1. unfold ck_s3, ck_s2. destruct (ck_upd s r1); repeat split; reflexivity. Qed.

Lemma ck_c3_f : forall s c r1,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_msg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA4.ck_c3 s c r1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_msg c /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA4.ck_c3 s c r1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input c.
Proof. intros s c r1. unfold ck_c3, ck_c2. destruct (ck_upd s r1); split; reflexivity. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma disp_CHECK : forall flush w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CHECK -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.dispatch OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush w = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_CHECK w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.
Lemma ick_A_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CHECK = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA1.ick_A. Proof. reflexivity. Qed.

Local Ltac mfw :=
  first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; left; lia]
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; left; lia]
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; right; lia] ].

Theorem arm_CHECK_simAT_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtATN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CHECK.
Proof.
  unfold InflArmN6a.arm_stmtATN. intros v RNG w R M NPw TABS C FP Hm HE PI.
  pose proof NPw as N4. unfold InflArmN6a.NPA in N4.
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_CHECK (ca_flush v) (mkW s c r) Hm).
  pose proof HE as (HM & HX & (HF & HV & H26 & H10) & C512 & _).
  pose proof (RGA_of_pinvc v _ PI N4) as RG.
  pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
  cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
  pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
  pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                              & HI0 & I47 & HNI & AmI).
  pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
  pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
  pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
  pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
  pose proof HX as (Xw & _ & _ & _ & _ & Xret & Xmsg & _). cbn [w_s w_c w_r] in Xw, Xret, Xmsg.
  assert (Hw8 : 0 <= is_wrap s < 8) by (destruct Xw as [[[A|A]|(A & _)]|[A|[A|[A|A]]]]; lia).
  clear Xw.
  pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
  apply LRNGq_iff in PL. destruct PL as (SR & CI & RI & _ & _).
  unfold SRNGq in SR. destruct SR as (_ & _ & _ & _ & Hf32 & _ & Hck & Htot & _).
  unfold CINV in CI. destruct CI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hob & _ & Htout & _).
  unfold RINV in RI. destruct RI as (_ & _ & _ & _ & _ & _ & _ & Hlo & Hop & _).
  assert (Hput : 0 <= ir_put r <= ca_NO v) by lia.
  pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
  pose proof (la_sc _ _ _ HM) as Msc.
  pose proof (ia_fs v _ _ 400 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
  pose proof (ia_fs v _ _ 504 _ HM ltac:(unfold ia_fslots; ia_inl)) as C504.
  rewrite ShadowSym.shadow_of_div in C504.
  pose proof (ia_fs v _ _ 488 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488.
  pose proof (isl_wrap s6a_segs IA_LENFIX IA_DISTFIX _ (ca_S v) _ _ Msc) as C16. cbn [is_wrap iset_head w_s] in C16.
  pose proof (la_nextc _ _ _ HM) as C536. cbn [w_r] in C536.
  pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.


  assert (HXg : forall s' c' r', is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_flags s' = is_flags s ->
                 is_havedict s' = is_havedict s -> live_modeA (is_mode s') -> bk_okA (is_mode s') (is_back s') ->
                 is_mode s' <> FLAGS -> ir_in r' = ir_in r -> - 2 ^ 31 <= ir_ret r' < 2 ^ 31 -> -1 <= ic_msg c' <= 27 ->
                 LXA v (mkW s' c' r')).
  { intros s' c' r' E1 E2 Ef Eh Hl Hb Nf Ei Hr Hmg.
    pose proof HX as HX'. unfold LXA in HX' |- *. cbn [w_s w_c w_r] in HX' |- *.
    destruct HX' as (Xwrap & (Xwb & Xwn) & Xlive & Xflags & Xin & Xret' & Xmsg' & Xhd & Xbk & Xfg).
    rewrite E1, E2, Ef, Eh, Ei.
    split; [exact Xwrap|].
    split; [split; [destruct Xwb as [(_ & [Mh|Mb]) | W8];
                    [rewrite Hm in Mh; unfold CHECK, HEAD in Mh; lia | rewrite Hm in Mb; unfold CHECK, BAD in Mb; lia
                    | right; exact W8]
                   | exact Xwn]|].
    split; [exact Hl|].
    split; [destruct Xflags as [X|[(_ & [Mh|Mb] & _)|X]];
            [left; exact X | rewrite Hm in Mh; unfold CHECK, HEAD in Mh; lia
            | rewrite Hm in Mb; unfold CHECK, BAD in Mb; lia | right; right; exact X]|].
    split; [exact Xin|]. split; [exact Hr|]. split; [exact Hmg|]. split; [exact Xhd|]. split; [exact Hb|].
    intros X. contradiction. }
  destruct (Z.eq_dec (is_wrap s) 0) as [W0|W0].
  {
    rewrite (arm_CHECK_nw s c r W0).
    destruct (ick_nw M R (fa_ofA (ca_sp v)) (ca_S v) (is_wrap s) (ca_I0 v + ir_next r) (ir_bits r) (ir_have r) RNG
                F9 F21 F15 V5 V17 HFA HFAa HS HSa Hw8 ltac:(lia) ltac:(lia) ltac:(lia) DS AmS AmF Zs C400 C16 C536 C504
                C488 ltac:(intros y Hy; apply MS; lia) FpF FpS FpSs W0)
      as (R1 & MS1 & FR1).
    pose proof (lmemA_upd_mode v (mkW s c r) M LENGTH C HM Hput) as K1. cbn [wset_s w_s] in K1.
    destruct (length_core v C RNG FP (mkW s c r) M (iset_mode s LENGTH) c r R1 _ K1
                ltac:(apply (HXg (iset_mode s LENGTH) c r);
                      cbn [iset_mode is_wrap is_wbits is_flags is_havedict is_mode is_back]; try reflexivity;
                      try assumption;
                      [unfold live_modeA, LENGTH, SYNC; lia
                      | unfold bk_okA, LENGTH, LENEXT, DIST; split; intros E; discriminate E
                      | unfold LENGTH, FLAGS; discriminate])
                RG eq_refl
                ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                ltac:(unfold LVARSA; cbv zeta; cbn [w_r]; iaA_keepr; repeat split; assumption)
                ltac:(cbn [w_s]; unfold same_blocksA; cbn [iset_mode is_self_blk is_window_blk is_wbits];
                      repeat split; reflexivity)
                ltac:(cbn [w_r]; mfw) eq_refl)
      as (R2 & M2 & pc2 & MS2 & POST).
    exists R2, M2, pc2. split; [rewrite ick_A_eq; exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact POST]. }

  destruct (ick_nb v C RNG FP s c r R M HM HF HV RG Hw8 W0)
    as (R1 & r1 & [(HN & MS1 & HH) | (HN & MS1 & LR)] & Ep & Eo & Er & Ei & El).
  2:{
    rewrite (arm_CHECK_leave s c r (mkW s c r1) W0 HN).
    pose proof (lmemA_next v (mkW s c r) r1 M C HM Ep Eo Er El Hput) as HML. cbn [wset_r] in HML.
    exists R1, (wbytes M (zw (fa_ofA (ca_sp v) + 536)) (Z_to_le_bytes 8 (ca_I0 v + ir_next r1))), pca_leave.
    split; [rewrite ick_A_eq; exact MS1|].
    cbn [arm_postA]. split; [reflexivity|].
    split; [| cbn [w_r]; rewrite Ep; mfw].
    unfold loop_postA. cbv beta iota.
    split; [exists (ir_ret r1); cbn [InflCallC.lfix wset_r w_r]; destruct r1; exact HML|].
    split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
    split; [apply same_blocksA_refl | exact LR]. }
  rewrite (arm_CHECK_go s c r r1 W0 HN).
  pose proof HH as (HF1 & G20 & G23 & G25 & G26 & G13 & G22 & RG1 & B32).
  cbn [w_r] in G20, G23, G25, G26, B32.
  pose proof RG1 as (Rn1 & Rh1 & Rnh1 & Rb1 & Rhold1 & Rlf1 & Rput1 & Rin1).
  cbn [w_s w_c w_r] in Rn1, Rh1, Rnh1, Rb1, Rhold1, Rlf1, Rput1, Rin1.
  assert (Hput1 : 0 <= ir_put r1 <= ca_NO v) by lia.
  pose proof (lmemA_rset v (mkW s c r) (irset_next r1 (ir_next r)) M HM eq_refl Ep Eo Er El) as HM1.
  cbn [wset_r] in HM1.
  destruct (ck_mid v C RNG FP s c r1 (ir_next r) R1 M HM1 TABS HH Hw8 Hf32 Hck Htot Htout
              ltac:(rewrite Eo, El; lia) ltac:(rewrite Eo, El, Ep; lia) Hob)
    as (R4 & M4 & MS4 & HM4 & Hck3 & HF4 & D20 & D23 & D25 & D13 & D26 & MF4).

  pose proof (ck_s3_f s c r1) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  pose proof (ck_c3_f s c r1) as (Q9 & Q10).
  set (s3 := ck_s3 s c r1) in *. set (c3 := ck_c3 s c r1) in *.
  pose proof HF4 as (E2 & E8 & E9 & E18 & E21 & E27 & E24 & E15 & E3 & E4 & E1).

  pose proof (la_sh _ _ _ HM4) as (Zs4 & Zz4 & _).
  pose proof (la_sc _ _ _ HM4) as Msc4.
  pose proof (isl_flags s6a_segs IA_LENFIX IA_DISTFIX _ (ca_S v) _ _ Msc4) as CF4. cbn [is_flags iset_head w_s] in CF4.
  rewrite Q3 in CF4.
  assert (CF32 : cell s6a_segs M4 (ca_S v + 28) 4 (is_flags s mod 2 ^ 32))
    by (eapply cell_mod; [exact CF4 | cbn; rewrite Z.mod_mod by lia; reflexivity]).
  pose proof (isl_check s6a_segs IA_LENFIX IA_DISTFIX _ (ca_S v) _ _ Msc4) as CK4. cbn [is_check iset_head w_s] in CK4.
  pose proof (ia_fs v _ _ 352 _ HM4 ltac:(unfold ia_fslots; ia_inl)) as C352'.
  pose proof (ia_fs v _ _ 224 _ HM4 ltac:(unfold ia_fslots; ia_inl)) as C224'.
  pose proof (ia_fs v _ _ 504 _ HM4 ltac:(unfold ia_fslots; ia_inl)) as C504'.
  rewrite ShadowSym.shadow_of_div in C504'.
  pose proof (ia_fs v _ _ 488 _ HM4 ltac:(unfold ia_fslots; ia_inl)) as C488'.
  pose proof (la_leftc _ _ _ HM4) as C496'. cbn [w_r ir_left irset_next] in C496'.
  pose proof (la_map_f _ _ _ HM4) as MF4'. unfold mapped in MF4'.
  pose proof (la_map_S _ _ _ HM4) as MS4'. unfold mapped in MS4'.
  pose proof (la_map_Z _ _ _ HM4) as MZ4'. unfold mapped in MZ4'.
  assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
    by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
  assert (SB3 : forall m, same_blocksA s (iset_mode s3 m)).
  { intros m. unfold same_blocksA. cbn [iset_mode is_self_blk is_window_blk is_wbits]. rewrite Q7, Q8, Q2.
    repeat split; reflexivity. }
  set (r3 := ck_r3 r1).
  set (r4 := irset_bits (irset_hold r3 0) 0).

  assert (OKK : forall R5,
             mstepsF s6a_segs RNG (mkst R1 (zw ick_X) M s6a_rom)
               (mkst R5 (zw ick_L)
                  (ck_memOK (fa_ofA (ca_sp v)) (ca_S v) (ca_I0 v + ir_next r1) (ir_left r1) M4) s6a_rom) ->
             getr R5 23 = zw 0 -> getr R5 5 = zw 0 -> getr R5 17 = zw (ir_have r1) ->
             (forall q, reg_in q [5; 10; 11; 12; 13; 17; 23]%bv = false -> getr R5 q = getr R4 q) ->
             exists R' M' pc',
               mstepsF s6a_segs RNG (mkst R (zw (pca_arm CHECK)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
               /\ arm_postA v (mkW s c r) M (arm_LENGTH (mkW (iset_mode s3 LENGTH) c3 r4)) R' M' pc').
  { intros R5 MS5 E23 E5 E17 FR5.
    pose proof (lmemA_next v (mkW s3 c3 (irset_next r1 (ir_next r))) r1 M4 C HM4 eq_refl eq_refl eq_refl eq_refl
                  ltac:(cbn; lia)) as K0.
    cbn [wset_r] in K0.
    pose proof (lmemA_out v (mkW s3 c3 r1) (ir_left r1) _ C K0 ltac:(cbn; lia)) as K1.
    cbn [wset_r w_r] in K1.
    pose proof (lmemA_upd_mode v (mkW s3 c3 (irset_out r1 (ir_left r1))) _ LENGTH C K1 ltac:(cbn; lia)) as K2.
    cbn [wset_s w_s] in K2.
    pose proof (lmemA_rset v _ r4 _ K2 eq_refl eq_refl eq_refl eq_refl eq_refl) as K3.
    cbn [wset_r] in K3.
    assert (RG4 : RGA v (mkW (iset_mode s3 LENGTH) c3 r4)).
    { unfold RGA. cbv zeta. subst r4 r3. unfold ck_r3.
      cbn [w_r w_c irset_bits irset_hold irset_out ir_next ir_have ir_bits ir_hold ir_left ir_put ic_input].
      rewrite Q10.
      refine (conj Rn1 (conj Rh1 (conj Rnh1 (conj _ (conj _ (conj Rlf1 (conj Rput1 Rin1)))))));
        change (2 ^ 0) with 1; lia. }
    destruct (length_core v C RNG FP (mkW s c r) M (iset_mode s3 LENGTH) c3 r4 R5 _ K3
                (HXg (iset_mode s3 LENGTH) c3 r4
                       ltac:(cbn [iset_mode is_wrap]; exact Q1) ltac:(cbn [iset_mode is_wbits]; exact Q2)
                       ltac:(cbn [iset_mode is_flags]; exact Q3) ltac:(cbn [iset_mode is_havedict]; exact Q4)
                       ltac:(cbn [iset_mode is_mode]; unfold live_modeA, LENGTH, SYNC; lia)
                       ltac:(cbn [iset_mode is_mode]; unfold bk_okA, LENGTH, LENEXT, DIST; split; intros E; discriminate E)
                       ltac:(cbn [iset_mode is_mode]; unfold LENGTH, FLAGS; discriminate)
                       ltac:(subst r4 r3; unfold ck_r3; cbn; exact Ei)
                       ltac:(subst r4 r3; unfold ck_r3; cbn; rewrite Er; exact Xret)
                       ltac:(rewrite Q9; exact Xmsg))
                RG4
                ltac:(cbn [iset_mode is_mode]; reflexivity)
                ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                ltac:(unfold LVARSA; cbv zeta; subst r4 r3; unfold ck_r3;
                      cbn [w_r ir_next ir_have ir_hold ir_bits ir_left irset_bits irset_hold irset_out];
                      repeat split; assumption)
                ltac:(cbn [w_s]; apply SB3)
                ltac:(cbn [w_r]; subst r4 r3; unfold ck_r3; cbn [ir_put irset_bits irset_hold irset_out]; rewrite <- Ep;
                      eapply MFRAMEA_trans; [exact MF4|]; unfold ck_memOK; do 2 (eapply MFRAMEA_trans; [| mfw]); mfw)
                ltac:(subst r4 r3; unfold ck_r3; cbn [w_r ir_put irset_bits irset_hold irset_out]; exact Ep))
      as (R6 & M6 & pc6 & MS6 & POST).
    exists R6, M6, pc6. split; [| exact POST].
    rewrite ick_A_eq.
    exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS6)). }

  assert (BADK : forall R5,
             mstepsF s6a_segs RNG (mkst R1 (zw ick_X) M s6a_rom)
               (mkst R5 (zw ihd_D)
                  (ck_memBAD (fa_ofA (ca_sp v)) (ca_S v) (ca_ZP v) (ca_I0 v + ir_next r1) (ir_left r1) M4) s6a_rom) ->
             getr R5 17 = zw (ir_have r1) -> getr R5 5 = zw (ir_bits r1) ->
             (forall q, reg_in q [5; 10; 11; 12; 13; 17]%bv = false -> getr R5 q = getr R4 q) ->
             exists R' M' pc',
               mstepsF s6a_segs RNG (mkst R (zw (pca_arm CHECK)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
               /\ arm_postA v (mkW s c r) M
                    (ARun tt (mkW (iset_mode s3 BAD) (icset_msg c3 MSG_incorrect_data_check) r3)) R' M' pc').
  { intros R5 MS5 E17 E5 FR5.
    assert (OK : MsgA.msgA_ok MSG_incorrect_data_check AddrAStr.d_inflate__str_17)
      by (right; vm_compute; repeat (first [left; reflexivity | right])).
    pose proof (lmemA_msg v (mkW s3 c3 (irset_next r1 (ir_next r))) M4 MSG_incorrect_data_check
                  AddrAStr.d_inflate__str_17 C HM4 ltac:(cbn; lia) OK) as K1.
    unfold wset_c in K1. cbn [w_s w_c w_r] in K1.
    pose proof (lmemA_upd_mode v _ _ BAD C K1 ltac:(cbn; lia)) as K2. unfold wset_s in K2. cbn [w_s w_c w_r] in K2.
    pose proof (lmemA_next v _ r1 _ C K2 eq_refl eq_refl eq_refl eq_refl ltac:(cbn; lia)) as K3.
    unfold wset_r in K3. cbn [w_s w_c w_r] in K3.
    pose proof (lmemA_out v _ (ir_left r1) _ C K3 ltac:(cbn; lia)) as K4. unfold wset_r in K4. cbn [w_s w_c w_r] in K4.
    assert (HXb : LXA v (mkW (iset_mode s3 BAD) (icset_msg c3 MSG_incorrect_data_check) r3)).
    { apply (LXA_hbad v s3 c3 _ MSG_incorrect_data_check); [| unfold MSG_incorrect_data_check; lia].
      apply HXg; try assumption.
      + rewrite Q5, Hm. unfold live_modeA, CHECK, SYNC. lia.
      + rewrite Q5, Q6, Hm. unfold bk_okA, CHECK, LENEXT, DIST. split; intros E; discriminate E.
      + rewrite Q5, Hm. unfold CHECK, FLAGS. discriminate.
      + subst r3. unfold ck_r3. cbn. rewrite Er. exact Xret.
      + rewrite Q9. exact Xmsg. }
    subst r3. unfold ck_r3 in *.

    destruct (ia_head_entry v C RNG (mkW (iset_mode s3 BAD) (icset_msg c3 MSG_incorrect_data_check)
                                         (irset_out r1 (ir_left r1))) R5 _ FP K4 HXb
                ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                ltac:(cbn [w_r ir_have irset_out]; exact E17)
                ltac:(cbn [w_r ir_hold irset_out]; iaA_keepr; exact D23)
                ltac:(cbn [w_r ir_bits irset_out]; exact E5)
                ltac:(cbn [w_s is_mode iset_mode]; unfold HEAD, BAD, MEM; lia)
                ltac:(cbn [w_r ir_put irset_out]; lia) ltac:(cbn [w_r ir_next irset_out]; lia))
      as (R6 & M6 & MS6 & HE6 & MF6).
    cbn [w_s w_r is_mode iset_mode ir_put irset_out] in MS6, MF6.
    exists R6, M6, (pca_arm BAD).
    split; [rewrite ick_A_eq;
            exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS6))|].
    cbn [arm_postA w_s w_r is_mode iset_mode ir_put irset_out]. split; [reflexivity|]. split; [exact HE6|].
    split; [apply SB3|].
    rewrite <- Ep. eapply MFRAMEA_trans; [exact MF4|]. eapply MFRAMEA_trans; [| exact MF6].
    unfold ck_memBAD. do 3 (eapply MFRAMEA_trans; [| mfw]). mfw. }

  assert (Hl1 : 0 <= ir_left r1 < 2 ^ 31) by lia.
  assert (WF4 : forall y : word, fa_ofA (ca_sp v) + 424 <= bv_unsigned y < fa_ofA (ca_sp v) + 432 -> M4 y <> None)
    by (intros y Hy; apply MF4'; lia).
  assert (WF4b : forall y : word, fa_ofA (ca_sp v) + 536 <= bv_unsigned y < fa_ofA (ca_sp v) + 544 -> M4 y <> None)
    by (intros y Hy; apply MF4'; lia).
  assert (WS4 : forall y : word, ca_S v <= bv_unsigned y < ca_S v + 7176 -> M4 y <> None)
    by (intros y Hy; apply MS4'; lia).
  assert (WZ4 : forall y : word, ca_ZP v + 48 <= bv_unsigned y < ca_ZP v + 56 -> M4 y <> None)
    by (intros y Hy; apply MZ4'; lia).
  assert (Hfm : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
  destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [W4|W4].
  { assert (EW : (Z.land (is_wrap s) 4 =? 0) = true) by (apply Z.eqb_eq; exact W4). rewrite EW in MS4.
    assert (EB : ck_bad s c r1 = false) by (unfold ck_bad; rewrite W4; reflexivity).
    rewrite EB.
    destruct (ick_c0 M4 R4 (fa_ofA (ca_sp v)) (ca_S v) (ca_ZP v) (ca_I0 v + ir_next r1) (ir_hold r1) (ir_have r1)
                (ir_bits r1) (is_flags s mod 2 ^ 32) (is_check s3) (ir_left r1) RNG
                E9 E21 D13 E15 D26 D20 D25 D23 HFA HFAa HS HSa HZ HZa ltac:(lia) Hh64 ltac:(lia) ltac:(lia) Hfm Hck3 Hl1
                DS DZS DZF AmS AmZ AmF Zs4 Zz4 CF32 C352' CK4 C224' C496' C504' C488' WF4 WF4b WS4 WZ4
                FpF FpS FpSs FpZ FpZs)
      as (R5 & MS5 & E23 & E5 & E17 & FR5).
    exact (OKK R5 (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5) E23 E5 E17
             ltac:(intros q Hq; apply FR5; eapply reg_in_sub; [| exact Hq]; reflexivity)). }
  assert (EW : (Z.land (is_wrap s) 4 =? 0) = false) by (apply Z.eqb_neq; exact W4). rewrite EW in MS4.
  destruct (Z.eq_dec (is_flags s) 0) as [F0|F0].
  -
    assert (Fz : is_flags s mod 2 ^ 32 = 0) by (rewrite F0; reflexivity).
    assert (EV : ck_v s r1 = ZSWAP32 (ir_hold r1)) by (unfold ck_v; rewrite F0; reflexivity).
    destruct (Z.eq_dec (ZSWAP32 (ir_hold r1)) (is_check s3)) as [Ev|Ev].
    + assert (EB : ck_bad s c r1 = false).
      { unfold ck_bad. fold s3. rewrite EV, Ev, Z.eqb_refl. apply andb_false_r. }
      rewrite EB.
      destruct (ick_cz M4 R4 (fa_ofA (ca_sp v)) (ca_S v) (ca_ZP v) (ca_I0 v + ir_next r1) (ir_hold r1) (ir_have r1)
                  (ir_bits r1) (is_flags s mod 2 ^ 32) (is_check s3) (ir_left r1) RNG
                  E9 E21 D13 E15 D26 D20 D25 D23 HFA HFAa HS HSa HZ HZa ltac:(lia) Hh64 ltac:(lia) ltac:(lia) Hfm Hck3
                  Hl1 DS DZS DZF AmS AmZ AmF Zs4 Zz4 CF32 C352' CK4 C224' C496' C504' C488' WF4 WF4b WS4 WZ4
                  FpF FpS FpSs FpZ FpZs Fz Ev)
        as (R5 & MS5 & E23 & E5 & E17 & FR5).
      exact (OKK R5 (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5) E23 E5 E17 FR5).
    + assert (EB : ck_bad s c r1 = true).
      { unfold ck_bad. fold s3. rewrite EV, (proj2 (Z.eqb_neq _ _) Ev), (proj2 (Z.eqb_neq _ _) W4). reflexivity. }
      rewrite EB.
      destruct (ick_czb M4 R4 (fa_ofA (ca_sp v)) (ca_S v) (ca_ZP v) (ca_I0 v + ir_next r1) (ir_hold r1) (ir_have r1)
                  (ir_bits r1) (is_flags s mod 2 ^ 32) (is_check s3) (ir_left r1) RNG
                  E9 E21 D13 E15 D26 D20 D25 D23 HFA HFAa HS HSa HZ HZa ltac:(lia) Hh64 ltac:(lia) ltac:(lia) Hfm Hck3
                  Hl1 DS DZS DZF AmS AmZ AmF Zs4 Zz4 CF32 C352' CK4 C224' C496' C504' C488' WF4 WF4b WS4 WZ4
                  FpF FpS FpSs FpZ FpZs Fz Ev)
        as (R5 & MS5 & E17 & E5 & FR5).
      exact (BADK R5 (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5) E17 E5 FR5).
  -
    assert (Fn : szwrap 32 (is_flags s mod 2 ^ 32) mod 2 ^ 64 <> 0).
    { rewrite szwrap_mod by lia. rewrite szwrap32_small by lia.
      destruct (Z_lt_le_dec (is_flags s) 0) as [Fl|Fp].
      - rewrite <- (Z.mod_unique (is_flags s) (2 ^ 64) (-1) (is_flags s + 2 ^ 64)) by lia. lia.
      - rewrite Z.mod_small by lia. exact F0. }
    assert (EV : ck_v s r1 = ir_hold r1) by (unfold ck_v; rewrite (proj2 (Z.eqb_neq _ _) F0); reflexivity).
    destruct (Z.eq_dec (ir_hold r1) (is_check s3)) as [Ev|Ev].
    + assert (EB : ck_bad s c r1 = false).
      { unfold ck_bad. fold s3. rewrite EV, Ev, Z.eqb_refl. apply andb_false_r. }
      rewrite EB.
      destruct (ick_cf M4 R4 (fa_ofA (ca_sp v)) (ca_S v) (ca_ZP v) (ca_I0 v + ir_next r1) (ir_hold r1) (ir_have r1)
                  (ir_bits r1) (is_flags s mod 2 ^ 32) (is_check s3) (ir_left r1) RNG
                  E9 E21 D13 E15 D26 D20 D25 D23 HFA HFAa HS HSa HZ HZa ltac:(lia_nd) Hh64 ltac:(lia_nd) ltac:(lia_nd) Hfm Hck3
                  Hl1 DS DZS DZF AmS AmZ AmF Zs4 Zz4 CF32 C352' CK4 C224' C496' C504' C488' WF4 WF4b WS4 WZ4
                  FpF FpS FpSs FpZ FpZs Fn Ev)
        as (R5 & MS5 & E23 & E5 & E17 & FR5).
      exact (OKK R5 (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5) E23 E5 E17 FR5).
    + assert (EB : ck_bad s c r1 = true).
      { unfold ck_bad. fold s3. rewrite EV, (proj2 (Z.eqb_neq _ _) Ev), (proj2 (Z.eqb_neq _ _) W4). reflexivity. }
      rewrite EB.
      destruct (ick_cfb M4 R4 (fa_ofA (ca_sp v)) (ca_S v) (ca_ZP v) (ca_I0 v + ir_next r1) (ir_hold r1) (ir_have r1)
                  (ir_bits r1) (is_flags s mod 2 ^ 32) (is_check s3) (ir_left r1) RNG
                  E9 E21 D13 E15 D26 D20 D25 D23 HFA HFAa HS HSa HZ HZa ltac:(lia_nd) Hh64 ltac:(lia_nd) ltac:(lia_nd) Hfm Hck3
                  Hl1 DS DZS DZF AmS AmZ AmF Zs4 Zz4 CF32 C352' CK4 C224' C496' C504' C488' WF4 WF4b WS4 WZ4
                  FpF FpS FpSs FpZ FpZs Fn Ev)
        as (R5 & MS5 & E17 & E5 & FR5).
      exact (BADK R5 (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5) E17 E5 FR5).
Qed.
Theorem arm_CHECK_simAT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.arm_stmtAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CHECK.
Proof. exact (InflArmN6a.arm_stmtAT_of_N CHECK arm_CHECK_simAT_N). Qed.
End FXG.
