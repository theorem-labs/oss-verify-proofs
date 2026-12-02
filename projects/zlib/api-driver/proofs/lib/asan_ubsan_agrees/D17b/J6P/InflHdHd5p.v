(*         P2-E13: J6U/InflHdHd5.v ported to the plain image by renames (                  ), then P's HEAD pcs
   (                    entry + 0x198, hd_to_c18, the head store + 0xc18 .. + 0xc28). *)
(*           (E13 remainder,           's piece of                  ): the HEAD arm with a gz_header,
   harm_HEAD_sim : harm_stmt HEAD. E12's arm_HEAD_sim case for case: raw (head_raw) and NEEDBITS's leave store nothing;
   the gzip header (hd_gz_ok_h) stores nothing; past the gzip test the machine stores head->done = -1 (hdh_pre,
   + 0x1044 .. + 0x1060) and E12's walks run from + 0x1060 on that memory (hdz_bad0 / hdz_B); harm_post_of puts the
   header store back under MFRAMEH. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import IS6hp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Callee6cp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflA_Head3ap InflA_Head3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzHd3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzHcrc3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd5p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdHcrcMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdHdMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdHd2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdHd3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdHd4p.
Import InflA_Head3ap.InflA_Head1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** head_B's results keep the head field and put *)
Lemma hdh_headB_head : forall s c r1, is_head (w_s (ares_w (head_B (mkW s c r1)))) = is_head s.
Proof.
  intros s c r1. unfold head_B. cbn [w_s w_c w_r].
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn [ares_w w_s]; destruct s; reflexivity.
Qed.
Lemma hdh_headB_put : forall s c r1, ir_put (w_r (ares_w (head_B (mkW s c r1)))) = ir_put r1.
Proof.
  intros s c r1. unfold head_B. cbn [w_s w_c w_r].
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn [ares_w w_r]; destruct r1; reflexivity.
Qed.
Lemma hctx6_done : forall v hb g d, hctx6 v hb g -> hctx6 v hb (gzh_set_done g d).
Proof. intros v hb g d H. apply (hctx6_same v hb g); try reflexivity; exact H. Qed.

Section ArmHEADh.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis CRCN : crc32_null_run6pj ROM.

  Lemma dispatch_h_HEAD : forall v s c r g, is_mode s = HEAD ->
    dispatch_h ivar_16 (cv_flush v) (whd (mkW s c r) (cv_hd v), g) = harm_HEAD ivar_16 (mkW (iset_head s (cv_hd v)) c r, g).
  Proof.
    intros v s c r g Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
    replace (is_mode (iset_head s (cv_hd v))) with HEAD by (destruct s; cbn in *; symmetry; exact Hm).
    reflexivity.
  Qed.

  Theorem harm_HEAD_sim : harm_stmt HEAD.
  Proof.
    intros v w R M hb g C Hhd HC Hmode HE HP HR. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_h_HEAD by exact Hmode.
    change (arm6p_pc HEAD) with (addr! (AddrP.f_inflate + 0x198)).
    destruct HE as (HM & HRC & HX & (HF & HV & GB8)).
    arm_begin C HM HRC HX HF HV HP.
    pose proof (hc_sr_head s SR) as Hh0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    destruct (Z.eq_dec (is_wrap s) 0) as [Xw0 | Xwn0].
    { (* raw *)
      rewrite (harm_HEAD_raw_h s c r g (cv_hd v) Xw0).
      destruct (head_raw v C s c r R M Hmode Xw0 HM HRC HX HF HV RI CI) as (R' & M' & pc' & Hms & HP').
      exists R', M', pc'. split; [exact Hms|].
      exact (harm_post_of0 v hb g (mkW s c r) (ARun tt (mkW (iset_mode s TYPEDO) c r)) M R' M' pc' HC
               ltac:(cbn; destruct s; exact Hh0) ltac:(cbn; lia) ltac:(cbn; lia) HR HP'). }
    assert (Hwc : is_wrap s = 1 \/ is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7).
    { clear - Xwrap Xwn0. destruct Xwrap as [[[E|E] | (E & _)] | [E|[E|[E|E]]]]; rewrite E in *; clear - Xwn0; tauto || lia. }
    assert (Hw : 0 < is_wrap s < 8) by (clear - Hwc; lia).
    pose proof (head_need v C s c r R M Hw HM HRC HF HV RI CI) as HN.
    destruct (NEEDBITS 16 (mkW s c r)) as [[] w1 | w1 | rc w1] eqn:EN; [| | destruct HN].
    - destruct HN as (r1 & R1 & -> & Hms1 & HJE & RI1 & S5 & Hb16).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      pose proof RI1 as RI1'. unfold RINV in RI1'. destruct RI1' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Rb1 & Rh1).
      assert (WBR : is_wbits s = 0 \/ 8 <= is_wbits s <= 23) by (destruct Xwbits as ([(E & _) | E] & _); [left; exact E | right; exact E]).
      assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]).
      assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | exact Q5]).
      assert (HX1 : LX v (mkW s c r1)).
      { apply (LX_step v s c r s c r1 HX); try reflexivity; [exact Xlive | | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
        destruct Xflags as [X0 | [(X1 & XM & XO) | [(_ & Xr0) | Xg4]]]; [left; exact X0 | right; left | exfalso; exact (Xwn0 Xr0)
          | right; right; right; exact Xg4].
        split; [exact X1|]. split; [exact XM|]. rewrite Q2, Q4. exact XO. }
      assert (Hput1 : 0 <= ir_put r1 <= cv_NO v) by (rewrite Q1; exact Hput).
      assert (Hgz : (Z.land (is_wrap s) 2 <> 0 /\ ir_hold r1 = 35615) \/ (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615)).
      { destruct (Z.eq_dec (Z.land (is_wrap s) 2) 0) as [E|E]; [right; left; exact E|].
        destruct (Z.eq_dec (ir_hold r1) 35615) as [E2|E2]; [left; split; assumption | right; right; exact E2]. }
      destruct Hgz as [(W2 & H35) | Hng].
      + (* the gzip header: no header store *)
        rewrite (harm_HEAD_gz_h s c r g (cv_hd v) r1 Hw W2 EN H35).
        destruct (hd_gz_ok_h ROM ROMok CRC CRCN v s c r1 R1 M C Hmode Hw W2 H35 HM1 HRC1 HX1 HJE RI1) as (R' & M' & pc' & Hms2 & HP2).
        exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
        apply (harm_post_of0 v hb g (mkW s c r) (ARun tt (mkW (iset_mode (hd_gz s) FLAGS) c (irset_bits (irset_hold r1 0) 0))) M R' M' pc'
                 HC ltac:(cbn; unfold hd_gz; destruct (is_wbits s =? 0); destruct s; exact Hh0) ltac:(cbn; lia)
                 ltac:(cbn; destruct r1; cbn in *; lia) HR).
        apply (arm_post_rebase v _ c r c r1); [symmetry; exact Q1 | exact HP2].
      + (* past the gzip test: + 0xc18 .. + 0xc28 stores head->done = -1 *)
        destruct (hd_to_c18 v C s c r1 R1 M Hw Hng HM1 RI1 HJE) as (R2 & Hms2 & HJE2).
        destruct (hdh_pre v C s c r1 R2 M hb g Hhd HR ltac:(lia) HM1 RI1 HJE2) as (R3 & Hms3 & HJE3).
        destruct (hdh_mem v C s c r1 M hb g HC HR HM1 HRC1 Hput1) as (HMd & HRCd & HRd & Ed & Gd).
        set (Md := wbytes M (zw (cv_hd v + 72)) (Z_to_le_bytes 4 (-1))) in *.
        destruct (Z.eq_dec (Z.land (is_wrap s) 1) 0) as [W10 | W11].
        * (* an even wrap: BAD *)
          assert (Hw26 : is_wrap s = 2 \/ is_wrap s = 6).
          { clear - Hwc W10. destruct Hwc as [E|[E|[E|[E|[E|E]]]]]; rewrite E in *; first [exfalso; cbv in W10; discriminate W10 | left; reflexivity | right; reflexivity]. }
          rewrite (harm_HEAD_bad0_h s c r g (cv_hd v) Hhd r1 Hw W10 Hng EN).
          destruct (hdz_bad0 v C s c r1 R3 Md Hmode Hw26 HMd HRCd HX1 HJE3 RI1) as (R' & M' & pc' & Hms4 & HP4).
          exists R', M', pc'. split.
          { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3 | exact Hms4]. }
          apply (harm_post_of v hb g (gzh_set_done g (-1)) (mkW s c r)
                   (ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_incorrect_header_check) r1)) M Md R' M' pc'
                   (hctx6_done v hb g (-1) HC) ltac:(cbn; destruct s; exact Hh0) ltac:(cbn; lia) ltac:(cbn; lia) Ed Gd HRd);
            [| exact (NOCLR_refl g)].   (* F3 *)
          apply (arm_post_rebase v _ c r c r1); [symmetry; exact Q1 | exact HP4].
        * (* an odd wrap: the zlib header *)
          assert (Hw4 : is_wrap s = 1 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 7).
          { clear - Hwc W11. destruct Hwc as [E|[E|[E|[E|[E|E]]]]]; rewrite E in *;
              first [exfalso; apply W11; reflexivity | left; reflexivity | right; left; reflexivity | right; right; left; reflexivity | right; right; right; reflexivity]. }
          rewrite (harm_HEAD_run_h s c r g (cv_hd v) Hhd r1 Hw4 Hng EN ltac:(clear - Hb16 Rb1; lia) Rh1).
          destruct (hdz_B v C s c r1 R3 Md Hmode Hw4 WBR HMd HRCd HX1 HJE3 RI1 CI Hb16) as (R' & M' & pc' & Hms4 & HPOST).
          exists R', M', pc'. split.
          { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3 | exact Hms4]. }
          apply (harm_post_of v hb g (gzh_set_done g (-1)) (mkW s c r) (head_B (mkW s c r1)) M Md R' M' pc'
                   (hctx6_done v hb g (-1) HC) ltac:(rewrite hdh_headB_head; exact Hh0) ltac:(cbn; lia)
                   ltac:(rewrite hdh_headB_put; lia) Ed Gd HRd); [| exact (NOCLR_refl g)].   (* F3 *)
          apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HPOST].
    - destruct HN as (r1 & R1 & -> & Hms1 & HL1 & RI1 & S5).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      rewrite (harm_HEAD_leave_h s c r g (cv_hd v) _ Hw EN).
      exists R1, M, pc6p_leave. split; [exact Hms1|].
      apply (harm_post_of0 v hb g (mkW s c r) (ALeave (mkW s c r1)) M R1 M pc6p_leave HC Hh0 ltac:(cbn; lia)
               ltac:(cbn; rewrite Q1; lia) HR).
      cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
      split; [apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]|].
      split; [| split; [apply same_blocks_refl | exact HL1]].
      apply (LX_step v s c r s c r1 HX); try reflexivity; [exact Xlive | | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
      destruct Xflags as [X0 | [(X1 & XM & XO) | [(_ & Xr0) | Xg4]]]; [left; exact X0 | right; left | exfalso; exact (Xwn0 Xr0)
        | right; right; right; exact Xg4].
      split; [exact X1|]. split; [exact XM|]. rewrite Q2, Q4. exact XO.
  Qed.
End ArmHEADh.
End FXG.
