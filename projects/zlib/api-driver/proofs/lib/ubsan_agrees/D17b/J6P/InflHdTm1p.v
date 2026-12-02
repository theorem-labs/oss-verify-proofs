(*            (P2-E13,           ): the P twin of                 (          , E13), from        's rename draft
   (                  ): TIME's tail with a gz_header (cv_hd v = H <> 0) on the dsl plain image. + 0xd70 loads head and
   stores head->time = hold (`sd s6, 8(a2)`, + 0xd78), no alignment check and no reload, and joins        's path
   (InflGzTm2p) at + 0xd7c (tmh_head); from there InflGzTm2p's two tails, restarted at + 0xd7c (tmh_tail_off,
   tmh_tc_call). TLJE (P's LFIX) holds throughout. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import IS6hp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflA_Check1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzHcrc2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzExt1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzCom1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzCom2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzCrcBp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzOs1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzOs2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzTm1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzTm2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd2p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(** a header field [H + o, H + o + n) apart from the frame slot 136(sp) a tail reloads flush from *)
Lemma hfield_off_136 : forall v hb g o n, hctx6 v hb g -> 0 <= o -> 0 < n -> o + n <= 80 ->
  cv_sp v - 256 + 144 <= cv_hd v + o \/ cv_hd v + o + n <= cv_sp v - 256 + 136.
Proof.
  intros v hb g o n HC Ho Hn0 Hn. destruct HC as (HCf & _).
  destruct (Z_le_gt_dec (cv_sp v - 256 + 144) (cv_hd v + o)) as [A | A]; [left; exact A|].
  destruct (Z_le_gt_dec (cv_hd v + o + n) (cv_sp v - 256 + 136)) as [B | B]; [right; exact B|].
  exfalso. destruct (HCf (Z.max (cv_hd v + o) (cv_sp v - 256 + 136))) as (N1 & _); [unfold hfp6; left; lia|].
  apply N1. unfold INF_FRAME, INF_SCRATCH. lia.
Qed.

Section TmTailH.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_tlje HJ :=
    let X := fresh in pose proof HJ as X; unfold TLJE, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G26); open_fix HF.

  Ltac tlje_close HF HR1 Hfr :=
    unfold TLJE, LVR; split; [apply (LFIX_frame v _ _ _ HF Hfr); reflexivity|]; regs_via Hfr.

  (** + 0xd70 .. head->time := hold .. + 0xd7c *)
  Lemma tmh_head : forall s c r R M hb g,
    cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> TLJE v c r R ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd68))) M s6p_rom)
                 (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd74))) (wbytes M (zw (cv_hd v + 8)) (Z_to_le_bytes 8 (ir_hold r))) s6p_rom)
               /\ TLJE v c r R1.
  Proof.
    intros s c r R M hb g Hhd HC HH HM RI HJ.
    open_tlje HJ. open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48.
    pose proof HH as HH'. destruct HH' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _). unfold mapped in Hhmap.
    arm_symex (ilSx [(addr! (AddrP.f_inflate + 0xd74))] []) 6%nat [false] [RVal (EVar 45%nat)]
      (@nil (Z * expr)) [(45%nat, 2 ^ 63)] v r [cv_hd v] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd68))) M s6p_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "TMHH LEFT" G end.
    exists R1. split; [by_run Hms|]. tlje_close HF HR1 Hfr.
  Qed.

  (** the header crc off: + 0xd7c .. + 0xde0 (InflGzTm2p.tm_tail_off past the head test) *)
  Lemma tmh_tail_off : forall s c r R M,
    hcrc_on s = false -> 0 <= is_wrap s < 8 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> TLJE v c r R ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd74))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xdd8))) M s6p_rom)
               /\ TLJE v c r R1.
  Proof.
    intros s c r R M Hon Hwr HM RI HJ. open_tlje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b.
    pose proof (cm_flags_b1 v s M (is6p_flags_h _ _ _ _ Msc)) as C25.
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    unfold hcrc_on in Hon.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [F0 | F1].
    - assert (Hfb : Z.land ((is_flags s / 256) mod 256) 2 = 0) by (apply (proj2 (flagb1_bit (is_flags s) 1 ltac:(lia))); exact F0).
      remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
      arm_symex (ilSx [(addr! (AddrP.f_inflate + 0xdd8))] []) 10%nat [true] [RVal (EVar 45%nat)] (@nil (Z * expr))
        [(45%nat, 256)] v r [fb] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd74))) M s6p_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "TMHO0 LEFT" G end.
      exists R1. split; [by_run Hms|]. tlje_close HF HR1 Hfr.
    - assert (W0 : Z.land (is_wrap s) 4 = 0).
      { rewrite (proj2 (Z.eqb_neq _ _) F1) in Hon. cbn [negb andb] in Hon. apply Bool.negb_false_iff in Hon. apply Z.eqb_eq. exact Hon. }
      assert (Hfb : Z.land ((is_flags s / 256) mod 256) 2 <> 0).
      { intros E. apply F1. apply (proj1 (flagb1_bit (is_flags s) 1 ltac:(lia))). exact E. }
      remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
      arm_symex (ilSx [(addr! (AddrP.f_inflate + 0xdd8))] []) 12%nat [false; true] [RVal (EVar 45%nat); RVal (EVar 46%nat)]
        (@nil (Z * expr)) [(45%nat, 256); (46%nat, 8)] v r [fb; is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd74))) M s6p_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "TMHO1 LEFT" G end.
      exists R1. split; [by_run Hms|]. tlje_close HF HR1 Hfr.
  Qed.

  (** the header crc on: + 0xd7c .. `jal crc32` with hold's four bytes at sp + 116 .. 119 (InflGzTm2p.tm_tc_call past
      the head test) *)
  Lemma tmh_tc_call : forall s c r R M,
    hcrc_on s = true -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> TLJE v c r R ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd74))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 AddrP.f_crc32)
           (wbytes (wbytes (wbytes (wbytes M (zw (cv_sp v - 224 + 116)) (Z_to_le_bytes 1 (ir_hold r)))
              (zw (cv_sp v - 224 + 117)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8)))
              (zw (cv_sp v - 224 + 118)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 16)))
              (zw (cv_sp v - 224 + 119)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 24))) s6p_rom)
      /\ CCALL v (addr! (AddrP.f_inflate + 0xdbc)) (is_check s) 4 R1 /\ OCALL v r R1.
  Proof.
    intros s c r R M Hon Hwr Hck HM RI HJ. open_tlje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (is6p_check_h _ _ _ _ Msc) as C32.
    pose proof (cm_flags_b1 v s M (is6p_flags_h _ _ _ _ Msc)) as C25.
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    unfold hcrc_on in Hon. apply andb_prop in Hon. destruct Hon as [F1 W1].
    apply Bool.negb_true_iff, Z.eqb_neq in F1. apply Bool.negb_true_iff, Z.eqb_neq in W1.
    assert (Hfb : Z.land ((is_flags s / 256) mod 256) 2 <> 0).
    { intros E. apply F1. apply (proj1 (flagb1_bit (is_flags s) 1 ltac:(lia))). exact E. }
    remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
    arm_symex (ilSx [AddrP.f_crc32] []) 28%nat [false; false] [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)]
      (@nil (Z * expr)) [(45%nat, 256); (46%nat, 8); (47%nat, 2 ^ 64)] v r [fb; is_wrap s; is_check s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd74))) M s6p_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "TMHC LEFT" G end.
    exists R1. split; [by_run Hms1|].
    unfold CCALL, OCALL. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [reflexivity | f_equal; lia] end
            | match goal with |- ?GG => idtac "TMHC CLOSE LEFT" GG end ].
  Qed.
End TmTailH.
End FXG.
