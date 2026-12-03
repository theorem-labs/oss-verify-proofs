(* E13 remainder (          ): TIME's tail with a gz_header (cv_hd v = H <> 0). + 0x1234 loads head, checks
   8-alignment, stores head->time = hold (`sd s6, 8(head)`, + 0x1248), reloads a1 := flush, a3 := s0 and joins E12's
   path at + 0x1254 (tmh_head); from there E12's two tails, restarted at + 0x1254 (tmh_tail_off, tmh_tc_call). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IS6 IS6h InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflA_Check1 InflGzHcrc2 InflGzExt1 InflGzCom1 InflGzCom2 InflGzCrcB
  InflGzOs1 InflGzOs2 InflGzTm1 InflGzTm2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflHdS InflHd1 InflHd2.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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

  Ltac open_olje HJ :=
    let X := fresh in pose proof HJ as X; unfold OLJE in X;
    destruct X as (HF & G9 & G22 & G24 & G25); open_fix HF.

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia | match goal with |- ?GG => idtac "TMH REG" GG end ] end
          | lia
          | match goal with |- ?GG => idtac "TMH CLOSE LEFT" GG end ].

  (** + 0x1234 .. head->time := hold .. + 0x1254 *)
  Lemma tmh_head : forall s c r R M hb g,
    cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> OLJE v c r R ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1228))) M s6u_rom)
                 (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1248))) (wbytes M (zw (cv_hd v + 8)) (Z_to_le_bytes 8 (ir_hold r))) s6u_rom)
               /\ OLJE v c r R1.
  Proof.
    intros s c r R M hb g Hhd HC HH HM RI HJ.
    pose proof (hfield_off_136 v hb g 8 8 HC ltac:(lia) ltac:(lia) ltac:(lia)) as Hsep136.
    open_olje HJ. open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    pose proof (is6_head_h _ _ _ _ Msc) as C48.
    pose proof HH as HH'. destruct HH' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _). unfold mapped in Hhmap.
    arm_symexP olje_pins (ilSx [(addr! (AddrU.f_inflate + 0x1248))] []) 12%nat [false; true] [RVal (EVar 45%nat); RVal (EVar 35%nat)]
      (@nil (Z * expr)) [(45%nat, 2 ^ 63)] v r [cv_hd v] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1228))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "TMHH LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold OLJE, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.

  (** the header crc off: + 0x1254 .. + 0x12dc (E12's tm_tail_off past the head test) *)
  Lemma tmh_tail_off : forall s c r R M,
    hcrc_on s = false -> 0 <= is_wrap s < 8 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> OLJE v c r R ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1248))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x12d0))) M s6u_rom)
               /\ OLJE v c r R1.
  Proof.
    intros s c r R M Hon Hwr HM RI HJ. open_olje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b.
    pose proof (cm_flags_b1 v s M (is6_flags_h _ _ _ _ Msc)) as C25.
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    unfold hcrc_on in Hon.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [F0 | F1].
    - assert (Hfb : Z.land ((is_flags s / 256) mod 256) 2 = 0) by (apply (proj2 (flagb1_bit (is_flags s) 1 ltac:(lia))); exact F0).
      remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
      arm_symexP olje_pins (ilSx [(addr! (AddrU.f_inflate + 0x12d0))] []) 10%nat [true] [RVal (EVar 45%nat)] (@nil (Z * expr))
        [(45%nat, 256)] v r [fb] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1248))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "TMHO0 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold OLJE, LFIX, INF_FRAME. reg_close HR1 Hfr.
    - assert (W0 : Z.land (is_wrap s) 4 = 0).
      { rewrite (proj2 (Z.eqb_neq _ _) F1) in Hon. cbn [negb andb] in Hon. apply Bool.negb_false_iff in Hon. apply Z.eqb_eq. exact Hon. }
      assert (Hfb : Z.land ((is_flags s / 256) mod 256) 2 <> 0).
      { intros E. apply F1. apply (proj1 (flagb1_bit (is_flags s) 1 ltac:(lia))). exact E. }
      remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
      arm_symexP olje_pins (ilSx [(addr! (AddrU.f_inflate + 0x12d0))] []) 12%nat [false; true] [RVal (EVar 45%nat); RVal (EVar 46%nat)]
        (@nil (Z * expr)) [(45%nat, 256); (46%nat, 8)] v r [fb; is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1248))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "TMHO1 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold OLJE, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.

  (** the header crc on: + 0x1254 .. `jal crc32` with hold's four bytes at sp + 148 .. 151 (E12's tm_tc_call past the
      head test) *)
  Lemma tmh_tc_call : forall s c r R M,
    hcrc_on s = true -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> OLJE v c r R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1248))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 AddrU.f_crc32)
           (wbytes (wbytes (wbytes (wbytes M (zw (cv_sp v - 256 + 148)) (Z_to_le_bytes 1 (ir_hold r)))
              (zw (cv_sp v - 256 + 149)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8)))
              (zw (cv_sp v - 256 + 150)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 16)))
              (zw (cv_sp v - 256 + 151)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 24))) s6u_rom)
      /\ CCALL v (addr! (AddrU.f_inflate + 0x12b8)) (is_check s) 4 R1 /\ OCALL v r R1.
  Proof.
    intros s c r R M Hon Hwr Hck HM RI HJ. open_olje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (is6_check_h _ _ _ _ Msc) as C32.
    pose proof (cm_flags_b1 v s M (is6_flags_h _ _ _ _ Msc)) as C25.
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    unfold hcrc_on in Hon. apply andb_prop in Hon. destruct Hon as [F1 W1].
    apply Bool.negb_true_iff, Z.eqb_neq in F1. apply Bool.negb_true_iff, Z.eqb_neq in W1.
    assert (Hfb : Z.land ((is_flags s / 256) mod 256) 2 <> 0).
    { intros E. apply F1. apply (proj1 (flagb1_bit (is_flags s) 1 ltac:(lia))). exact E. }
    remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
    arm_symexP olje_pins ilS 28%nat [false; false; true; true; true] [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)]
      (@nil (Z * expr)) [(45%nat, 256); (46%nat, 8); (47%nat, 2 ^ 64)] v r [fb; is_wrap s; is_check s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1248))) M s6u_rom) R1 HR1 Hfr1 Hms1.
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
