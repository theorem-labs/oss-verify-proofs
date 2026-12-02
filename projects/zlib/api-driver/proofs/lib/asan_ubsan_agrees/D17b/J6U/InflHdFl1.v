(* E13 remainder (          ): FLAGS's tail with a gz_header (cv_hd v = H <> 0), from + 0x7b4 (E12's fl_off /
   fl_tc_call with the head block): flags := hold (+ 0x7b4), the method / reserved tests, then + 0x114c loads head,
   checks 8-alignment, stores head->text = (hold >> 8) & 1 (`sll 55; srl 63; sw a1, 0(head)`, + 0x1168), reloads
   a1 := flush, a3 := s0, and goes on as E12 from + 0x1174. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflA_Check1 InflGzHcrc2 InflGzCom1 InflGzCom2 InflGzCrcB InflGzTm1
  InflGzFlM InflGzFl1 InflGzFl2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflHdS InflHd1 InflHd2 InflHdTm1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** the 80-byte struct apart from the inflate state's 7176 bytes *)
Lemma hstruct_off_S : forall v hb g, hctx6 v hb g -> cv_hd v + 80 <= cv_S v \/ cv_S v + 7176 <= cv_hd v.
Proof.
  intros v hb g HC. destruct HC as (HCf & _).
  destruct (Z_le_gt_dec (cv_hd v + 80) (cv_S v)) as [A | A]; [left; exact A|].
  destruct (Z_le_gt_dec (cv_S v + 7176) (cv_hd v)) as [B | B]; [right; exact B|].
  exfalso. destruct (HCf (Z.max (cv_hd v) (cv_S v))) as (_ & N2 & _); [unfold hfp6; left; lia|].
  apply N2. lia.
Qed.

Section FlTailH.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).
  Ltac open_flje HJ :=
    let X := fresh in pose proof HJ as X; unfold FLJE in X;
    destruct X as (HF & G13 & G9 & G22 & G19 & G26 & G12); open_fixa HF.
  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia | match goal with |- ?GG => idtac "FLH REG" GG end ] end
          | lia
          | match goal with |- ?GG => idtac "FLH CLOSE LEFT" GG end ].

  (** method 8, no reserved flags, the header crc off: + 0x7b4 .. + 0x11cc, a header *)
  Lemma flh_off : forall s c r R M hb g,
    Z.land (ir_hold r) 255 = 8 -> Z.land (ir_hold r) 57344 = 0 ->
    Z.land (ir_hold r) 512 = 0 \/ Z.land (is_wrap s) 4 = 0 -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    0 <= is_wrap s < 8 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> FLJE v c r R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7b4))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x11c0)))
           (wbytes (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_hd v))
                   (Z_to_le_bytes 4 (ir_hold r mod 2 ^ 9 / 2 ^ 8))) s6u_rom)
      /\ FLJM v r R1.
  Proof.
    intros s c r R M hb g Hm Hf Hoff Hhd HC HH Hwr HM RI HJ.
    pose proof (hfield_off_136 v hb g 0 4 HC ltac:(lia) ltac:(lia) ltac:(lia)) as Hsep136. pose proof (hstruct_off_S v hb g HC) as HsepS.
    open_flje HJ. open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    pose proof (is6_head_h _ _ _ _ Msc) as C48.
    pose proof HH as HH'. destruct HH' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _). unfold mapped in Hhmap.
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b.
    assert (Hm' : ir_hold r mod 256 = 8) by (change 256 with (2 ^ 8); rewrite <- (Z.land_ones (ir_hold r) 8) by lia; exact Hm).
    destruct (Z.eq_dec (Z.land (ir_hold r) 512) 0) as [F0 | F1].
    - arm_symexP flje_pins (ilSx [(addr! (AddrU.f_inflate + 0x11c0))] []) 24%nat [false; true; false; true; true]
        [RVal (EVar 35%nat); RVal (EVar 45%nat); RVal (EVar 35%nat)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 63)] v r [cv_hd v] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7b4))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLHO0 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold FLJM, LFIX, INF_FRAME. reg_close HR1 Hfr.
    - assert (W0 : Z.land (is_wrap s) 4 = 0) by (destruct Hoff as [E|E]; [contradiction | exact E]).
      arm_symexP flje_pins (ilSx [(addr! (AddrU.f_inflate + 0x11c0))] []) 26%nat [false; true; false; true; false; true]
        [RVal (EVar 35%nat); RVal (EVar 46%nat); RVal (EVar 45%nat)]
        (@nil (Z * expr)) [(45%nat, 8); (46%nat, 2 ^ 63)] v r [is_wrap s; cv_hd v] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7b4))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLHO1 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold FLJM, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.

  (** the header crc on: + 0x7b4 .. `jal crc32` with hold's two bytes at sp + 148 / 149, a header *)
  Lemma flh_tc_call : forall s c r R M hb g,
    Z.land (ir_hold r) 255 = 8 -> Z.land (ir_hold r) 57344 = 0 ->
    Z.land (ir_hold r) 512 <> 0 -> Z.land (is_wrap s) 4 <> 0 -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> FLJE v c r R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7b4))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 AddrU.f_crc32)
           (wbytes (wbytes (wbytes (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 (ir_hold r)))
              (zw (cv_hd v)) (Z_to_le_bytes 4 (ir_hold r mod 2 ^ 9 / 2 ^ 8)))
              (zw (cv_sp v - 256 + 148)) (Z_to_le_bytes 1 (ir_hold r))) (zw (cv_sp v - 256 + 149)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8))) s6u_rom)
      /\ CCALL v (addr! (AddrU.f_inflate + 0x11a8)) (is_check s) 2 R1 /\ FCALL v r R1.
  Proof.
    intros s c r R M hb g Hm Hf F1 W1 Hhd HC HH Hwr Hck HM RI HJ.
    pose proof (hfield_off_136 v hb g 0 4 HC ltac:(lia) ltac:(lia) ltac:(lia)) as Hsep136. pose proof (hstruct_off_S v hb g HC) as HsepS.
    assert (Hsep148 : cv_sp v - 256 + 150 <= cv_hd v \/ cv_hd v + 4 <= cv_sp v - 256 + 136).
    { destruct HC as (HCf & _).
      destruct (Z_le_gt_dec (cv_sp v - 256 + 150) (cv_hd v)) as [A | A]; [left; exact A|].
      destruct (Z_le_gt_dec (cv_hd v + 4) (cv_sp v - 256 + 136)) as [B | B]; [right; exact B|].
      exfalso. destruct (HCf (Z.max (cv_hd v) (cv_sp v - 256 + 136))) as (N1 & _); [unfold hfp6; left; lia|].
      apply N1. unfold INF_FRAME, INF_SCRATCH. lia. }
    open_flje HJ. open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    pose proof (is6_head_h _ _ _ _ Msc) as C48.
    pose proof HH as HH'. destruct HH' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _). unfold mapped in Hhmap.
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (is6_check_h _ _ _ _ Msc) as C32.
    assert (Hm' : ir_hold r mod 256 = 8) by (change 256 with (2 ^ 8); rewrite <- (Z.land_ones (ir_hold r) 8) by lia; exact Hm).
    arm_symexP flje_pins ilS 34%nat [false; true; false; true; false; false; true]
      [RVal (EVar 35%nat); RVal (EVar 47%nat); RVal (EVar 45%nat); RVal (EVar 46%nat)]
      (@nil (Z * expr)) [(45%nat, 8); (46%nat, 2 ^ 64); (47%nat, 2 ^ 63)] v r [is_wrap s; is_check s; cv_hd v] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x7b4))) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLHTC LEFT" G end.
    exists R1. split; [by_run Hms1|].
    unfold CCALL, FCALL. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [reflexivity | f_equal; lia] end
            | match goal with |- ?GG => idtac "FLHTC CLOSE LEFT" GG end ].
  Qed.
End FlTailH.
End FXG.
