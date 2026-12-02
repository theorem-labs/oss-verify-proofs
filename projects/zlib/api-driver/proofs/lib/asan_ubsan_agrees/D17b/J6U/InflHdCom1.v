(* E13 remainder (          ): COMMENT's byte loop with a gz_header (cv_hd v = H <> 0). One trip is cut at + 0x1948:
   part A (+ 0x1900 .. + 0x1948) reads head, the byte, head->comment, state->length and head->comm_max, and when the
   comment buffer is present and length < comm_max stores length + 1 (+ 0x1938) and the byte at comment + length
   (+ 0x1944); part B (+ 0x1948 .. + 0x1900 / + 0x195c) is E12's step (k += 1, exit on a 0 byte or k = have). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflA_Check1 InflGzCom1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflHdS InflHd1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac open_hrep6 HH :=
  destruct HH as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm & Cnmm & Ccm
                  & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc & Rdone & Bx & Bn & Bc).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition ilCmA : cfg := ilSx [(addr! (AddrU.f_inflate + 0x193c))] [AV (EAdd (EVar 43%nat) (EVar 45%nat)) 0 1 0 (EVar 45%nat)].
Definition ilCmB : cfg := ilSx [(addr! (AddrU.f_inflate + 0x18f4)); (addr! (AddrU.f_inflate + 0x1950))] [].

(** UBSan's pointer-overflow guard `not t, p; bltu t, len` *)
Lemma lnot_mod64 : forall p, 0 <= p < 2 ^ 64 -> Z.lxor p (-1) mod 2 ^ 64 = 2 ^ 64 - 1 - p.
Proof.
  intros p Hp. rewrite Z.lxor_m1_r, Z.lnot_eq_pred_opp. rewrite <- (Z.mod_add _ 1 (2 ^ 64)) by lia.
  rewrite Z.mod_small by lia. lia.
Qed.

(** `sext.w a5, length; lw a3, max; bgeu a5, a3`: the unsigned order of the sign-extended words *)
Lemma szw_le_mono : forall a b, 0 <= a < 2 ^ 31 -> a <= b < 2 ^ 32 -> szwrap 32 a mod 2 ^ 64 <= szwrap 32 b mod 2 ^ 64.
Proof.
  intros a b Ha Hb. rewrite (szwrap32_small a) by lia. rewrite (Z.mod_small a) by lia.
  destruct (Z.ltb_spec b (2 ^ 31)) as [B | B].
  - rewrite (szwrap32_small b) by lia. rewrite Z.mod_small by lia. lia.
  - assert (E : szwrap 32 b = b - 2 ^ 32).
    { unfold szwrap. change (32 - 1) with 31. rewrite <- (Z.mod_add _ (-1) (2 ^ 32)) by lia.
      rewrite Z.mod_small by lia. lia. }
    rewrite E. rewrite <- (Z.mod_add _ 1 (2 ^ 64)) by lia. rewrite Z.mod_small by lia. lia.
Qed.

(** the memory after part A: the two stores when the buffer is present and length < max *)
Definition cmh_mem (S : Z) (M : word -> option byte) (p len b : Z) (o : option (list Z)) (mx : Z) : word -> option byte :=
  match o with
  | Some _ => if len <? mx then wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (len + 1))) (zw (p + len)) (Z_to_le_bytes 1 b)
              else M
  | None => M
  end.

Section ComLoopH.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).

  Ltac cmlh_close HR1 Hfr Hbm :=
    unfold CML, LFIXa, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | f_equal; lia | cbn [famA]; rewrite Hbm; reflexivity
                    | cbn [famA]; rewrite Z.add_0_r, Hbm; reflexivity
                    | match goal with |- ?GG => idtac "CMLH REG" GG end ] end
          | match goal with |- ?GG => idtac "CMLH CLOSE LEFT" GG end ].

  (** part A, the buffer present and length < max: both stores *)
  Lemma cmh_A2 : forall s c r k R M hb g l,
    LMEM v (mkW s c r) M -> cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g -> gzh_comment g = Some l ->
    0 <= is_length s < gzh_comm_max g -> gzh_comm_max g <= zlength l ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    0 <= k < ir_have r -> CML v r k R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x18f4))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x193c)))
           (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (is_length s + 1)))
                   (zw (hb_c hb + is_length s)) (Z_to_le_bytes 1 (arr_get (ic_input c) (ir_next r + k)))) s6u_rom)
      /\ CML v r k R1 /\ getr R1 24 = zw (arr_get (ic_input c) (ir_next r + k)).
  Proof.
    intros s c r k R M hb g l HM Hhd HH Ec Hln Hfit RI CI Hk HL.
    destruct HL as (HF & G24 & G9 & G22 & G18 & G25 & G11 & G19 & G20 & G26 & G21). open_fixa HF.
    open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    pose proof (is6_head_h _ _ _ _ Msc) as C48. pose proof (is6_length_h _ _ _ _ Msc) as C92.
    pose proof HH as HH'. open_hrep6 HH'. rewrite Ec in Ccm, Bc. cbn [optr obuf6] in Ccm, Bc.
    destruct Bc as (Bp0 & Bp1 & Bp2 & Bpoff & Bpf & Bpc & Bpm).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r + k) < 256) by (apply Cinb; clear - Hk Rnx0 Rhv0 Rnh; lia).
    assert (Hbm : bmod (arr_get (ic_input c)) (ir_next r + k) = arr_get (ic_input c) (ir_next r + k))
      by (unfold bmod; apply Z.mod_small; exact Hby).
    arm_symexP cml_pins ilCmA 24%nat [false; false; false; false; false; false]
      [RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat); RVal (EVar 51%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 63); (49%nat, 2 ^ 63); (50%nat, 2 ^ 32); (51%nat, 2 ^ 32)] v r
      [ir_next r + k; k; 2 ^ 64 - 1 - (cv_I0 v + ir_next r); cv_hd v; hb_c hb; is_length s; gzh_comm_max g] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x18f4))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: try (rewrite lnot_mod64 by lia; clear - Hln Hfit Bp1; lia).
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "CMA2 LEFT" G end.
    change (famA c s 0 (ir_next r + k)) with (bmod (arr_get (ic_input c)) (ir_next r + k)) in Hms. rewrite Hbm in Hms.
    exists R1. split; [by_run Hms|]. split; [cmlh_close HR1 Hfr Hbm|].
    symex_reg HR1 (24%bv : reg) as A23. rewrite A23. cbn [famA]. rewrite Hbm. reflexivity.
  Qed.

  (** part A, the buffer present and length >= max: no store *)
  Lemma cmh_A1 : forall s c r k R M hb g l,
    LMEM v (mkW s c r) M -> cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g -> gzh_comment g = Some l ->
    0 <= is_length s < 2 ^ 32 -> gzh_comm_max g <= is_length s -> gzh_comm_max g <= zlength l ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    0 <= k < ir_have r -> CML v r k R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x18f4))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x193c))) M s6u_rom)
      /\ CML v r k R1 /\ getr R1 24 = zw (arr_get (ic_input c) (ir_next r + k)).
  Proof.
    intros s c r k R M hb g l HM Hhd HH Ec Hlr Hln Hfit RI CI Hk HL.
    destruct HL as (HF & G24 & G9 & G22 & G18 & G25 & G11 & G19 & G20 & G26 & G21). open_fixa HF.
    open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    pose proof (is6_head_h _ _ _ _ Msc) as C48. pose proof (is6_length_h _ _ _ _ Msc) as C92.
    pose proof HH as HH'. open_hrep6 HH'. rewrite Ec in Ccm, Bc. cbn [optr obuf6] in Ccm, Bc.
    destruct Bc as (Bp0 & Bp1 & Bp2 & Bpoff & Bpf & Bpc & Bpm).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r + k) < 256) by (apply Cinb; clear - Hk Rnx0 Rhv0 Rnh; lia).
    assert (Hbm : bmod (arr_get (ic_input c)) (ir_next r + k) = arr_get (ic_input c) (ir_next r + k))
      by (unfold bmod; apply Z.mod_small; exact Hby).
    arm_symexP cml_pins ilCmA 24%nat [false; false; false; false; true]
      [RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat); RVal (EVar 51%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 63); (49%nat, 2 ^ 63); (50%nat, 2 ^ 32); (51%nat, 2 ^ 32)] v r
      [ir_next r + k; k; 2 ^ 64 - 1 - (cv_I0 v + ir_next r); cv_hd v; hb_c hb; is_length s; gzh_comm_max g] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x18f4))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: try (apply szw_le_mono; clear - Hlr Hln Hfit Bp2 Rcmm; lia).
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "CMA1 LEFT" G end.
    exists R1. split; [by_run Hms|]. split; [cmlh_close HR1 Hfr Hbm|].
    symex_reg HR1 (24%bv : reg) as A23. rewrite A23. cbn [famA]. rewrite Hbm. reflexivity.
  Qed.

  (** part A, no buffer (head->comment = NULL): no store *)
  Lemma cmh_A0 : forall s c r k R M hb g,
    LMEM v (mkW s c r) M -> cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g -> gzh_comment g = None ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    0 <= k < ir_have r -> CML v r k R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x18f4))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x193c))) M s6u_rom)
      /\ CML v r k R1 /\ getr R1 24 = zw (arr_get (ic_input c) (ir_next r + k)).
  Proof.
    intros s c r k R M hb g HM Hhd HH Ec RI CI Hk HL.
    destruct HL as (HF & G24 & G9 & G22 & G18 & G25 & G11 & G19 & G20 & G26 & G21). open_fixa HF.
    open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    pose proof (is6_head_h _ _ _ _ Msc) as C48.
    pose proof HH as HH'. open_hrep6 HH'. rewrite Ec in Ccm. cbn [optr] in Ccm.
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r + k) < 256) by (apply Cinb; clear - Hk Rnx0 Rhv0 Rnh; lia).
    assert (Hbm : bmod (arr_get (ic_input c)) (ir_next r + k) = arr_get (ic_input c) (ir_next r + k))
      by (unfold bmod; apply Z.mod_small; exact Hby).
    arm_symexP cml_pins ilCmA 24%nat [false; false; false; true]
      [RVal (EVar 48%nat); RVal (ELit 0)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 63)] v r
      [ir_next r + k; k; 2 ^ 64 - 1 - (cv_I0 v + ir_next r); cv_hd v] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x18f4))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "CMA0 LEFT" G end.
    exists R1. split; [by_run Hms|]. split; [cmlh_close HR1 Hfr Hbm|].
    symex_reg HR1 (24%bv : reg) as A23. rewrite A23. cbn [famA]. rewrite Hbm. reflexivity.
  Qed.

  (** part B: E12's step from + 0x1948 (k += 1; exit on a 0 byte or k + 1 = have) *)
  Lemma cmh_B : forall s c r k b R M,
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    0 <= k < ir_have r -> 0 <= b < 256 -> CML v r k R -> getr R 24 = zw b ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x193c))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 (if negb (b =? 0) && (k + 1 <? ir_have r)
                              then addr! (AddrU.f_inflate + 0x18f4) else addr! (AddrU.f_inflate + 0x1950))) M s6u_rom)
      /\ CML v r (k + 1) R1 /\ getr R1 24 = zw b.
  Proof.
    intros s c r k b R M HM RI CI Hk Hb HL H23.
    destruct HL as (HF & G24 & G9 & G22 & G18 & G25 & G11 & G19 & G20 & G26 & G21). open_fixa HF.
    open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    destruct (Z.eqb_spec b 0) as [B0 | B1]; cbn [negb andb].
    - arm_symexP (cml_pins ++ [(24, EVar 48%nat)]) ilCmB 12%nat [true] (@nil (option expr)) (@nil (Z * expr))
        [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 256)] v r
        [ir_next r + k; k; 2 ^ 64 - 1 - (cv_I0 v + ir_next r); b] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x193c))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "CMB0 LEFT" G end.
      exists R1. split; [by_run Hms|]. split; [cmlh_close HR1 Hfr B0|].
      symex_reg HR1 (24%bv : reg) as A23. rewrite A23. reflexivity.
    - destruct (Z.ltb_spec (k + 1) (ir_have r)) as [K1 | K1]; cbn [andb].
      + arm_symexP (cml_pins ++ [(24, EVar 48%nat)]) ilCmB 12%nat [false; true] (@nil (option expr)) (@nil (Z * expr))
          [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 256)] v r
          [ir_next r + k; k; 2 ^ 64 - 1 - (cv_I0 v + ir_next r); b] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x193c))) M s6u_rom) R1 HR1 Hfr Hms.
        all: try arm_side.
        all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "CMB1 LEFT" G end.
        exists R1. split; [by_run Hms|]. split; [cmlh_close HR1 Hfr B1|].
        symex_reg HR1 (24%bv : reg) as A23. rewrite A23. reflexivity.
      + arm_symexP (cml_pins ++ [(24, EVar 48%nat)]) ilCmB 12%nat [false; false] (@nil (option expr)) (@nil (Z * expr))
          [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 256)] v r
          [ir_next r + k; k; 2 ^ 64 - 1 - (cv_I0 v + ir_next r); b] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x193c))) M s6u_rom) R1 HR1 Hfr Hms.
        all: try arm_side.
        all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "CMB2 LEFT" G end.
        exists R1. split; [by_run Hms|]. split; [cmlh_close HR1 Hfr B1|].
        symex_reg HR1 (24%bv : reg) as A23. rewrite A23. reflexivity.
  Qed.
End ComLoopH.
End FXG.
