(*        (E12, 2026-10-30): HEAD's gzip header (wrap & 2, hold = 1f 8b), from + 0xf18: wbits := 15 when 0, crc32(0,
(* symoff: moved to the 1.4 link (zl14-ubsan) *)
   NULL, 0) (hd_gz_c0, InflGzHd1.gz_crcn_call), check := 0 and the bytes 1f 8b at sp + 148 / 149, crc32(0, sp + 148, 2)
   (hd_gz_c2, InflGzCrcB.gz_crc_call), back at + 0xf7c: INITBITS, mode := FLAGS, check := the result, s9 := s3, s8 := s10,
   a1 := flush, a3 := s0, `j + 0x170` (hd_gz_post); then the dispatcher to FLAGS's code (hd_gz_ok). The crc value stays a
   variable (A): the kernel never meets a concrete crc. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5 2c3571dad6e5a6a6ffb77c3388fb46c0 *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Import Segs6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import Callee6c InflGzLib InflGzExl3 InflGzCrcB InflA_Head3 InflGzHd1.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Callee6u.
Import InflA_Head3.InflA_Head1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Definition hd_s0 (s : inflate_state) : inflate_state := if is_wbits s =? 0 then iset_wbits s 15 else s.
Definition hd_wbm (v : icv) (M : word -> option byte) (s : inflate_state) : word -> option byte :=
  if is_wbits s =? 0 then wbytes M (zw (cv_S v + 68)) (Z_to_le_bytes 4 15) else M.

Lemma agree_out_wb2 : forall F m m' a bs, agree_out F m m' -> agree_out F (wbytes m a bs) (wbytes m' a bs).
Proof.
  intros F m m' a bs. revert m m' a. induction bs as [|b bs IH]; intros m m' a H; cbn [wbytes]; [exact H|].
  apply IH. intros x Hx. destruct (bv_eqb x a); [reflexivity | exact (H x Hx)].
Qed.
Lemma grows_wb2 : forall m m' a bs, (forall x, m x <> None -> m' x <> None) ->
  forall x, wbytes m a bs x <> None -> wbytes m' a bs x <> None.
Proof.
  intros m m' a bs. revert m m' a. induction bs as [|b bs IH]; intros m m' a H; cbn [wbytes]; [exact H|].
  apply IH. intros x Hx. destruct (bv_eqb x a); [discriminate | exact (H x Hx)].
Qed.

Section GzHead2.
  Variable v : icv.
  Hypothesis C : ictx v.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6_clear M -> ROM M.
  Hypothesis CRC : crc32_run6j ROM.
  Hypothesis CRCN : crc32_null_run6j ROM.

  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).
  Ltac open_hje HJ :=
    let X := fresh in pose proof HJ as X; unfold HJE in X;
    destruct X as (HF & G9 & G22 & G14 & G19 & G26 & G12); open_fixa HF.

  (** the callee-saved registers HEAD's gzip code needs back from crc32: s3 = the next pointer, s10 = have *)
  Definition HJC (r : iregs) (R : bvmap 5 word) : Prop :=
    getr R 8 = zw (cv_S v) /\ getr R 18 = zw (cv_ZP v) /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4
    /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 20 = zw (cv_I0 v + ir_next r) /\ getr R 27 = zw (ir_have r).

  Lemma hjc_keep : forall r R R', HJC r R -> (forall q : reg, reg_in q Callee6u.c_clob = false -> getr R' q = getr R q) -> HJC r R'.
  Proof.
    intros r R R' (Q27 & Q8 & Q3 & Q4 & Q9 & Q19 & Q26) Hfr. unfold HJC.
    rewrite (Hfr (8%bv : reg) eq_refl), (Hfr (18%bv : reg) eq_refl), (Hfr (3%bv : reg) eq_refl), (Hfr (4%bv : reg) eq_refl),
      (Hfr (9%bv : reg) eq_refl), (Hfr (20%bv : reg) eq_refl), (Hfr (27%bv : reg) eq_refl).
    repeat split; assumption.
  Qed.

  (** `sw a0, 56(s11)` when wbits = 0: wbits := 15 *)
  Lemma hd_wb_mem : forall s c r M, RINV (cv_NI v) (cv_NO v) r ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M ->
    LMEM v (mkW (hd_s0 s) c r) (hd_wbm v M s) /\ RETC v (mkW (hd_s0 s) c r) (hd_wbm v M s)
    /\ MFRAME v (ir_put r) (ir_put r) M (hd_wbm v M s).
  Proof.
    intros s c r M RI HM HRC. unfold hd_s0, hd_wbm.
    destruct (is_wbits s =? 0); [| split; [exact HM | split; [exact HRC | apply MFRAME_refl]]].
    open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    split.
    { apply (LMEM_store_scalar v C s c r _ M 68 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (InflA_Head2.is6_upd_wbits_h M (cv_S v) _ s 15 (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    split; [apply (RETC_regs v (mkW s c r)); [retc_tower C HRC | reflexivity]|].
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.

  (** + 0xf18 .. `jal crc32` with a0 = a1 = a2 = 0 *)
  Lemma hd_gz_c0 : forall s c r1 R M, 0 < is_wrap s < 8 -> Z.land (is_wrap s) 2 <> 0 -> ir_hold r1 = 35615 ->
    0 <= is_wbits s < 24 ->
    LMEM v (mkW s c r1) M -> RINV (cv_NI v) (cv_NO v) r1 -> HJE v (is_wrap s) c r1 R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xf0c))) M s6u_rom) (mkst R1 (Z_to_bv 64 AddrU.f_crc32) (hd_wbm v M s) s6u_rom)
      /\ getr R1 1 = zw (addr! (AddrU.f_inflate + 0xf40)) /\ getr R1 2 = zw (cv_sp v - 256) /\ getr R1 11 = zw 0 /\ HJC r1 R1.
  Proof.
    intros s c r1 R M Hw W2 Hh Hwb HM RI HJ. open_hje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6_wbits_h _ _ _ _ Msc) as C56.
    unfold hd_wbm. destruct (Z.eqb_spec (is_wbits s) 0) as [WB0 | WB1].
    - arm_symexP hd_pins ilS 16%nat [false; false; false] [RVal (EVar 46%nat)]
        [(14, EVar 45%nat)] [(45%nat, 8); (46%nat, 24)] v r1 [is_wrap s; is_wbits s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xf0c))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "HGZ0a LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold HJC, INF_FRAME. repeat match goal with |- _ /\ _ => split end;
        first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
              | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [reflexivity | f_equal; lia] end
              | match goal with |- ?GG => idtac "HGZ0a CLOSE LEFT" GG end ].
    - arm_symexP hd_pins ilS 16%nat [false; false; true] [RVal (EVar 46%nat)]
        [(14, EVar 45%nat)] [(45%nat, 8); (46%nat, 24)] v r1 [is_wrap s; is_wbits s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xf0c))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "HGZ0b LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold HJC, INF_FRAME. repeat match goal with |- _ /\ _ => split end;
        first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
              | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [reflexivity | f_equal; lia] end
              | match goal with |- ?GG => idtac "HGZ0b CLOSE LEFT" GG end ].
  Qed.

  (** + 0xf4c .. `jal crc32` with check := 0 and the bytes 1f 8b at sp + 148 / 149 *)
  Lemma hd_gz_c2 : forall s c r1 R2 mem2, LMEM v (mkW s c r1) mem2 -> RINV (cv_NI v) (cv_NO v) r1 ->
    getr R2 10 = zw 0 -> getr R2 2 = zw (cv_sp v - 256) -> HJC r1 R2 ->
    exists R3,
      msteps s6u_segs (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xf40))) mem2 s6u_rom)
        (mkst R3 (Z_to_bv 64 AddrU.f_crc32)
           (wbytes (wbytes (wbytes mem2 (zw (cv_sp v - 256 + 148)) (Z_to_le_bytes 1 31)) (zw (cv_S v + 40)) (Z_to_le_bytes 8 0))
              (zw (cv_sp v - 256 + 149)) (Z_to_le_bytes 1 139)) s6u_rom)
      /\ CCALL v (addr! (AddrU.f_inflate + 0xf70)) 0 2 R3 /\ HJC r1 R3.
  Proof.
    intros s c r1 R2 mem2 HM2 RI B10 B2 HC.
    pose proof HC as HC0. destruct HC0 as (P27 & P8 & P3 & P4 & P9 & P19 & P26).
    open_ictx C. pose proof HM2 as HM2'. open_lmem HM2'. open_frame Mfr. open_rinv RI. unfold mapped in *.
    arm_symexP [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (10, ELit 0);
                (9, EAdd (EVar 37%nat) (EVar 38%nat)); (20, EAdd (EVar 43%nat) (EVar 44%nat)); (27, EVar 36%nat)]
      ilS 16%nat [true] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals (famA c s)
      (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xf40))) mem2 s6u_rom) R3 HR3 Hfr3 Hms3.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "HGZ2 LEFT" G end.
    exists R3. split; [by_run Hms3|].
    unfold CCALL, HJC. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR3 n as G; rewrite G; first [reflexivity | f_equal; lia] end
            | match goal with |- ?GG => idtac "HGZ2 CLOSE LEFT" GG end ].
  Qed.

  (** back at + 0xf7c: INITBITS, mode := FLAGS, check := the result, s9 := s3, s8 := s10, a1 := flush, a3 := s0 .. + 0x170 *)
  Lemma hd_gz_post : forall s c r1 R4 mem4 A, LMEM v (mkW s c r1) mem4 -> RINV (cv_NI v) (cv_NO v) r1 -> 0 <= A < 2 ^ 32 ->
    getr R4 10 = zw A -> getr R4 2 = zw (cv_sp v - 256) -> HJC r1 R4 ->
    exists R5,
      msteps s6u_segs (mkst R4 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xf70))) mem4 s6u_rom)
        (mkst R5 (Z_to_bv 64 pc6_disp) (wbytes (wbytes mem4 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16181)) (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) s6u_rom)
      /\ LFIX v R5 /\ LVARS v (mkW s c (irset_bits (irset_hold r1 0) 0)) R5.
  Proof.
    intros s c r1 R4 mem4 A HM4 RI HA B10 B2 HC.
    destruct HC as (P27 & P8 & P3 & P4 & P9 & P19 & P26).
    open_ictx C. pose proof HM4 as HM4'. open_lmem HM4'. open_frame Mfr. open_rinv RI. unfold mapped in *.
    arm_symexP [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (10, EVar 45%nat);
                (9, EAdd (EVar 37%nat) (EVar 38%nat)); (20, EAdd (EVar 43%nat) (EVar 44%nat)); (27, EVar 36%nat)]
      ilS 20%nat (@nil bool) [RVal (ELit 16209); RVal (EVar 35%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r1 [A] NoVals (famA c s)
      (mkst R4 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xf70))) mem4 s6u_rom) R5 HR5 Hfr5 Hms5.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "HGZP LEFT" G end.
    exists R5. split; [by_run Hms5|].
    unfold LFIX, LVARS, INF_FRAME; cbn [w_r ir_have ir_put ir_hold ir_bits ir_next irset_bits irset_hold].
    repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr5 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR5 n as G; rewrite G; first [reflexivity | apply zw_neg_mod | f_equal; lia] end
            | match goal with |- ?GG => idtac "HGZP CLOSE LEFT" GG end ].
  Qed.
End GzHead2.
End FXG.
