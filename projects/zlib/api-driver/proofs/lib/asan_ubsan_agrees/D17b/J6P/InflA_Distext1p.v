(*         TRIAL            (ZI_INFLATE_P converter route): J6S/InflA_Distext1 carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import L1SymSplitArm6p.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(*     (         , step 2 of         's method): open disjunctions hidden from lia over each walk, shown again after it *)
Definition lia_hid_infladistext1p (P : Prop) : Prop := P.
Ltac hide_disj_infladistext1p := repeat match goal with H : ?A \/ ?B |- _ => change (lia_hid_infladistext1p (A \/ B)) in H end.
Ltac unhide_disj_infladistext1p := unfold lia_hid_infladistext1p in *.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition ilX : cfg := ilSx [(addr! (AddrP.f_inflate + 0x1850)); (addr! (AddrP.f_inflate + 0x189c))] [AV (EAdd (EVar 43%nat) (EVar 44%nat)) 0 1 0 (EVar 44%nat)].

Section DistextLoop.
  Variable v : icv.
  Hypothesis C : ictx v.
  (* [comment removed for export] *)
  Variables (b0 h0 n0 ex : Z).
  Hypothesis Hex : 1 <= ex <= 15.
  Hypothesis Hb0 : 0 <= b0.
  Hypothesis Hn0 : 0 <= n0.

  (* [comment removed for export] *)
  Definition XK (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIX v R /\ getr R 19 = zw (cv_P0 v + ir_put r) /\ getr R 1 = zw (ir_left r)
    /\ getr R 13 = zw ex /\ getr R 24 = zw b0 /\ getr R 18 = zw h0 /\ getr R 27 = zw (cv_I0 v + n0).
  (* [comment removed for export] *)
  Definition XJS (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    XK r R /\ getr R 23 = zw (ir_hold r) /\ getr R 14 = zw (ir_bits r) /\ getr R 12 = zw (ir_have r) /\ getr R 16 = zw (cv_I0 v + ir_next r)
    /\ b0 + 8 * (h0 - ir_have r) = ir_bits r /\ n0 + (h0 - ir_have r) = ir_next r /\ 0 <= h0 - ir_have r.
  (* [comment removed for export] *)
  Definition XJE (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    XK r R /\ getr R 23 = zw (ir_hold r) /\ getr R 14 = zw (ir_bits r) /\ getr R 12 = zw (ir_have r) /\ getr R 15 = zw (cv_I0 v + ir_next r).

  Ltac open_xjs HJ :=
    let X := fresh in pose proof HJ as X; unfold XJS, XK in X;
    destruct X as ((HF & G18 & G1 & G13 & G23 & G9 & G26) & G22 & G14 & G12 & G16 & Ib & In & Ih); open_fix HF.   (* [comment removed for export] *)

  Definition xpins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (10, EVar 34%nat); (11, EVar 35%nat); (22, EAdd (EVar 33%nat) (ELit 168));
     (31, ELit (-16180)); (29, ELit 30); (25, ELit AddrP.a_inflate_1); (20, ELit 16209);
     (19, EAdd (EVar 37%nat) (EVar 38%nat)); (1, EVar 39%nat); (23, EVar 40%nat);   (* [comment removed for export] *)
     (14, EVar 41%nat); (12, EVar 36%nat); (16, EAdd (EVar 43%nat) (EVar 44%nat));
     (13, EVar 45%nat); (24, EVar 46%nat); (18, EVar 47%nat); (27, EAdd (EVar 43%nat) (EVar 48%nat))].

  Ltac xje_close HR Hfr c r Hby Rbits Rhold Hb Hh Rnh Rnx0 CI0 :=
    let G22 := fresh in let G14 := fresh in let G12 := fresh in let G15 := fresh in let G16 := fresh in
    symex_reg HR (23%bv : reg) as G22; symex_reg HR (14%bv : reg) as G14; symex_reg HR (12%bv : reg) as G12;
    symex_reg HR (15%bv : reg) as G15; symex_reg HR (16%bv : reg) as G16;
    cbn [famA] in G22; rewrite bmod_get in G22 by exact Hby;
    rewrite (zalu_sll_small (arr_get (ic_input c) (ir_next r)) (ir_bits r)) in G22;
      [| clear - Hby; lia | clear - Rbits Hb; lia
       | clear - Hby Rbits Hb; pose proof (pull_hold_lt 0 _ _ (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia))) ltac:(lia) Hby);
         assert (2 ^ (ir_bits r + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia];
    unfold XJS, XJE, XK, pull1; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret];
    repeat match goal with |- _ /\ _ => split end;
    first [ assumption
          | lazymatch goal with HF : LFIX _ _ |- LFIX _ _ => apply (LFIX_frame _ _ _ _ HF Hfr); reflexivity end
          | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | rewrite G22; f_equal; lia
          | rewrite G14; rewrite ?szwrap32_small by (clear - Rbits Hb; lia); f_equal; lia
          | rewrite G12; rewrite ?szwrap32_small by (clear - Hh Rnh Rnx0 CI0; lia); f_equal; lia
          | rewrite G15; f_equal; lia
          | rewrite G16; f_equal; lia
          | lia
          | match goal with |- ?G => idtac "XJ LEFT" G end ].

  Lemma distext_step_H : forall s c r R M,
    LMEM v (mkW s c r) M -> XJS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r + 8 < ex -> 0 < ir_have r ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1850))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1850))) M s6p_rom)
               /\ XJS c (pull1 c r) R1.
  Proof.
    intros s c r R M HM HJ RI CI Hb Hh. open_xjs HJ.
    open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hh0 : 0 <= h0 < 2 ^ 31) by (clear - Ih In Hn0 Hh Rnh Rnx0 Rhv0 CI0; lia).
    hide_disj_infladistext1p. l1sx_armP (@nil (Z * expr)) ilX 12%nat [false; true] (@nil (option expr)) xpins
      [(45%nat, 16); (46%nat, 2 ^ 63); (47%nat, 2 ^ 31); (48%nat, 2 ^ 31)] v r [ex; b0; h0; n0] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1850))) M s6p_rom) R1 HR1 Hfr Hms.
    5: l1sx_ob_sok.
    4: l1sx_cut_fb.
    5-6: l1sx_go.
    4: l1sx_go.
    3: l1sx_cut_vb.
    12-36: l1sx_go.
    3-11: l1sx_go.
    2: l1sx_ob_pins.
    1: l1sx_ob_sc.
    all: unhide_disj_infladistext1p.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTXH" G end.
    exists R1. split; [by_run Hms|].
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb Hex; lia).
    xje_close HR1 Hfr c r Hby Rbits Rhold Hb' Hh Rnh Rnx0 CI0.
  Qed.

  Lemma distext_step_E : forall s c r R M,
    LMEM v (mkW s c r) M -> XJS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < ex -> ex <= ir_bits r + 8 -> 0 < ir_have r ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1850))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x189c))) M s6p_rom)
               /\ XJE c (pull1 c r) R1.
  Proof.
    intros s c r R M HM HJ RI CI Hb Hb8 Hh. open_xjs HJ.
    open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hh0 : 0 <= h0 < 2 ^ 31) by (clear - Ih In Hn0 Hh Rnh Rnx0 Rhv0 CI0; lia).
    hide_disj_infladistext1p. arm_symexP (@nil (Z * expr)) ilX 12%nat [false; false] (@nil (option expr)) xpins
      [(45%nat, 16); (46%nat, 2 ^ 63); (47%nat, 2 ^ 31); (48%nat, 2 ^ 31)] v r [ex; b0; h0; n0] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1850))) M s6p_rom) R1 HR1 Hfr Hms.
    all: unhide_disj_infladistext1p.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTXE" G end.
    exists R1. split; [by_run Hms|].
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb Hex; lia).
    xje_close HR1 Hfr c r Hby Rbits Rhold Hb' Hh Rnh Rnx0 CI0.
  Qed.

  Lemma distext_dry : forall s c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> XJS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < ex -> ir_have r = 0 ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1850))) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M s6p_rom)
               /\ LREG_leave v (mkW s c r) R1.
  Proof.
    intros s c r R M HM HRC HJ RI CI Hb Hh. open_xjs HJ.
    open_ictx C. open_lmem HM. open_retc HRC. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hh0 : 0 <= h0 < 2 ^ 31) by (clear - Ih In Hn0 Hh Rnh Rnx0 Rhv0 CI0; lia).
    hide_disj_infladistext1p. l1sx_armP (@nil (Z * expr)) ilX 12%nat [true] [RVal (EVar 49%nat)] xpins
      [(45%nat, 16); (46%nat, 2 ^ 63); (47%nat, 2 ^ 31); (48%nat, 2 ^ 31); (49%nat, 2 ^ 64)] v r [ex; b0; h0; n0; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1850))) M s6p_rom) R1 HR1 Hfr Hms.
    5: l1sx_ob_sok.
    4: l1sx_ob_fb.
    3: l1sx_cut_vb.
    11-38: l1sx_go.
    3-10: l1sx_go.
    2: l1sx_ob_pins.
    1: l1sx_ob_sc.
    all: unhide_disj_infladistext1p.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTXD" G end.
    exists R1. split; [by_run Hms|].
    symex_reg HR1 (9%bv : reg) as G8'. symex_reg HR1 (24%bv : reg) as G23'. symex_reg HR1 (18%bv : reg) as G9'. symex_reg HR1 (27%bv : reg) as G26'.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. regs_via Hfr.
    all: first [ rewrite G9'; rewrite Hh; reflexivity
               | rewrite G23'; f_equal; clear - Ib Hh; lia
               | rewrite G26'; rewrite ?Z.mod_small by (clear - Hh0; lia); f_equal; clear - In Hh; lia
               | rewrite G8'; apply zw_neg_mod
               | match goal with |- ?G => idtac "DRY LEFT" G end ].
  Qed.
End DistextLoop.
End FXG.
