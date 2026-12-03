













From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate AdlerModel
  DeflateLz InflAdlerExact InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aNcF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aProofF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Check2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbStk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzLibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1ChA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1ChA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1ChA5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1ChA4.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Transparent OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iadler32_upd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icrc32_upd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.crc32_upd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.UPDATE_CHECK_bytes.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.


Lemma ck_tabs_agreeF : forall (M M' : word -> option byte) (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) (FA ZP S CSP : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 672 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= CSP - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK ->
  (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK ++ [(ZP, 112); (S, 7176); (FA, 672)]) x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F M M' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M'.
Proof.
  intros M M' F FA ZP S CSP AmF AmZ AmS CHi HF HA (T1 & T2 & T3).
  assert (D : forall P len, 0 <= P -> 0 < len -> P + len <= AddrAU.img_hi ->
              disj_franges F (shadow_of P) (Z.of_nat (nshz P len))).
  { intros P len H0 H1 H2 y Hy Hin. apply HF in Hin.
    pose proof (sh_img_below P len H0 H1 H2) as (B1 & B2).
    assert (AmP : amem_rng P len) by (unfold amem_rng, SHB; lia).
    assert (Mono : shadow_of HIGHMEM_LO <= shadow_of (CSP - IA_CSTK)).
    { unfold shadow_of, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. apply Z.add_le_mono_r.
      apply Z.div_le_mono; lia. }
    unfold stk_out in Hin. cbn [app in_franges] in Hin.
    destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]].
    - lia.
    - lia.
    - exact (no_shadow_inS ZP 112 P len y AmZ AmP H1 Hin Hy).
    - exact (no_shadow_inS S 7176 P len y AmS AmP H1 Hin Hy).
    - exact (no_shadow_inS FA 672 P len y AmF AmP H1 Hin Hy). }
  split; [|split].
  - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrAU.d_crc_table 1024 ltac:(lia) ltac:(lia) ltac:(lia)) T1).
  - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrAU.d_crc_braid_table 4096 ltac:(lia) ltac:(lia) ltac:(lia)) T2).
  - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrAU.d_x2n_table 128 ltac:(lia) ltac:(lia) ltac:(lia)) T3).
Qed.

Section P8.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v). Local Abbreviation FK := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_FK v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

  Local Ltac cwo := apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other; [| lia | cbn; lia | lia | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.length_Z_to_le_bytes'; cbn; lia
                                             | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.length_Z_to_le_bytes'; cbn; lia].


  Lemma lmemA_tout : forall s c r (M : word -> option byte) (x : Z), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r <= NO ->
    0 <= x < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_total_out c x) r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 40)) (Z_to_le_bytes 8 x)).
  Proof using C.
    intros s c r M x HM Hput Hx.
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (la_zs _ _ _ HM) as (Y0 & Y8 & Y16 & Y24 & Y32 & Y40 & (ma & Ym & Yok) & Y56 & Y64 & Y72 & Y80 & Y96 & Y88).
    cbn [w_c] in Y0, Y8, Y16, Y24, Y32, Y40, Ym, Y56, Y64, Y72, Y80, Y96, Y88.
    set (M' := wbytes M (zw (ZP + 40)) (Z_to_le_bytes 8 x)).
    assert (HZ : izsA v M' (icset_total_out c x)).
    { unfold izsA. subst M'. destruct c.
      cbn [icset_total_out] in *.
      split; [cwo; exact Y0|]. split; [cwo; exact Y8|]. split; [cwo; exact Y16|]. split; [cwo; exact Y24|].
      split; [cwo; exact Y32|]. split; [apply cell_write_same; [lia | cbn; lia]|].
      split; [exists ma; split; [cwo; exact Ym | exact Yok]|].
      split; [cwo; exact Y56|]. split; [cwo; exact Y64|]. split; [cwo; exact Y72|]. split; [cwo; exact Y80|].
      split; [cwo; exact Y96 | cwo; exact Y88]. }
    pose proof (lmemA_zw v (mkW s c r) (icset_total_out c x) M M' C HM
                  ltac:(intros y Hy; subst M'; rewrite wbytes_inside by (rewrite ?length_Z_to_le_bytes'; cbn; lia);
                        reflexivity)
                  ltac:(intros y Hy; subst M'; apply wbytes_grows; exact Hy)
                  ltac:(cbn [w_r]; exact Hput) ltac:(destruct c; reflexivity) ltac:(destruct c; reflexivity) HZ) as K.
    cbn [wset_c] in K. exact K.
  Qed.

  Local Ltac mfw :=
    first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; left; lia]
          | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; left; lia]
          | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; right; lia] ].




  Lemma ck_mid : forall s c r1 n0 R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_next r1 n0)) M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA5.cse v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) R ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s < 8 -> - 2 ^ 31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check s < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_total s < 2 ^ 64 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_total_out c < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r1 <= NO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r1 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1 ->
    (forall i, 0 <= i < NO -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c) i < 256) ->
    exists R' M',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA1.ick_X) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) 4 =? 0 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA2.ick_Z else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA2.ick_K)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA4.ck_s3 s c r1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA4.ck_c3 s c r1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_next r1 n0)) M' /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA4.ck_s3 s c r1) < 2 ^ 64
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 28) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1) M M'.
  Proof using C FP.
    intros s c r1 n0 R M HM TABS HE Hw8 Hf32 Hck Htot Htout (Hlo & HoN) Hop Hob.
    destruct HE as (HF & G20 & G23 & G25 & G26 & G13 & G22 & RG & B32).
    cbn [w_r] in G20, G23, G25, G26, B32.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & _).
    assert (Hput : 0 <= ir_put r1 <= NO) by lia.
    set (d := ir_out r1 - ir_left r1) in *.
    assert (Hd : 0 <= d < 2 ^ 31) by (subst d; lia).
    assert (Eout : ck_out r1 = d).
    { unfold ck_out, wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }

    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _ & ShP & _ & _ & _ & _ & _ & Stk).
    pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
    pose proof (isl_total s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Msc) as CT. cbn [is_total iset_head] in CT.
    pose proof (isl_check s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Msc) as CK. cbn [is_check iset_head] in CK.
    pose proof (isl_flags s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Msc) as CF. cbn [is_flags iset_head] in CF.
    assert (CF32 : cell s6a_segs M (S + 28) 4 (is_flags s mod 2 ^ 32))
      by (eapply cell_mod; [exact CF | cbn; rewrite Z.mod_mod by lia; reflexivity]).
    pose proof (isl_wrap s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Msc) as CW4. cbn [is_wrap iset_head] in CW4.
    assert (CW1 : cell s6a_segs M (S + 16) 1 (is_wrap s)).
    { unfold cell in *. rewrite (rdn_firstn s6a_segs M 4 (zw (S + 16)) _ 1 CW4) by lia.
      rewrite firstn_Z_to_le_bytes by lia. reflexivity. }
    pose proof (la_zs _ _ _ HM) as (_ & _ & _ & _ & _ & Y40 & _). cbn [w_c] in Y40.
    pose proof (la_outc _ _ _ HM) as C424. cbn [w_r ir_out irset_next] in C424.
    pose proof (la_putc _ _ _ HM) as C464. cbn [w_r ir_put irset_next] in C464.
    pose proof (la_leftc _ _ _ HM) as C496. cbn [w_r ir_left irset_next] in C496.
    pose proof (ia_fs v _ _ 240 _ HM ltac:(unfold ia_fslots; ia_inl)) as C240.
    pose proof (ia_fs v _ _ 272 _ HM ltac:(unfold ia_fslots; ia_inl)) as C272.
    pose proof (ia_fs v _ _ 352 _ HM ltac:(unfold ia_fslots; ia_inl)) as C352.
    pose proof (ia_fs v _ _ 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ _ 400 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
    pose proof (ia_fs v _ _ 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
    pose proof (la_map_f _ _ _ HM) as MF. unfold mapped in MF.
    pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
    pose proof (la_map_Z _ _ _ HM) as MZ. unfold mapped in MZ.

    set (r1n := irset_next r1 n0).
    assert (K1 : LMEMA v (mkW s c r1n) M) by exact HM.
    assert (Hput1 : 0 <= ir_put r1n <= NO) by exact Hput.
    assert (HTOd : 0 <= wrap64 (ic_total_out c + d) < 2 ^ 64).
    { unfold wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
      apply Z.mod_pos_bound. lia. }
    pose proof (lmemA_tout s c r1n _ (wrap64 (ic_total_out c + d)) K1 Hput1 HTOd) as K2.
    pose proof (lmemA_upd_total v (mkW s (icset_total_out c (wrap64 (ic_total_out c + d))) r1n) _
                  (wrap64 (is_total s + d)) C K2 Hput1) as K3.
    cbn [wset_s w_s] in K3.
    assert (B1 : Z_to_le_bytes 8 (wrap64 (ic_total_out c + d)) = Z_to_le_bytes 8 (ic_total_out c + d mod 2 ^ 32)).
    { unfold wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
      rewrite Z_to_le_bytes_mod64 by lia. rewrite (Z.mod_small d) by lia. reflexivity. }
    assert (B2 : Z_to_le_bytes 8 (wrap64 (is_total s + d)) = Z_to_le_bytes 8 (is_total s + d mod 2 ^ 32)).
    { unfold wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
      rewrite Z_to_le_bytes_mod64 by lia. rewrite (Z.mod_small d) by lia. reflexivity. }
    rewrite B1, B2 in K3.
    set (MT := ck_memT M FA ZP S (I0 + ir_next r1) (ic_total_out c) (is_total s) d).
    change (LMEMA v (mkW (iset_total s (wrap64 (is_total s + d))) (icset_total_out c (wrap64 (ic_total_out c + d))) r1n)
                  MT) in K3.
    assert (Es2 : ck_s2 s r1 = iset_total s (wrap64 (is_total s + d))) by (unfold ck_s2; rewrite Eout; reflexivity).
    assert (Ec2 : ck_c2 c r1 = icset_total_out c (wrap64 (ic_total_out c + d))) by (unfold ck_c2; rewrite Eout; reflexivity).
    rewrite <- Es2, <- Ec2 in K3.
    assert (MFT : MFRAMEA v (ir_put r1) (ir_put r1) M MT).
    { subst MT. unfold ck_memT. eapply MFRAMEA_trans; [| mfw]. mfw. }
    assert (WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None) by (intros y Hy; apply MS; lia).
    assert (WZ : forall y : word, ZP <= bv_unsigned y < ZP + 112 -> M y <> None) by (intros y Hy; apply MZ; lia).
    destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [W4|W4].
    {
      assert (EW : (Z.land (is_wrap s) 4 =? 0) = true) by (apply Z.eqb_eq; exact W4). rewrite EW.
      assert (U : ck_upd s r1 = false) by (unfold ck_upd; rewrite W4; reflexivity).
      destruct (ick_t4 M R FA S ZP (I0 + ir_next r1) (ic_total_out c) (is_total s) (ir_out r1) (ir_left r1) (is_wrap s)
                  RNG F9 F21 G13 G22 HFA HFAa HS HSa HZ HZa ltac:(lia) Htout Htot ltac:(lia) ltac:(lia) Hw8 DS DZS
                  DZF AmS AmZ AmF Zs Zz C240 Y40 C496 C424 C272 CT C480 C400 CW1 C448 WS WZ FpF FpS FpSs FpZ FpZs W4)
        as (R1 & MS1 & E15 & E13 & FR1).
      exists R1, MT. split; [exact MS1|].
      split; [unfold ck_s3, ck_c3; rewrite U; exact K3|].
      split; [unfold ck_s3, ck_s2; rewrite U; cbn [is_check iset_total]; exact Hck|].
      split; [unfold LFIXA; repeat split; first [exact E15 | iaA_keepr; assumption]|].
      split; [iaA_keepr; exact G20|]. split; [iaA_keepr; exact G23|]. split; [iaA_keepr; exact G25|].
      split; [exact E13|]. split; [iaA_keepr; exact G26 | exact MFT]. }
    assert (EW : (Z.land (is_wrap s) 4 =? 0) = false) by (apply Z.eqb_neq; exact W4). rewrite EW.
    destruct (Z.eq_dec (ir_out r1) (ir_left r1)) as [OL|OL].
    {
      assert (U : ck_upd s r1 = false).
      { unfold ck_upd. rewrite Eout. subst d. rewrite OL, Z.sub_diag. cbn [Z.eqb negb]. apply andb_false_r. }
      destruct (ick_to M R FA S ZP (I0 + ir_next r1) (ic_total_out c) (is_total s) (ir_out r1) (ir_left r1) (is_wrap s)
                  RNG F9 F21 G13 G22 HFA HFAa HS HSa HZ HZa ltac:(lia) Htout Htot ltac:(lia) ltac:(lia) Hw8 DS DZS
                  DZF AmS AmZ AmF Zs Zz C240 Y40 C496 C424 C272 CT C480 C400 CW1 C448 WS WZ FpF FpS FpSs FpZ FpZs W4 OL)
        as (R1 & MS1 & E15 & E13 & FR1).
      exists R1, MT. split; [exact MS1|].
      split; [unfold ck_s3, ck_c3; rewrite U; exact K3|].
      split; [unfold ck_s3, ck_s2; rewrite U; cbn [is_check iset_total]; exact Hck|].
      split; [unfold LFIXA; repeat split; first [exact E15 | iaA_keepr; assumption]|].
      split; [iaA_keepr; exact G20|]. split; [iaA_keepr; exact G23|]. split; [iaA_keepr; exact G25|].
      split; [exact E13|]. split; [iaA_keepr; exact G26 | exact MFT]. }

    assert (U : ck_upd s r1 = true).
    { unfold ck_upd. rewrite Eout. rewrite (proj2 (Z.eqb_neq _ _) W4). rewrite (proj2 (Z.eqb_neq d 0) ltac:(subst d; lia)).
      reflexivity. }
    unfold ck_s3, ck_c3. rewrite U.


    assert (CKAD : forall (M3 : word -> option byte) (A : Z),
               LMEMA v (mkW (ck_s2 s r1) (ck_c2 c r1) r1n) M3 -> 0 <= A < 2 ^ 64 ->
               LMEMA v (mkW (iset_check (ck_s2 s r1) A) (icset_adler (ck_c2 c r1) A) r1n)
                 (wbytes (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 A)) (zw (ZP + 96)) (Z_to_le_bytes 8 A))).
    { intros M3 A HM3 HA.
      pose proof (lmemA_upd_check v (mkW (ck_s2 s r1) (ck_c2 c r1) r1n) M3 A C HM3 ltac:(cbn [w_r]; exact Hput1)) as Q1.
      cbn [wset_s w_s w_c w_r] in Q1.
      pose proof (icset_adler_fieldsA (ck_c2 c r1) A) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
      pose proof (la_zs _ _ _ Q1) as (Y0 & Y8 & Y16 & Y24 & Y32 & Y40q & (ma & Ym & Yok) & Y56 & Y64 & Y72 & Y80 & Y96
                                      & Y88).
      cbn [w_c] in Y0, Y8, Y16, Y24, Y32, Y40q, Ym, Y56, Y64, Y72, Y80, Y96, Y88.
      assert (HZq : izsA v (wbytes (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 A)) (zw (ZP + 96)) (Z_to_le_bytes 8 A))
                      (icset_adler (ck_c2 c r1) A)).
      { unfold izsA. rewrite E1, E2, E3, E4, E7, E8, E10, E11.
        split; [cwo; exact Y0|]. split; [cwo; exact Y8|]. split; [cwo; exact Y16|]. split; [cwo; exact Y24|].
        split; [cwo; exact Y32|]. split; [cwo; exact Y40q|]. split; [exists ma; split; [cwo; exact Ym | exact Yok]|].
        split; [cwo; exact Y56|]. split; [cwo; exact Y64|]. split; [cwo; exact Y72|]. split; [cwo; exact Y80|].
        split; [apply cell_write_same; [lia | cbn; lia] | cwo; exact Y88]. }
      assert (HOq : forall x : word, ~ (ZP <= bv_unsigned x < ZP + 112) ->
                   wbytes (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 A)) (zw (ZP + 96)) (Z_to_le_bytes 8 A) x
                   = wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 A) x).
      { intros x Hx. rewrite wbytes_inside by (rewrite ?length_Z_to_le_bytes'; cbn; lia). reflexivity. }
      pose proof (lmemA_zw v (mkW (iset_check (ck_s2 s r1) A) (ck_c2 c r1) r1n) (icset_adler (ck_c2 c r1) A) _ _ C Q1
                    HOq ltac:(intros x Hx; apply wbytes_grows; exact Hx)
                    ltac:(cbn [w_r]; exact Hput1) ltac:(cbn [w_c]; exact E5) ltac:(cbn [w_c]; exact E6) HZq) as Q2.
      cbn [wset_c w_s w_r] in Q2. exact Q2. }
    set (so := ir_put r1 - d).
    set (dd := InflMem.cbytes (arr_get (ic_outbuf c)) so (Z.to_nat d)).
    assert (Hlen : length dd = Z.to_nat d) by (apply InflMem.cbytes_length).
    pose proof (la_out _ _ _ K3) as MoutT. cbn [w_r w_c] in MoutT.
    unfold ck_c2 in MoutT. cbn [ic_outbuf icset_total_out] in MoutT.
    assert (Hrdn : rdn s6a_segs MT (zw (P0 + so)) (length dd) = Some dd).
    { rewrite Hlen. apply (InflMem.cells_rdn_bytes s6a_segs MT P0 (ir_put r1) _ so (Z.to_nat d) MoutT); subst so; lia. }
    assert (Hn0 : 0 < d) by (subst d; lia).
    assert (HnL : Z.of_nat (length dd) = d) by (rewrite Hlen; lia).
    assert (HNO : 0 < NO) by lia. pose proof (fa_out v RNG FP HNO) as RO.
    pose proof (fa_sh v RNG FP P0 NO (or_intror (or_intror (or_introl (conj eq_refl HNO))))) as ROs.
    pose proof (la_sh _ _ _ K3) as (_ & _ & _ & ShPT & _ & _ & _ & _ & _ & StkT).
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia).
    pose proof (ia_d_sP v C) as DPC.
    assert (Hbm : forall i, so <= i < so + d -> 0 <= arr_get (ic_outbuf c) i < 256) by (intros i Hi; apply Hob; subst so; lia).
    assert (P60 : P0 + NO <= 2 ^ 60) by (pose proof (Am_P HNO) as Q; unfold amem_rng, SHB, HIGHMEM_LO in Q; lia).
    destruct (Z.eq_dec (is_flags s) 0) as [F0|F0].
    -
      assert (Fz : is_flags s mod 2 ^ 32 = 0) by (rewrite F0; reflexivity).
      destruct (ick_ua M R FA S ZP (I0 + ir_next r1) (ic_total_out c) (is_total s) (ir_out r1) (ir_left r1) (is_wrap s)
                  RNG F9 F21 G13 G22 HFA HFAa HS HSa HZ HZa ltac:(lia) Htout Htot ltac:(lia) ltac:(lia) Hw8 DS DZS
                  DZF AmS AmZ AmF Zs Zz C240 Y40 C496 C424 C272 CT C480 C400 CW1 C448 WS WZ FpF FpS FpSs FpZ FpZs
                  (is_check s) (is_flags s mod 2 ^ 32) (P0 + ir_put r1) Hck ltac:(apply Z.mod_pos_bound; lia)
                  ltac:(lia) C352 CK CF32 C464 W4 OL Fz)
        as (R2 & MS2 & B1r & B10 & B11 & B12 & B19 & FR2).
      assert (DPS : P0 + so + d <= CSP - 176 \/ CSP <= P0 + so).
      { destruct (Z_le_gt_dec (P0 + so + d) (CSP - 176)) as [L|L]; [left; exact L | right].
        destruct (Z_le_gt_dec CSP (P0 + so)) as [L'|L']; [exact L'|exfalso].
        destruct (DPC (Z.max (P0 + so) (CSP - 176)) ltac:(subst so; lia)) as (N1 & _). unfold IA_CSTK in N1. lia. }
      destruct (Ck6aNcF.adler32_run6aF_nc_ok RNG MT R2 (is_check s) (P0 + so) dd CSP (zw ick_RA) Hrdn Hck
                  ltac:(subst so; lia) ltac:(rewrite HnL; lia)
                  ltac:(unfold ADLER_FR6A, IA_CSTK, HIGHMEM_LO in *; lia) ltac:(lia)
                  ltac:(intros x Hx; apply (la_map_cs _ _ _ K3); unfold ADLER_FR6A, IA_CSTK in *; lia)
                  ltac:(rewrite HnL; exact (amem_rng_sub P0 NO (P0 + so) d (Am_P HNO) ltac:(subst so; lia) ltac:(lia)
                                              ltac:(subst so; lia)))
                  ltac:(rewrite HnL; unfold ADLER_FR6A; exact DPS)
                  (la_inv _ _ _ K3) (proj1 (la_rt _ _ _ K3))
                  ltac:(unfold ADLER_FR6A; exact (proj2 (stkk_split MT CSP 22 Hm8 H16 ltac:(lia) StkT)))
                  ltac:(intros _; rewrite HnL; exact (shz_sub MT P0 NO (P0 + so) d ltac:(lia) ltac:(subst so; lia) Hn0
                                                 ltac:(subst so; lia) P60 (ShPT ltac:(lia))))
                  ltac:(apply ret_ok_even; reflexivity) B1r
                  ltac:(change (reg_get R2 2) with (getr R2 2); iaA_keepr; exact F2) B10
                  ltac:(change (reg_get R2 11) with (getr R2 11); rewrite B11; f_equal; subst so; lia)
                  ltac:(change (reg_get R2 12) with (getr R2 12); rewrite B12, HnL; reflexivity)
                  Rimg ltac:(eapply rng_sub; [exact Rcs | unfold ADLER_FR6A, IA_CSTK in *; lia
                                             | unfold ADLER_FR6A, IA_CSTK in *; lia])
                  ltac:(rewrite HnL; eapply rng_sub; [exact RO | subst so; lia | subst so; lia])
                  ltac:(intros _; rewrite HnL; exact (sh_rng_sub RNG P0 NO (P0 + so) d ltac:(lia) ltac:(subst so; lia)
                                                        Hn0 ltac:(subst so; lia) ROs)))
        as (R3 & M3 & MS3 & A10 & A2 & Fr3 & AG3 & GR3 & INV3 & STK3).
      assert (EA : adler32_z_spec (is_check s) (P0 + so) dd = ck_A s c r1).
      { rewrite <- (iadler32_upd_spec (is_check s) (P0 + so) dd) by (subst so; lia).
        unfold ck_A, UPDATE_CHECK_bytes, ck_s2. cbn [is_flags iset_total]. rewrite F0. cbn [Z.eqb negb].
        rewrite Eout. f_equal. unfold dd.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Check2.bZ_cbytes (ic_outbuf c) so (Z.to_nat d)) as HbZ. rewrite Z2Nat.id in HbZ by lia.
        exact (HbZ Hbm). }
      assert (HA : 0 <= ck_A s c r1 < 2 ^ 64).
      { unfold ck_A, UPDATE_CHECK_bytes, ck_s2. cbn [is_flags iset_total]. rewrite F0. cbn [Z.eqb negb].
        apply iadler32_upd_range. }
      rewrite EA in A10.
      pose proof (lmemA_stk v (mkW (ck_s2 s r1) (ck_c2 c r1) r1n) MT M3 22 C K3 ltac:(lia) AG3 GR3 INV3 STK3 Hput1) as HM3.
      pose proof (mfA_stk v C (ir_put r1) MT M3 22 ltac:(lia) AG3 GR3) as MF3.
      pose proof (la_sh _ _ _ HM3) as (Zs3 & Zz3 & _).
      pose proof (ia_fs v _ _ 480 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C480'.
      pose proof (ia_fs v _ _ 328 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C328'.
      pose proof (ia_fs v _ _ 448 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C448'.
      pose proof (ia_fs v _ _ 352 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C352'.
      pose proof (ia_fs v _ _ 408 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C408'.
      pose proof (ia_fs v _ _ 400 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C400'.
      pose proof (isl_wrap s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM3)) as CW4'.
      rewrite Es2 in CW4'. cbn [w_s is_wrap iset_head iset_total] in CW4'.
      assert (CW1' : cell s6a_segs M3 (S + 16) 1 (is_wrap s)).
      { unfold cell in *. rewrite (rdn_firstn s6a_segs M3 4 (zw (S + 16)) _ 1 CW4') by lia.
        rewrite firstn_Z_to_le_bytes by lia. reflexivity. }
      pose proof (la_map_S _ _ _ HM3) as MS3'. unfold mapped in MS3'.
      pose proof (la_map_Z _ _ _ HM3) as MZ3. unfold mapped in MZ3.
      destruct (ick_aft M3 R3 FA S ZP FK (ck_A s c r1) (is_wrap s) RNG
                  ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F21)
                  ltac:(change (getr R3 10) with (reg_get R3 10); exact A10)
                  ltac:(iaA_keepr; exact B19) ltac:(iaA_keepr; exact G22)
                  HFA HFAa HS HSa HZ HZa (ia_FK _ C) HA Hw8 W4 DS DZS DZF AmS AmZ AmF Zs3 Zz3
                  C480' C328' C448' C352' C408' C400' CW1'
                  ltac:(intros y Hy; apply MS3'; lia) ltac:(intros y Hy; apply MZ3; lia) FpF FpS FpSs FpZ FpZs)
        as (R4 & MS4 & E1r & E15 & E13 & E12 & FR4).
      exists R4, (wbytes (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 (ck_A s c r1))) (zw (ZP + 96))
                         (Z_to_le_bytes 8 (ck_A s c r1))).
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))|].
      split; [exact (CKAD M3 (ck_A s c r1) HM3 HA)|].
      split; [cbn [is_check iset_check]; exact HA|].
      split; [unfold LFIXA; repeat split; first [exact E1r | exact E15 | iaA_keepr; assumption]|].
      split; [iaA_keepr; exact G20|]. split; [iaA_keepr; exact G23|]. split; [iaA_keepr; exact G25|].
      split; [exact E13|]. split; [iaA_keepr; exact G26|].
      eapply MFRAMEA_trans; [exact MFT|]. eapply MFRAMEA_trans; [exact MF3|].
      eapply MFRAMEA_trans; [| mfw]. mfw.
    -
      assert (Fn : szwrap 32 (is_flags s mod 2 ^ 32) mod 2 ^ 64 <> 0).
      { rewrite szwrap_mod by lia. rewrite szwrap32_small by lia.
        destruct (Z_lt_le_dec (is_flags s) 0) as [Fl|Fp].
        - rewrite <- (Z.mod_unique (is_flags s) (2 ^ 64) (-1) (is_flags s + 2 ^ 64)) by lia. lia.
        - rewrite Z.mod_small by lia. exact F0. }
      destruct (ick_uc M R FA S ZP (I0 + ir_next r1) (ic_total_out c) (is_total s) (ir_out r1) (ir_left r1) (is_wrap s)
                  RNG F9 F21 G13 G22 HFA HFAa HS HSa HZ HZa ltac:(lia_nd) Htout Htot ltac:(lia_nd) ltac:(lia_nd) Hw8 DS DZS
                  DZF AmS AmZ AmF Zs Zz C240 Y40 C496 C424 C272 CT C480 C400 CW1 C448 WS WZ FpF FpS FpSs FpZ FpZs
                  (is_check s) (is_flags s mod 2 ^ 32) (P0 + ir_put r1) Hck ltac:(apply Z.mod_pos_bound; lia_nd)
                  ltac:(lia_nd) C352 CK CF32 C464 W4 OL Fn)
        as (R2 & MS2 & B1r & B10 & B11 & B12 & B19 & FR2).
      assert (RIs : rng RNG IMGSH6A_RLO IMGSH6A_RLEN).
      { pose proof (fa_shimg v RNG FP) as K. unfold nshz in K. rewrite Z2Nat.id in K by (compute; discriminate).
        unfold shadow_of, SHB in K. unfold IMGSH6A_RLO, IMGSH6A_RLEN. exact K. }
      assert (DPS : P0 + so + d <= CSP - 144 \/ CSP <= P0 + so).
      { destruct (Z_le_gt_dec (P0 + so + d) (CSP - 144)) as [L|L]; [left; exact L | right].
        destruct (Z_le_gt_dec CSP (P0 + so)) as [L'|L']; [exact L'|exfalso].
        destruct (DPC (Z.max (P0 + so) (CSP - 144)) ltac:(subst so; lia_nd)) as (N1 & _). unfold IA_CSTK in N1. lia_nd. }
      assert (TABST : ck_tabs_shz0 MT).
      { apply (ck_tabs_agreeF M MT [(ZP + 40, 8); (S + 48, 8)] FA ZP S CSP AmF AmZ AmS CHi).
        - intros x Hx. unfold stk_out. cbn [app in_franges] in Hx |- *. lia.
        - subst MT. unfold ck_memT.
          repeat (apply agree_out_wbytes;
                  [| lia | rewrite length_Z_to_le_bytes'; cbn; lia
                   | rewrite length_Z_to_le_bytes'; intros y Hy; cbn [in_franges]; cbn in Hy; lia]).
          apply agree_out_refl.
        - exact TABS. }
      destruct (Ck6aProofF.crc32_run6aF_ok RNG MT R2 (is_check s) (P0 + so) dd CSP (zw ick_RC) Hrdn Hck
                  ltac:(subst so; lia_nd) ltac:(rewrite HnL; lia_nd)
                  ltac:(unfold CRC_FR6A, IA_CSTK, HIGHMEM_LO in *; lia_nd) ltac:(lia_nd)
                  ltac:(intros x Hx; apply (la_map_cs _ _ _ K3); unfold CRC_FR6A, IA_CSTK in *; lia_nd)
                  ltac:(rewrite HnL; exact (amem_rng_sub P0 NO (P0 + so) d (Am_P HNO) ltac:(subst so; lia_nd) ltac:(lia_nd)
                                              ltac:(subst so; lia_nd)))
                  ltac:(rewrite HnL; unfold CRC_FR6A; exact DPS)
                  (la_inv _ _ _ K3) (proj1 (la_rt _ _ _ K3)) TABST
                  ltac:(unfold CRC_FR6A; exact (proj2 (stkk_split MT CSP 18 Hm8 H16 ltac:(lia_nd) StkT)))
                  ltac:(intros _; rewrite HnL; exact (shz_sub MT P0 NO (P0 + so) d ltac:(lia_nd) ltac:(subst so; lia_nd) Hn0
                                                 ltac:(subst so; lia_nd) P60 (ShPT ltac:(lia_nd))))
                  ltac:(apply ret_ok_even; reflexivity) B1r
                  ltac:(change (reg_get R2 2) with (getr R2 2); iaA_keepr; exact F2) B10
                  ltac:(change (reg_get R2 11) with (getr R2 11); rewrite B11; f_equal; subst so; lia_nd)
                  ltac:(change (reg_get R2 12) with (getr R2 12); rewrite B12, HnL; reflexivity)
                  Rimg RIs ltac:(eapply rng_sub; [exact Rcs | unfold CRC_FR6A, IA_CSTK in *; lia_nd
                                                 | unfold CRC_FR6A, IA_CSTK in *; lia_nd])
                  ltac:(rewrite HnL; eapply rng_sub; [exact RO | subst so; lia_nd | subst so; lia_nd])
                  ltac:(intros _; rewrite HnL; exact (sh_rng_sub RNG P0 NO (P0 + so) d ltac:(lia_nd) ltac:(subst so; lia_nd)
                                                        Hn0 ltac:(subst so; lia_nd) ROs)))
        as (R3 & M3 & MS3 & A10 & A2 & Fr3 & AG3 & GR3 & INV3 & STK3).
      assert (EA : crc32_upd (is_check s) (map (fun b : byte => bv_unsigned b) dd) = ck_A s c r1).
      { unfold ck_A, UPDATE_CHECK_bytes, ck_s2. cbn [is_flags iset_total]. rewrite (proj2 (Z.eqb_neq _ _) F0).
        cbn [negb]. unfold crc32_upd, icrc32_upd. rewrite Eout. f_equal. unfold dd.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Check2.bZ_cbytes (ic_outbuf c) so (Z.to_nat d)) as HbZ. rewrite Z2Nat.id in HbZ by lia.
        exact (HbZ Hbm). }
      assert (HA : 0 <= ck_A s c r1 < 2 ^ 64).
      { rewrite <- EA.
        assert (Hb8 : Forall (fun b => 0 <= b < 256) (map (fun b : byte => bv_unsigned b) dd)).
        { apply Forall_forall. intros b Hb. apply in_map_iff in Hb. destruct Hb as (y & <- & _).
          pose proof (bv_unsigned_in_range _ y) as Ry. unfold bv_modulus in Ry. change (2 ^ Z.of_N 8) with 256 in Ry.
          exact Ry. }
        pose proof (icrc32_upd_range (is_check s) _ Hb8) as K. unfold icrc32_upd in K. unfold crc32_upd. lia. }
      rewrite EA in A10.
      pose proof (lmemA_stk v (mkW (ck_s2 s r1) (ck_c2 c r1) r1n) MT M3 18 C K3 ltac:(lia) AG3 GR3 INV3 STK3 Hput1) as HM3.
      pose proof (mfA_stk v C (ir_put r1) MT M3 18 ltac:(lia) AG3 GR3) as MF3.
      pose proof (la_sh _ _ _ HM3) as (Zs3 & Zz3 & _).
      pose proof (ia_fs v _ _ 480 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C480'.
      pose proof (ia_fs v _ _ 328 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C328'.
      pose proof (ia_fs v _ _ 448 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C448'.
      pose proof (ia_fs v _ _ 352 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C352'.
      pose proof (ia_fs v _ _ 408 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C408'.
      pose proof (ia_fs v _ _ 400 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C400'.
      pose proof (isl_wrap s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM3)) as CW4'.
      rewrite Es2 in CW4'. cbn [w_s is_wrap iset_head iset_total] in CW4'.
      assert (CW1' : cell s6a_segs M3 (S + 16) 1 (is_wrap s)).
      { unfold cell in *. rewrite (rdn_firstn s6a_segs M3 4 (zw (S + 16)) _ 1 CW4') by lia.
        rewrite firstn_Z_to_le_bytes by lia. reflexivity. }
      pose proof (la_map_S _ _ _ HM3) as MS3'. unfold mapped in MS3'.
      pose proof (la_map_Z _ _ _ HM3) as MZ3. unfold mapped in MZ3.
      destruct (ick_aftc M3 R3 FA S ZP FK (ck_A s c r1) (is_wrap s) RNG
                  ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F21)
                  ltac:(change (getr R3 10) with (reg_get R3 10); exact A10)
                  ltac:(iaA_keepr; exact B19) ltac:(iaA_keepr; exact G22)
                  HFA HFAa HS HSa HZ HZa (ia_FK _ C) HA Hw8 W4 DS DZS DZF AmS AmZ AmF Zs3 Zz3
                  C480' C328' C448' C352' C408' C400' CW1'
                  ltac:(intros y Hy; apply MS3'; lia) ltac:(intros y Hy; apply MZ3; lia) FpF FpS FpSs FpZ FpZs)
        as (R4 & MS4 & E1r & E15 & E13 & E12 & FR4).
      exists R4, (wbytes (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 (ck_A s c r1))) (zw (ZP + 96))
                         (Z_to_le_bytes 8 (ck_A s c r1))).
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))|].
      split; [exact (CKAD M3 (ck_A s c r1) HM3 HA)|].
      split; [cbn [is_check iset_check]; exact HA|].
      split; [unfold LFIXA; repeat split; first [exact E1r | exact E15 | iaA_keepr; assumption]|].
      split; [iaA_keepr; exact G20|]. split; [iaA_keepr; exact G23|]. split; [iaA_keepr; exact G25|].
      split; [exact E13|]. split; [iaA_keepr; exact G26|].
      eapply MFRAMEA_trans; [exact MFT|]. eapply MFRAMEA_trans; [exact MF3|].
      eapply MFRAMEA_trans; [| mfw]. mfw.
  Qed.
End P8.
End FXG.
