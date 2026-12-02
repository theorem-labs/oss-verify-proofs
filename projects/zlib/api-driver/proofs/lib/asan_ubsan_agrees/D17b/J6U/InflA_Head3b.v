(*        (E12 follow-up,           ): InflA_Head3's second part (Module InflA_Head2: head_ok and its helpers), split
   off for the         cold bound; InflA_Head3 aliases the module under its old path. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflA_Head3a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*      step 3,      text-local (         ,               ) *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3,      text-local (         ,               ) *)
(*      step 2 (         ,               ): hide the context disjunctions from a symbolic run's lia calls *)
Local Ltac hide_disj17 := repeat match goal with H : ?A \/ ?B |- _ => change (@id Prop (A \/ B)) in H end.

Module InflA_Head2.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inflate OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvKit OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.IS6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflRod6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6b OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflNeed6 InflA_Head1.
Import ListNotations.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3,      text-local (         ,               ) *)
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (             ;          step 1): no cleanup pass in lia *)
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition INV31 : Z := 0xef7bdef7bdef7bdf.

Lemma mod31_magic : forall x, 0 <= x < 2 ^ 64 ->
  ((x * INV31) mod 2 ^ 64 <? MOD31_MAGIC) = (x mod 31 =? 0).
Proof using.
  intros x Hx.
  assert (HI : (31 * INV31) mod 2 ^ 64 = 1) by reflexivity.
  assert (HC : 31 * (MOD31_MAGIC - 1) = 2 ^ 64 - 16) by reflexivity.
  set (y := (x * INV31) mod 2 ^ 64).
  assert (Hy : 0 <= y < 2 ^ 64) by (subst y; apply Z.mod_pos_bound; lia).
  assert (E31 : (31 * y) mod 2 ^ 64 = x).
  { subst y. rewrite Z.mul_mod_idemp_r by lia. rewrite (Z.mul_comm x INV31), Z.mul_assoc.
    rewrite <- Z.mul_mod_idemp_l by lia. rewrite HI. rewrite Z.mul_1_l. apply Z.mod_small. exact Hx. }
  unfold MOD31_MAGIC in *.
  destruct (Z.ltb_spec y 595056260442243601) as [LT|GE]; destruct (Z.eqb_spec (x mod 31) 0) as [D|ND]; try reflexivity; exfalso.
  - apply ND. rewrite <- E31. rewrite (Z.mod_small (31 * y) (2 ^ 64)) by lia. rewrite Z.mul_comm. apply Z.mod_mul. lia.
  - pose proof (Z.div_mod x 31 ltac:(lia)) as E. rewrite D, Z.add_0_r in E.
    assert (Hq : 0 <= x / 31 <= 595056260442243601 - 1) by (split; [apply Z.div_pos; lia | ]; apply Z.div_le_upper_bound; lia).
    assert (Ey : y = x / 31).
    { subst y. rewrite E at 1. rewrite <- Z.mul_assoc, (Z.mul_comm 31), <- Z.mul_assoc. rewrite <- Z.mul_mod_idemp_r by lia.
      rewrite (Z.mul_comm INV31 31), HI, Z.mul_1_r. apply Z.mod_small. lia. }
    lia.
Qed.

(* [comment removed for export] *)
Definition INV31X : Z := -38083600668303590433.
Lemma hx_exec : forall h, 0 <= h < 2 ^ 64 -> (h * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + h / 2 ^ 8 = hx h.
Proof using.
  intros h Hh. unfold hx. f_equal.
  rewrite <- (Z.mod_small (h mod 2 ^ 8 * 2 ^ 8) (2 ^ 16)) by (pose proof (Z.mod_pos_bound h (2 ^ 8) ltac:(lia)); lia).
  rewrite <- !Z.shiftl_mul_pow2 by lia. rewrite <- !Z.shiftr_div_pow2 by lia. rewrite <- !Z.land_ones by lia.
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.shiftr_spec, !Z.land_spec by lia.
  destruct (Z_lt_le_dec n 16).
  - rewrite (Z.ones_spec_low 16 n) by lia. rewrite (Z.ones_spec_low 64 (n + 48)) by lia. rewrite !andb_true_r.
    rewrite Z.shiftl_spec by lia. destruct (Z_lt_le_dec n 8).
    + rewrite (Z.shiftl_spec_low _ 8 n) by lia. rewrite Z.testbit_neg_r by lia. reflexivity.
    + rewrite Z.shiftl_spec_high by lia. rewrite Z.land_spec, Z.ones_spec_low by lia. rewrite andb_true_r. f_equal. lia.
  - rewrite (Z.ones_spec_high 16 n) by lia. rewrite (Z.ones_spec_high 64 (n + 48)) by lia. rewrite !andb_false_r. reflexivity.
Qed.
Lemma inv31_exec : forall x, (x * INV31X) mod 2 ^ 64 = (x * INV31) mod 2 ^ 64.
Proof using. intros x. rewrite <- Z.mul_mod_idemp_r by lia. change (INV31X mod 2 ^ 64) with INV31. reflexivity. Qed.

(* [comment removed for export] *)
Lemma land_pow2_0 : forall x n, 0 <= n -> (Z.land x (2 ^ n) = 0 <-> Z.testbit x n = false).
Proof using.
  intros x n Hn. split.
  - intros H. apply (f_equal (fun z => Z.testbit z n)) in H. rewrite Z.land_spec, Z.pow2_bits_true, andb_true_r, Z.bits_0 in H by lia. exact H.
  - intros H. apply Z.bits_inj'. intros m Hm. rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec n m) as [<-|NE]; [rewrite H; reflexivity | apply andb_false_r].
Qed.
Lemma szwrap64_nonneg : forall y, 0 <= y < 2 ^ 64 -> (0 <= szwrap 64 y <-> y < 2 ^ 63).
Proof using.
  intros y Hy. unfold szwrap. change (2 ^ (64 - 1)) with (2 ^ 63).
  destruct (Z_lt_le_dec y (2 ^ 63)) as [L|G].
  - rewrite Z.mod_small by lia. lia.
  - rewrite <- (Z.mod_unique_pos (y + 2 ^ 63) (2 ^ 64) 1 (y + 2 ^ 63 - 2 ^ 64)) by lia. lia.
Qed.
Lemma lt63_testbit : forall y, 0 <= y < 2 ^ 64 -> (y < 2 ^ 63 <-> Z.testbit y 63 = false).
Proof using.
  intros y Hy. rewrite Z.testbit_false by lia. split.
  - intros L. rewrite Z.div_small by lia. reflexivity.
  - intros H. destruct (Z_lt_le_dec y (2 ^ 63)) as [L|G]; [exact L|]. exfalso.
    assert (E : y / 2 ^ 63 = 1).
    { symmetry. apply Z.div_unique_pos with (r := y - 2 ^ 63); lia. }
    rewrite E in H. cbv in H. discriminate.
Qed.
Lemma bit13_exec : forall h, 0 <= h < 2 ^ 64 ->
  (Z.land (h / 2 ^ 4) 512 =? 0) = (0 <=? szwrap 64 (h * 2 ^ 50)).
Proof using.
  intros h Hh. rewrite <- (szwrap_mod 64 (h * 2 ^ 50)) by lia.
  assert (Hy : 0 <= (h * 2 ^ 50) mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
  assert (T1 : Z.testbit (h / 2 ^ 4) 9 = Z.testbit h 13) by (rewrite Z.div_pow2_bits by lia; reflexivity).
  assert (T2 : Z.testbit ((h * 2 ^ 50) mod 2 ^ 64) 63 = Z.testbit h 13).
  { rewrite Z.mod_pow2_bits_low by lia. rewrite Z.mul_pow2_bits by lia. reflexivity. }
  replace 512 with (2 ^ 9) by reflexivity.
  destruct (Z.eqb_spec (Z.land (h / 2 ^ 4) (2 ^ 9)) 0) as [E|NE]; destruct (Z.leb_spec 0 (szwrap 64 ((h * 2 ^ 50) mod 2 ^ 64))) as [G|L]; try reflexivity; exfalso.
  - apply (proj1 (land_pow2_0 (h / 2 ^ 4) 9 ltac:(lia))) in E. rewrite T1, <- T2 in E.
    apply (proj2 (lt63_testbit _ Hy)) in E. apply (proj2 (szwrap64_nonneg _ Hy)) in E. lia.
  - apply NE. apply (proj2 (land_pow2_0 (h / 2 ^ 4) 9 ltac:(lia))). rewrite T1, <- T2.
    apply (proj1 (lt63_testbit _ Hy)). apply (proj1 (szwrap64_nonneg _ Hy)). exact G.
Qed.

(* [comment removed for export] *)
End FXG.
Ltac wrap_brc Hw :=
  lazymatch goal with
  | |- _ mod _ <> _ => clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; cbv; discriminate
  | |- _ <> _ mod _ => clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; cbv; discriminate
  | |- _ mod _ = _ => clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; reflexivity
  | |- _ / _ = _ => clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; reflexivity
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section HeadBody.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).
  Ltac open_hje HJ :=
    let X := fresh in pose proof HJ as X; unfold HJE in X;
    destruct X as (HF & G9 & G22 & G14 & G19 & G26 & G12); open_fixa HF.
  (* [comment removed for export] *)
  Definition hje_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209);
     (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat);
     (20, EAdd (EVar 43%nat) (EVar 44%nat)); (27, EVar 36%nat); (12, EVar 41%nat)].

  (* [comment removed for export] *)
  Definition ilAd : cfg := CFG [] [] [EVar 32%nat] [] [].

  Lemma MFRAME_of_scratch : forall p M M',
    agree_out (SCR v) M M' -> (forall x : word, M x <> None -> M' x <> None) -> MFRAME v p p M M'.
  Proof using.
    intros p M M' Hag Hg. split; [lia|]. split; [exact Hg|].
    intros x N1 N2 N3 N4. apply Hag. unfold SCR, INF_FRAME, INF_SCRATCH in *. clear - N1. intros [Hin | Hin]; [| exact Hin]. lia.
  Qed.

  Lemma adler_null6 : forall R M (ra : Z),
    getr R 11 = zw 0 -> getr R 12 = zw 0 -> getr R 1 = zw ra -> getr R 2 = zw (cv_sp v - 256) -> 0 <= ra < 2 ^ 64 -> ra mod 2 = 0 ->
    mapped M (cv_sp v - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH) ->
    exists R' M', msteps s6u_segs (mkst R (Z_to_bv 64 AddrU.f_adler32) M s6u_rom) (mkst R' (Z_to_bv 64 ra) M' s6u_rom)
      /\ getr R' 10 = zw 1 /\ (forall rg, reg_in rg [12; 10; 13; 14]%bv = false -> getr R' rg = getr R rg)
      /\ agree_out (SCR v) M M' /\ (forall x : word, M x <> None -> M' x <> None).
  Proof using C.
    intros R M ra G11 G12 G1 G2 Hra Hra2 Hmap. pose proof (ic_sp _ C) as Csp. unfold INF_FRAME, INF_SCRATCH, IMG6_TOP in Csp, Hmap. unfold mapped in Hmap.
    symex s6u_segs ilAd 40%nat [true; true] (@nil (option expr))
      [(11, ELit 0); (12, ELit 0); (1, EVar 32%nat); (2, EVar 33%nat)] [(32%nat, 2 ^ 64); (33%nat, 2 ^ 63)] NoRegions [ra; cv_sp v - 256] NoVals F0 F0'
      (mkst R (Z_to_bv 64 AddrU.f_adler32) M s6u_rom) R' HR' Hfr Hms.
    all: try arm_side.
    all: try match goal with |- ?G => idtac "ADLNULL LEFT" G end.
    { rewrite land_m2_even by exact Hra2. reflexivity. }
    lazymatch type of Hms with msteps _ _ (mkst _ _ ?Mx _) => exists R', Mx end.
    split; [by_run Hms|]. symex_reg HR' (10%bv : reg) as G10'. split; [exact G10'|]. split; [fr_weak Hfr|].
    split.
    - do 13 (apply (agree_scratch_store v C); [| unfold INF_FRAME, INF_SCRATCH; clear - Csp; lia | unfold INF_FRAME, INF_SCRATCH; cbn; clear - Csp; lia]). apply agree_out_refl.
    - intros x Hx. repeat apply wbytes_grows. exact Hx.
  Qed.

  (* [comment removed for export] *)
  Ltac regs_via3 HfrD Hfr3 :=
    repeat match goal with |- _ /\ _ => split end;
    try (rewrite HfrD by reflexivity);
    first [ assumption
          | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end
          | match goal with |- ?G => idtac "REGS3 LEFT" G end ].

  (* [comment removed for export] *)
  Definition pinsB : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (9, EAdd (EVar 37%nat) (EVar 38%nat));
     (20, EAdd (EVar 43%nat) (EVar 44%nat)); (27, EVar 36%nat); (25, EVar 40%nat); (10, ELit 1)].

  (* [comment removed for export] *)
  (** E9z step 3 (      ): the scalar store of wbits (ISLayout field 10, + 56, 4 bytes) *)
  Lemma is6_upd_wbits_h : forall mem S p s {h : Z} val,
    is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
    is6_scalars (wbytes mem (zw (S + 68)) (Z_to_le_bytes 4 val)) S p (iset_head (iset_wbits s val) h).
  Proof using.
    intros mem S p s h val H HS0 HS1. rewrite is6_scalars_isl in *.
    exact (fields_write_field s6u_segs mem S _ _ isl_SIZE 10 68 4%nat val H eq_refl
             ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
  Qed.

  (* E12 follow-up (      ): head_ok's first case; the second and head_ok are InflA_Head3c's *)
  Lemma head_ok0 : forall s c r1 R M, is_wbits s = 0 ->
    is_mode s = HEAD -> (is_wrap s = 1 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 7) -> (is_wbits s = 0 \/ 8 <= is_wbits s <= 23) -> cv_hd v = 0 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HJE v (is_wrap s) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c -> 16 <= ir_bits r1 ->
    (((ir_hold r1 * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + ir_hold r1 / 2 ^ 8) * -38083600668303590433) mod 2 ^ 64 < 595056260442243601 ->
    ir_hold r1 mod 2 ^ 4 = 8 -> ~ 15 < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8 -> (is_wbits s = 0 \/ ~ is_wbits s < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) ->
    let len := (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8 in
    let r2 := irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4) in
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1038))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M
           (ARun tt (mkW (iset_mode (iset_check (iset_flags (iset_dmax (if is_wbits s =? 0 then iset_wbits s len else s) (2 ^ len)) 0) 1) (if negb (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0) then DICTID else TYPE))
                         (icset_adler c 1) (irset_bits (irset_hold r2 0) 0))) R' M' pc'.
  Proof using C.
    intros s c r1 R M W0 Hmode Hw Hwb Hhd HM HRC HX HJ RI CI Hb16 DV M8 BW BW2 len r2. open_hje HJ.
    rewrite (proj2 (Z.eqb_eq _ _) W0). cbv iota.
    { (* wbits = 0 *)
      open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_rinv RI. open_cinv CI. open_frame Mfr. unfold mapped in *.
      assert (Hwb24 : 0 <= is_wbits s < 24) by (clear - Hwb; lia).
      change (@id Prop (is_wbits s = 0 \/ 8 <= is_wbits s <= 23)) in Hwb. clear BW2.
      assert (WN0 : cv_WN v = 0) by (destruct Xwbits as (_ & [E | (E & _)]); [exact E | exfalso; rewrite W0 in E; clear - E; lia]).
      assert (Hlen8 : 8 <= len <= 23) by (subst len; clear - BW; pose proof (Z.mod_pos_bound (ir_hold r1 / 2 ^ 4) (2 ^ 4) ltac:(lia)); lia).
      assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
      pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
      pose proof (is6_wbits_h _ _ _ _ Msc) as C56.
      assert (Hwr : 0 <= is_wrap s < 8) by (clear - Hw; lia). assert (Hw1 : (Z.land (is_wrap s) 1 =? 0) = false) by (clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; reflexivity).
      pose proof (mod31_cell M Mrod : cell s6u_segs M (0 + AddrU.a_inflate_10) 8 595056260442243601) as Crod.
      unfold head_B. cbn [w_s w_c w_r].
      assert (Hhx : 0 <= hx (ir_hold r1) < 2 ^ 57).
      { unfold hx. pose proof (Z.mod_pos_bound (ir_hold r1) (2 ^ 8) ltac:(lia)).
        assert (0 <= ir_hold r1 / 2 ^ 8 < 2 ^ 56) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]). lia. }
      assert (Hq4 : 0 <= ir_hold r1 / 2 ^ 4 < 2 ^ 60) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
      assert (Hm4 : 0 <= (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 < 16) by (apply Z.mod_pos_bound; lia).
      assert (Hm4' : 0 <= ir_hold r1 mod 2 ^ 4 < 16) by (apply Z.mod_pos_bound; lia).
      assert (BW' : ~ 7 < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4) by (clear - BW; lia).
      (* [comment removed for export] *)
      hide_disj17.
      arm_symexP hje_pins ilS 60%nat [true; false; false; false; false; true; false]
        [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 595056260442243601); RVal (EVar 46%nat)]
        [(14, EVar 45%nat)] [(45%nat, 8); (46%nat, 24)] v r1 [is_wrap s; is_wbits s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1038))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try wrap_brc Hw.
      all: try arm_side.
      all: try match goal with |- ?G => idtac "LEFTA" G end.
      set (k := (ir_hold r1 / 2 ^ 4) mod 2 ^ 4) in *.
      assert (Edm : zaluw ALU_SLL 256 k = 2 ^ len).
      { rewrite zaluw_sll_small; [| lia | clear - Hm4; lia | clear - BW' Hm4; assert (2 ^ k <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia); lia].
        subst len. change 256 with (2 ^ 8). rewrite <- Z.pow_add_r by lia. f_equal. lia. }
      rewrite Edm in Hms1.
      (* E9z step 3 (      ): wbits = 0: `sw a3, 56(s11)`, wbits := len, before the flags / dmax stores *)
      set (MW := wbytes M (zw (cv_S v + 68)) (Z_to_le_bytes 4 len)).
      lazymatch type of Hms1 with msteps _ _ (mkst _ _ (wbytes (wbytes (wbytes M ?a0 ?b0) _ _) _ _) _) =>
        assert (Eb0 : b0 = Z_to_le_bytes 4 len) by (subst len k; f_equal; rewrite ?Z.mod_small by lia; lia);
        rewrite Eb0 in Hms1; change (wbytes M a0 (Z_to_le_bytes 4 len)) with MW in Hms1 end.
      assert (HMW : LMEM v (mkW (iset_wbits s len) c r1) MW).
      { apply (LMEM_store_scalar v C s c r1 _ M 68 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_wbits_h M (cv_S v) _ s len Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      set (MA1 := wbytes MW (zw (cv_S v + 28)) (Z_to_le_bytes 4 0)) in *.
      set (MA := wbytes MA1 (zw (cv_S v + 32)) (Z_to_le_bytes 4 (2 ^ len))) in *.
      set (sA := iset_dmax (iset_flags (iset_wbits s len) 0) (2 ^ len)).
      assert (HMA1 : LMEM v (mkW (iset_flags (iset_wbits s len) 0) c r1) MA1).
      { apply (LMEM_store_scalar v C (iset_wbits s len) c r1 _ MW 28 _ HMW); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_flags_h MW (cv_S v) _ (iset_wbits s len) 0 (lm_sc _ _ _ HMW)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HMA : LMEM v (mkW sA c r1) MA).
      { apply (LMEM_store_scalar v C _ c r1 _ MA1 32 _ HMA1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_dmax_h MA1 (cv_S v) _ _ _ (lm_sc _ _ _ HMA1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      (* [comment removed for export] *)
      symex_reg HR1 (11%bv : reg) as A11. symex_reg HR1 (12%bv : reg) as A12. symex_reg HR1 (1%bv : reg) as A1.
      assert (A2 : getr R1 2 = zw (cv_sp v - 256)) by (rewrite (Hfr1 (2%bv : reg) eq_refl); exact G2).
      assert (HmapA : mapped MA (cv_sp v - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH)) by (subst MA MA1; apply mapped_wbytes; apply mapped_wbytes; exact (lm_map_f _ _ _ HMW)).
      destruct (adler_null6 R1 MA (addr! (AddrU.f_inflate + 0x2388)) A11 A12 A1 A2 ltac:(lia) ltac:(reflexivity) HmapA) as (R2 & MA' & Hms2 & B10 & Hfr2 & HagA & HgA).
      assert (HMA' : LMEM v (mkW sA c r1) MA') by (exact (LMEM_agree_scratch v C sA c r1 MA MA' HMA Hput HagA HgA)).
      (* [comment removed for export] *)
      pose proof HMA' as HMA''. clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W.
      clear Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb.
      open_lmem HMA''. open_frame Mfr. unfold mapped in *.
      assert (B2 : getr R2 2 = zw (cv_sp v - 256)) by (rewrite (Hfr2 (2%bv : reg) eq_refl); exact A2).
      assert (B27 : getr R2 8 = zw (cv_S v)) by (rewrite (Hfr2 (8%bv : reg) eq_refl), (Hfr1 (8%bv : reg) eq_refl); exact G27).
      assert (B8 : getr R2 18 = zw (cv_ZP v)) by (rewrite (Hfr2 (18%bv : reg) eq_refl), (Hfr1 (18%bv : reg) eq_refl); exact G8).
      assert (B9 : getr R2 9 = zw (cv_P0 v + ir_put r1)) by (rewrite (Hfr2 (9%bv : reg) eq_refl), (Hfr1 (9%bv : reg) eq_refl); exact G9).
      assert (B19 : getr R2 20 = zw (cv_I0 v + ir_next r1)) by (rewrite (Hfr2 (20%bv : reg) eq_refl), (Hfr1 (20%bv : reg) eq_refl); exact G19).
      assert (B26 : getr R2 27 = zw (ir_have r1)) by (rewrite (Hfr2 (27%bv : reg) eq_refl), (Hfr1 (27%bv : reg) eq_refl); exact G26).
      assert (B22 : getr R2 25 = zw (ir_hold r1)) by (rewrite (Hfr2 (25%bv : reg) eq_refl), (Hfr1 (25%bv : reg) eq_refl); exact G22).
      assert (B3 : getr R2 3 = getr (cv_R0 v) 3) by (rewrite (Hfr2 (3%bv : reg) eq_refl), (Hfr1 (3%bv : reg) eq_refl); exact G3).
      assert (B4 : getr R2 4 = getr (cv_R0 v) 4) by (rewrite (Hfr2 (4%bv : reg) eq_refl), (Hfr1 (4%bv : reg) eq_refl); exact G4).
      clear HR1.
      rewrite bit13_exec by exact Rhold64.
      (* [comment removed for export] *)
      set (m := if negb (0 <=? szwrap 64 (ir_hold r1 * 2 ^ 50)) then DICTID else TYPE).
      assert (Hm : (0 <= szwrap 64 (ir_hold r1 * 2 ^ 50) /\ m = TYPE) \/ (szwrap 64 (ir_hold r1 * 2 ^ 50) < 0 /\ m = DICTID)).
      { subst m. destruct (Z.leb_spec 0 (szwrap 64 (ir_hold r1 * 2 ^ 50))); [left | right]; split; try reflexivity; lia. }
      assert (HB : exists R3,
        msteps s6u_segs (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2388))) MA' s6u_rom)
               (mkst R3 (Z_to_bv 64 pc6_disp)
                  (wbytes (wbytes (wbytes MA' (zw (cv_S v + 40)) (Z_to_le_bytes 8 1)) (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 1)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 m)) s6u_rom)
        /\ getr R3 1 = zw 16209 /\ getr R3 13 = zw (cv_ZP v) /\ getr R3 11 = zw (cv_flush v)
        /\ getr R3 25 = zw 0 /\ getr R3 19 = zw 0 /\ getr R3 26 = zw (cv_I0 v + ir_next r1) /\ getr R3 23 = zw (ir_have r1)
        /\ (forall rg, reg_in rg [10; 25; 19; 26; 23; 11; 13; 1]%bv = false -> getr R3 rg = getr R2 rg)).
      { destruct Hm as [[Hs ->] | [Hs ->]].
        - hide_disj17. arm_symexP (@nil (Z * expr)) ilS 30%nat [true]
            [RVal (EVar 35%nat); RVal (ELit 16209)]
            pinsB (@nil (nat * Z)) v r1 (@nil Z) NoVals F0
            (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2388))) MA' s6u_rom) R3 HR3 Hfr3 Hms3.
          all: try arm_side.
          all: match goal with |- ?G => idtac "LEFTB1" G end.
          exists R3. split; [by_run Hms3|].
          symex_reg HR3 (1%bv : reg) as Q1. symex_reg HR3 (13%bv : reg) as Q13. symex_reg HR3 (11%bv : reg) as Q11.
          symex_reg HR3 (25%bv : reg) as Q22. symex_reg HR3 (19%bv : reg) as Q18. symex_reg HR3 (26%bv : reg) as Q25. symex_reg HR3 (23%bv : reg) as Q24.
          repeat match goal with |- _ /\ _ => split end; try assumption. fr_weak Hfr3.
        - hide_disj17. arm_symexP (@nil (Z * expr)) ilS 30%nat [false]
            [RVal (EVar 35%nat); RVal (ELit 16209)]
            pinsB (@nil (nat * Z)) v r1 (@nil Z) NoVals F0
            (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2388))) MA' s6u_rom) R3 HR3 Hfr3 Hms3.
          all: try arm_side.
          all: match goal with |- ?G => idtac "LEFTB2" G end.
          exists R3. split; [by_run Hms3|].
          symex_reg HR3 (1%bv : reg) as Q1. symex_reg HR3 (13%bv : reg) as Q13. symex_reg HR3 (11%bv : reg) as Q11.
          symex_reg HR3 (25%bv : reg) as Q22. symex_reg HR3 (19%bv : reg) as Q18. symex_reg HR3 (26%bv : reg) as Q25. symex_reg HR3 (23%bv : reg) as Q24.
          repeat match goal with |- _ /\ _ => split end; try assumption. fr_weak Hfr3. }
      clear Hm. destruct HB as (R3 & Hms3 & Q1 & Q13 & Q11 & Q22 & Q18 & Q25 & Q24 & Hfr3).
      set (MB1 := wbytes MA' (zw (cv_S v + 40)) (Z_to_le_bytes 8 1)) in *.
      set (MB2 := wbytes MB1 (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 1)) in *.
      set (MB := wbytes MB2 (zw (cv_S v + 8)) (Z_to_le_bytes 4 m)) in *.
      set (r3 := mkIR (ir_next r1) (ir_have r1) (ir_put r1) (ir_left r1) 0 0 (ir_in r1) (ir_out r1) (ir_ret r1)).
      set (c' := icset_adler c 1).
      set (s' := iset_mode (iset_check (iset_flags (iset_dmax (iset_wbits s len) (2 ^ len)) 0) 1) m).
      assert (HMB1 : LMEM v (mkW (iset_check sA 1) c r3) MB1).
      { apply (LMEM_regs v (iset_check sA 1) c r1 c r3); [| reflexivity ..].
        apply (LMEM_store_scalar v C sA c r1 _ MA' 40 _ HMA'); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_check_h MA' (cv_S v) _ sA 1 (lm_sc _ _ _ HMA')); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HMB2 : LMEM v (mkW (iset_check sA 1) c' r3) MB2) by (exact (LMEM_store_adler v C _ c r3 MB1 1 HMB1 Hput)).
      assert (HMB : LMEM v (mkW s' c' r3) MB).
      { replace s' with (iset_mode (iset_check sA 1) m) by (subst s' sA; destruct s; reflexivity).
        apply (LMEM_store_scalar v C _ c' r3 _ MB2 8 _ HMB2); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_mode_h MB2 (cv_S v) _ _ m (lm_sc _ _ _ HMB2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (Hmv : m = TYPE \/ m = DICTID) by (subst m; destruct (0 <=? _); [left | right]; reflexivity).
      (* [comment removed for export] *)
      assert (Q2 : getr R3 2 = zw (cv_sp v - 256)) by (rewrite (Hfr3 (2%bv : reg) eq_refl); exact B2).
      assert (Q27 : getr R3 8 = zw (cv_S v)) by (rewrite (Hfr3 (8%bv : reg) eq_refl); exact B27).
      assert (Hsm : is_mode s' = m) by (subst s'; destruct s; reflexivity).
      assert (Hrange : HEAD <= is_mode s' <= HEAD + 30) by (rewrite Hsm; clear - Hmv; destruct Hmv as [E|E]; rewrite E; cbv [HEAD TYPE DICTID]; lia).
      destruct (disp6u v s' c' r3 R3 MB C HMB Q2 Q27 Hrange) as (R' & Hms4 & G26' & HfrD).
      pose proof (icset_adler_facts c 1) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
      exists R', MB, (arm6_pc (is_mode s')).
      split.
      { eapply msteps_trans; [| exact Hms4]. eapply msteps_trans; [| exact Hms3].
        eapply msteps_trans; [| exact Hms2]. subst MA MA1. by_run Hms1. }
      replace (irset_bits (irset_hold r2 0) 0) with r3 by (subst r2 r3; reflexivity).
      cbn [arm_post]. split; [reflexivity|]. split; [| split].
      - split; [exact HMB|]. split.
        { subst MB MB2 MB1. apply (RETC_regs v (mkW s c r1)); [| reflexivity].
          do 3 (apply (RETC_other _ C); [| solve [cbn; lia] | solve [cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia] | solve [retc_disj] ]).
          apply (RETC_agree_scratch v C _ MA MA'); [| exact HagA]. subst MA MA1 MW. retc_tower C HRC. }
        split.
        + unfold LX; cbn [w_s w_c w_r]. subst s' c' r3. rewrite E9. cbn [ir_in ir_ret].
          replace (is_wrap (iset_mode _ m)) with (is_wrap s) by (destruct s; reflexivity).
          replace (is_wbits (iset_mode _ m)) with len by (destruct s; reflexivity).
          replace (is_flags (iset_mode _ m)) with 0 by (destruct s; reflexivity).
          replace (is_mode (iset_mode _ m)) with m by (destruct s; reflexivity).
          replace (is_havedict (iset_mode _ m)) with (is_havedict s) by (destruct s; reflexivity).
          refine (conj _ (conj (conj (or_intror Hlen8) (or_introl WN0)) (conj _ (conj (or_introl eq_refl) (conj Xin (conj Xret (conj Xmsg (conj Xhd (conj _ _)))))))));
            [clear - Hw; destruct Hw as [E|[E|[E|E]]]; rewrite E; [left; left; right | right; right; left | left; left; left | right; right; right; right]; reflexivity
            | destruct Hmv as [-> | ->]; live_mode_tac | destruct Hmv as [-> | ->]; bk_side | destruct Hmv as [-> | ->]; fg_side].
        + unfold LREG_arm. split; [| split].
          * unfold LFIX, INF_FRAME. regs_via3 HfrD Hfr3.
          * unfold LVARS; cbn [w_r r3 ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next]. regs_via3 HfrD Hfr3.
          * intros _; exact G26'.
      - subst s'. split; [destruct s; reflexivity | split; [destruct s; reflexivity |]].
        cbn [w_s]. rewrite W0. reflexivity.
      - subst MB MB2 MB1 r3. cbn [ir_put].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_trans v (ir_put r1) (ir_put r1) (ir_put r1) M MA MA'); [| exact (MFRAME_of_scratch (ir_put r1) MA MA' HagA HgA)].
        subst MA MA1 MW.
        do 3 (apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
        apply MFRAME_refl.
    }
  Qed.
End HeadBody.
End FXG.
End InflA_Head2.
