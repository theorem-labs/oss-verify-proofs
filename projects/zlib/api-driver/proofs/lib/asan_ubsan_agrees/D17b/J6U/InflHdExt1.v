(*           (E13 remainder,           's piece of                  ): EXTRA's code (inflate + 0x14b8) with a gz_header
   (cv_hd v = H <> 0) when bytes are taken (copy <> 0). E12's ex_pre up to the head check, then: head->extra NULL
   (exh_none) or len = extra_len - length >= extra_max (exh_big) go to + 0x1720 with the header untouched; otherwise
   UBSan's pointer-overflow guard and the `jal memcpy` (exh_call: dest = extra + len, src = next, n = ex_n). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflA_Check1 InflGzExtM InflGzExt1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflHdS InflHd1 InflHdExtM.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                LiaTuning cleanup pass off in this file *)
Ltac exh_open_hrep6 HH :=
  destruct HH as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm & Cnmm & Ccm
                  & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc & Rdone & Bx & Bn & Bc).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** UBSan's pointer-overflow guard `not t, p; bgeu t, len` *)
Lemma exh_lnot64 : forall p, 0 <= p < 2 ^ 64 -> Z.lxor p (-1) mod 2 ^ 64 = 2 ^ 64 - 1 - p.
Proof.
  intros p Hp. rewrite Z.lxor_m1_r, Z.lnot_eq_pred_opp. rewrite <- (Z.mod_add _ 1 (2 ^ 64)) by lia.
  rewrite Z.mod_small by lia. lia.
Qed.

(** `subw` then `bgeu` / `bltu`: the sign-extended 32-bit word against its unsigned value *)
Lemma exh_sz_cases : forall x,
  (szwrap 32 x mod 2 ^ 64 = wrap32 x /\ wrap32 x < 2 ^ 31) \/ (szwrap 32 x mod 2 ^ 64 = wrap32 x - 2 ^ 32 + 2 ^ 64 /\ 2 ^ 31 <= wrap32 x).
Proof.
  intros x. rewrite wrap32_mod.
  assert (E : szwrap 32 x = szwrap 32 (x mod 2 ^ 32)) by (unfold szwrap; rewrite Zplus_mod_idemp_l; reflexivity).
  rewrite E. apply sz32_cases. apply Z.mod_pos_bound. lia.
Qed.

(** the branches after the extra loads: `bgeu len, max` not taken, `bltu max, len + copy` either way *)
Lemma exh_b7 : forall e m, 0 <= e mod 2 ^ 32 < m -> m < 2 ^ 31 -> szwrap 32 e mod 2 ^ 64 < m.
Proof. intros e m H1 H2. pose proof (exh_sz_cases e) as SZ. rewrite wrap32_mod in SZ. lia. Qed.
Lemma exh_add_mod : forall e X m, 0 <= e mod 2 ^ 32 < m -> m < 2 ^ 16 -> 0 <= X < 2 ^ 31 -> (e + X) mod 2 ^ 32 = e mod 2 ^ 32 + X.
Proof. intros e X m H1 H2 H3. rewrite <- Zplus_mod_idemp_l. apply Z.mod_small. lia. Qed.
Lemma exh_b9_ov : forall e X m, 0 <= e mod 2 ^ 32 < m -> m < 2 ^ 16 -> 0 <= X < 2 ^ 31 -> m < e mod 2 ^ 32 + X ->
  m < szwrap 32 (e + X) mod 2 ^ 64.
Proof.
  intros e X m H1 H2 H3 H4. pose proof (exh_sz_cases (e + X)) as SZ. rewrite wrap32_mod in SZ.
  pose proof (exh_add_mod e X m H1 H2 H3) as E. lia.
Qed.
Lemma exh_b9_no : forall e X m, 0 <= e mod 2 ^ 32 < m -> m < 2 ^ 16 -> 0 <= X < 2 ^ 31 -> e mod 2 ^ 32 + X <= m ->
  szwrap 32 (e + X) mod 2 ^ 64 <= m.
Proof.
  intros e X m H1 H2 H3 H4. pose proof (exh_sz_cases (e + X)) as SZ. rewrite wrap32_mod in SZ.
  pose proof (exh_add_mod e X m H1 H2 H3) as E. lia.
Qed.
(** memcpy's n on the clamped path: the low word of max - len *)
Lemma exh_n_mod : forall m e, 0 <= e mod 2 ^ 32 < m -> m < 2 ^ 32 -> (m - e) mod 2 ^ 32 = m - e mod 2 ^ 32.
Proof. intros m e H1 H2. rewrite <- Zminus_mod_idemp_r. apply Z.mod_small. lia. Qed.

Ltac exh_sides :=
  try (rewrite exh_lnot64 by lia; lia); try (apply exh_b7; lia); try (apply exh_b9_ov; lia); try (apply exh_b9_no; lia).

Section ExtH.
  Variable v : icv.
  Hypothesis C : ictx v.

  (** the registers at the memcpy call: EXR without ra *)
  Definition EXRc (r : iregs) (copy : Z) (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (cv_sp v - INF_FRAME) /\ getr R 8 = zw (cv_S v) /\ getr R 18 = zw (cv_ZP v)
    /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4
    /\ getr R 23 = zw (ir_have r) /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r)
    /\ getr R 26 = zw (cv_I0 v + ir_next r) /\ getr R 27 = zw copy.

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | apply zw_neg_mod | (rewrite exh_n_mod by lia; reflexivity) | f_equal; lia
                    | match goal with |- ?GG => idtac "EXH REG" GG end ] end
          | match goal with |- ?GG => idtac "EXH CLOSE LEFT" GG end ].

  Ltac exh_open HM HF HV RI HH :=
    open_ictx C; open_lmem HM; open_fix HF; open_vars HV; open_rinv RI; unfold mapped in *;
    let HH' := fresh in pose proof HH as HH'; exh_open_hrep6 HH'.

  (** head->extra NULL: + 0x14b8 .. the head and extra loads .. + 0x1720 *)
  Lemma exh_none : forall s c r R M hb g,
    Z.land (is_flags s) 1024 <> 0 -> ex_copy s r <> 0 -> cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g -> gzh_extra g = None ->
    0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom)
                      (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1714))) M s6u_rom)
      /\ EXR v r (ex_copy s r) R1 /\ getr R1 12 = zw (is_flags s mod 2 ^ 32).
  Proof.
    intros s c r R M hb g Hf Hc Hhd HH Ex Hlr HM HF HV RI. pose proof (sz32_cases _ Hlr) as SZ.
    exh_open HM HF HV RI HH. rewrite Ex in Cext. cbn [optr] in Cext.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    pose proof (is6_flags_h _ _ _ _ Msc) as C24. pose proof (is6_length_h _ _ _ _ Msc) as C92.
    pose proof (is6_head_h _ _ _ _ Msc) as C48.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    unfold ex_copy in *.
    (*                the three symex runs as three sentences, last goal first (was one sentence) *)
    destruct (Z.ltb_spec (ir_have r) (is_length s)) as [LT | GE];
      [| destruct (Z.eq_dec (is_length s) (ir_have r)) as [EQ | NE]].
    3: arm_symex ilEx 20%nat [true; true; false; false; true; true]
        [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63)] v r [is_flags s mod 2 ^ 32; is_length s; cv_hd v] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) R1 HR1 Hfr Hms.
    2: arm_symex ilEx 20%nat [true; false; false; false; true; true]
        [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63)] v r [is_flags s mod 2 ^ 32; is_length s; cv_hd v] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) R1 HR1 Hfr Hms.
    1: arm_symex ilEx 20%nat [true; false; false; false; true; true]
        [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63)] v r [is_flags s mod 2 ^ 32; is_length s; cv_hd v] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXHN LEFT" G end.
    all: exists R1; split; [by_run Hms|]; unfold EXR, LFIXa, INF_FRAME; reg_close HR1 Hfr.
  Qed.

  (** head->extra present, len = extra_len - length >= extra_max: + 0x14b8 .. `bgeu len, max` .. + 0x1720 *)
  Lemma exh_big : forall s c r R M hb g l,
    Z.land (is_flags s) 1024 <> 0 -> ex_copy s r <> 0 -> cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g -> gzh_extra g = Some l ->
    gzh_extra_max g <= zlength l -> gzh_extra_max g <= wrap32 (gzh_extra_len g - is_length s) ->
    0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom)
                      (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1714))) M s6u_rom)
      /\ EXR v r (ex_copy s r) R1 /\ getr R1 12 = zw (is_flags s mod 2 ^ 32).
  Proof.
    intros s c r R M hb g l Hf Hc Hhd HH Ex Hfit Hbig Hlr HM HF HV RI. pose proof (sz32_cases _ Hlr) as SZ.
    pose proof (exh_sz_cases (gzh_extra_len g - is_length s)) as SZL.
    exh_open HM HF HV RI HH. rewrite Ex in Cext, Bx. cbn [optr obuf6] in Cext, Bx.
    destruct Bx as (Bp0 & Bp1 & Bp2 & Bpoff & Bpf & Bpc & Bpm).
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    pose proof (is6_flags_h _ _ _ _ Msc) as C24. pose proof (is6_length_h _ _ _ _ Msc) as C92.
    pose proof (is6_head_h _ _ _ _ Msc) as C48.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    unfold ex_copy in *.
    (*                the three symex runs as three sentences (was one sentence of 23.8 s); goals taken last-first so the
       numbering of the earlier goals does not move *)
    destruct (Z.ltb_spec (ir_have r) (is_length s)) as [LT | GE];
      [| destruct (Z.eq_dec (is_length s) (ir_have r)) as [EQ | NE]].
    3: arm_symex ilEx 24%nat [true; true; false; false; true; false; true]
        [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 16)] v r
        [is_flags s mod 2 ^ 32; is_length s; cv_hd v; hb_x hb; gzh_extra_len g; gzh_extra_max g] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) R1 HR1 Hfr Hms.
    2: arm_symex ilEx 24%nat [true; false; false; false; true; false; true]
        [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 16)] v r
        [is_flags s mod 2 ^ 32; is_length s; cv_hd v; hb_x hb; gzh_extra_len g; gzh_extra_max g] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) R1 HR1 Hfr Hms.
    1: arm_symex ilEx 24%nat [true; false; false; false; true; false; true]
        [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 16)] v r
        [is_flags s mod 2 ^ 32; is_length s; cv_hd v; hb_x hb; gzh_extra_len g; gzh_extra_max g] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXHB LEFT" G end.
    all: exists R1; split; [by_run Hms|]; unfold EXR, LFIXa, INF_FRAME; reg_close HR1 Hfr.
  Qed.

  (** head->extra present, len < extra_max: + 0x14b8 .. UBSan's guard .. the `jal memcpy` at + 0x1710 *)
  Lemma exh_call : forall s c r R M hb g l,
    Z.land (is_flags s) 1024 <> 0 -> ex_copy s r <> 0 -> cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g -> gzh_extra g = Some l ->
    gzh_extra_max g <= zlength l -> wrap32 (gzh_extra_len g - is_length s) < gzh_extra_max g ->
    0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom)
                      (mkst R1 (Z_to_bv 64 AddrU.f_memcpy) M s6u_rom)
      /\ EXRc r (ex_copy s r) R1 /\ getr R1 1 = zw (addr! (AddrU.f_inflate + 0x1708))
      /\ getr R1 10 = zw (hb_x hb + wrap32 (gzh_extra_len g - is_length s))
      /\ getr R1 11 = zw (cv_I0 v + ir_next r) /\ getr R1 12 = zw (ex_n s (ex_copy s r) g).
  Proof.
    intros s c r R M hb g l Hf Hc Hhd HH Ex Hfit Hsm Hlr HM HF HV RI. pose proof (sz32_cases _ Hlr) as SZ.
    exh_open HM HF HV RI HH. rewrite Ex in Cext, Bx. cbn [optr obuf6] in Cext, Bx.
    destruct Bx as (Bp0 & Bp1 & Bp2 & Bpoff & Bpf & Bpc & Bpm).
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    pose proof (is6_flags_h _ _ _ _ Msc) as C24. pose proof (is6_length_h _ _ _ _ Msc) as C92.
    pose proof (is6_head_h _ _ _ _ Msc) as C48.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    unfold ex_n, ex_copy in *. cbv zeta. rewrite !wrap32_mod in *.
    assert (Hxm : gzh_extra_max g < 2 ^ 16) by lia.
    assert (Hl0 : 0 <= (gzh_extra_len g - is_length s) mod 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    assert (Hh31 : ir_have r < 2 ^ 31) by lia.
    destruct (Z.ltb_spec (ir_have r) (is_length s)) as [LT | GE];
      [| destruct (Z.eq_dec (is_length s) (ir_have r)) as [EQ | NE]]; cbv iota in Hc |- *.
    - (* copy = have: `bltu length, have` not taken *)
      rewrite (Z.mod_small ((gzh_extra_len g - is_length s) mod 2 ^ 32 + ir_have r)) by lia.
      (*                the two symex runs as two sentences, last goal first (was one sentence) *)
      destruct (Z.ltb_spec (gzh_extra_max g) ((gzh_extra_len g - is_length s) mod 2 ^ 32 + ir_have r)) as [OV | NO]; cbv iota.
      2: arm_symex ilEx 40%nat [true; false; false; false; true; false; false; true; false]
          [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
          (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 16)] v r
          [is_flags s mod 2 ^ 32; is_length s; cv_hd v; hb_x hb; gzh_extra_len g; gzh_extra_max g] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) R1 HR1 Hfr Hms.
      1: arm_symex ilEx 40%nat [true; false; false; false; true; false; false; true; true]
          [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
          (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 16)] v r
          [is_flags s mod 2 ^ 32; is_length s; cv_hd v; hb_x hb; gzh_extra_len g; gzh_extra_max g] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: exh_sides.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXHC0 LEFT" G end.
      all: exists R1; split; [by_run Hms|]; unfold EXRc, INF_FRAME; reg_close HR1 Hfr.
    - (* copy = length = have: not taken; the goal's copy is length, the machine's s10 is have *)
      rewrite (Z.mod_small ((gzh_extra_len g - is_length s) mod 2 ^ 32 + is_length s)) by lia.
      (*                the two symex runs as two sentences, last goal first (was one sentence) *)
      destruct (Z.ltb_spec (gzh_extra_max g) ((gzh_extra_len g - is_length s) mod 2 ^ 32 + is_length s)) as [OV | NO]; cbv iota.
      2: arm_symex ilEx 40%nat [true; false; false; false; true; false; false; true; false]
          [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
          (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 16)] v r
          [is_flags s mod 2 ^ 32; is_length s; cv_hd v; hb_x hb; gzh_extra_len g; gzh_extra_max g] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) R1 HR1 Hfr Hms.
      1: arm_symex ilEx 40%nat [true; false; false; false; true; false; false; true; true]
          [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
          (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 16)] v r
          [is_flags s mod 2 ^ 32; is_length s; cv_hd v; hb_x hb; gzh_extra_len g; gzh_extra_max g] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: exh_sides.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXHC1 LEFT" G end.
      all: exists R1; split; [by_run Hms|]; unfold EXRc, INF_FRAME; reg_close HR1 Hfr.
    - (* copy = length < have: taken *)
      rewrite (Z.mod_small ((gzh_extra_len g - is_length s) mod 2 ^ 32 + is_length s)) by lia.
      (*                the two symex runs as two sentences, last goal first (was one sentence) *)
      destruct (Z.ltb_spec (gzh_extra_max g) ((gzh_extra_len g - is_length s) mod 2 ^ 32 + is_length s)) as [OV | NO]; cbv iota.
      2: arm_symex ilEx 40%nat [true; true; false; false; true; false; false; true; false]
          [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
          (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 16)] v r
          [is_flags s mod 2 ^ 32; is_length s; cv_hd v; hb_x hb; gzh_extra_len g; gzh_extra_max g] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) R1 HR1 Hfr Hms.
      1: arm_symex ilEx 40%nat [true; true; false; false; true; false; false; true; true]
          [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
          (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 16)] v r
          [is_flags s mod 2 ^ 32; is_length s; cv_hd v; hb_x hb; gzh_extra_len g; gzh_extra_max g] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: exh_sides.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXHC2 LEFT" G end.
      all: exists R1; split; [by_run Hms|]; unfold EXRc, INF_FRAME; reg_close HR1 Hfr.
  Qed.
End ExtH.
End FXG.
