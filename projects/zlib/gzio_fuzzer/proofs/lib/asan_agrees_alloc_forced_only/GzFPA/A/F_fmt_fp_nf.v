(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/BA/F_fmt_fp_c00.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 233 of its 530 lines of code are new or changed and 138 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzFPA/A/F_fmt_fp_nf.v of this fuzz target, with its module paths changed. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.P Require Import FmtFp_split FmtFp_splitR FmtFp_splitH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import F_memset F_memcpy F_fwritex F_pad F_frexpl F_divtf3_main FmtFp_facts FmtFp_facts2 F_fmt_fp_lib F_fmt_fp_calls F_fmt_fp_pre F_fmt_fp_pre2 F_fmt_fp_pre3 F_fmt_fp_pre4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import R_m2s I_consts I_qck F_achk F_fpA_kit F_ifrexpl_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= transport_chunks_extra_wfile m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= transport_call_extra_wfile segs W m m' MU WM.
Local Ltac lia ::= lia3.

Lemma str_inf_ro : forall m, mem_inv asegs m -> bytes_at asegs m 0x16fdf (zb STR_inf).
Proof. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. } apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.
Lemma str_INF_ro : forall m, mem_inv asegs m -> bytes_at asegs m 0x18ea4 (zb STR_INF).
Proof. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. } apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.
Lemma str_NAN_ro : forall m, mem_inv asegs m -> bytes_at asegs m 0x1df81 (zb STR_NAN).
Proof. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. } apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.
Lemma str_nan_ro : forall m, mem_inv asegs m -> bytes_at asegs m 0x1ea05 (zb STR_nan).
Proof. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. } apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma flags_read4 : forall m A f0 jj1 WEND WPOS jj2 lw,
  rw_cells asegs m A (FILE_cells f0 jj1 WEND WPOS jj2 lw) ->
  exists flw : word, ov_read_bytes asegs m (Z_to_bv 64 A) 4 = Some (le4 flw) /\ Z.land (bv_unsigned flw) 32 = Z.land (bv_unsigned f0) 32 /\ (bv_unsigned flw < 2^32)%Z.
Proof.
  intros m A f0 jj1 WEND WPOS jj2 lw FC. unfold FILE_cells in FC.
  assert (L31 : length jj1 = 31%nat) by (destruct FC as [[Hwf _] _]; cbn in Hwf; tauto).
  pose proof (rw_cells_bound asegs m A _ FC) as BD. cbn [cells_size csize Nat.add] in BD.
  pose proof (rw_cells_split_CB asegs m A [CB 1 [f0]] 31 jj1 _ [3; 28]%nat FC eq_refl) as S1. cbn [mk_CB_cells app] in S1.
  pose proof (rw_cells_merge asegs m A [] [CB 1 [f0]; CB 3 (firstn 3 jj1)] _ S1) as S2.
  cbn [app cells_size csize cells_bytes cbytes Nat.add] in S2.
  set (bs := f0 :: firstn 3 jj1 ++ []) in S2.
  assert (Lbs : length bs = 4%nat) by (subst bs; cbn [length]; rewrite app_nil_r, firstn_length; lia).
  pose proof (F_fmt_fp_lib.bytes_le_to_Z_range bs) as RZ. rewrite Lbs in RZ. change (2 ^ (8 * Z.of_nat 4))%Z with 4294967296%Z in RZ.
  exists (Z_to_bv 64 (bytes_le_to_Z bs)). split; [|split; [|rewrite unsigned_lit by lia; lia]].
  - rewrite (rw_cells_read_at asegs m A _ 0%nat (CB 4 bs) 4%nat (Z_to_bv 64 A) S2 eq_refl eq_refl) by (unfold wa; f_equal; lia).
    cbn [cbytes]. f_equal. unfold le4. rewrite unsigned_lit by lia. rewrite <- Lbs at 1. symmetry. apply F_fmt_fp_lib.Z_to_le_bytes_to_Z.
  - rewrite unsigned_lit by lia. subst bs. cbn [bytes_le_to_Z]. rewrite Z.land_lor_distr_l.
    replace (Z.land (Z.shiftl (bytes_le_to_Z (firstn 3 jj1 ++ [])) 8) 32) with 0%Z; [apply Z.lor_0_r|].
    symmetry. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.ltb_spec0 i 8); [rewrite Z.shiftl_spec_low by lia; reflexivity|].
    change 32%Z with (2^5)%Z. rewrite Z.pow2_bits_false by lia. apply Bool.andb_false_r.
Qed.

Lemma land32_mod : forall x, Z.land (x mod 4294967296) 32 = Z.land x 32.
Proof. intros x. change 4294967296%Z with (2^32)%Z. rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc. reflexivity. Qed.
Lemma land_zx32_32 : forall v : word, Z.land (bv_unsigned (zx32 v)) 32 = Z.land (bv_unsigned v) 32.
Proof.
  intros v. unfold zx32. rewrite unsigned_lit by (pose proof (Z.mod_pos_bound (bv_unsigned v) (2^32) ltac:(lia)); lia).
  apply land32_mod.
Qed.
Lemma land_sx32_32 : forall v : word, Z.land (bv_unsigned (sx32 v)) 32 = Z.land (bv_unsigned v) 32.
Proof.
  intros v. rewrite <- (land32_mod (bv_unsigned (sx32 v))).
  change (bv_unsigned (sx32 v) mod 4294967296)%Z with (bv_wrap 32 (bv_unsigned (sx32 v))). rewrite wrap32_sx32. apply land32_mod.
Qed.

Section FmtFp.
  Variables (ra sp gp tp : word) (s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e : word)
            (ya yb fw : word)
            (F : bvmap 5 word) (m0 : word -> option byte)
            (fl0 : byte) (j1 j2 : list byte) (lbfw : word) (B : Z) (junk0 : list byte) (canary : word)
            (w p fl t : Z) (o0 o1 : list Z) (ret : Z).
  Definition yv : Z := (bv_unsigned ya + 2^64 * bv_unsigned yb)%Z.
  Definition Fp : Z := bv_unsigned fw.
  Definition usp : Z := bv_unsigned sp.

  Hypothesis HM : fmt_fp o0 yv w p fl t = Some (o1, ret).
  Hypothesis SPLO : (5152 <= bv_unsigned sp)%Z.
  Hypothesis SPHI : (bv_unsigned sp < 2^63)%Z.
  Hypothesis GLO : (6438912 <= bv_unsigned sp - 4640)%Z.
  Hypothesis AF : (bv_unsigned sp <= Fp)%Z.
  Hypothesis AB : (bv_unsigned sp <= B)%Z.
  Hypothesis Hw : (-2^31 <= w <= 1)%Z.
  Hypothesis Hp : (-2^31 <= p < 2^20)%Z.
  Hypothesis Hfl : (0 <= fl < 2^32)%Z.
  Hypothesis Ht : (0 <= t < 256)%Z.
  Hypothesis Hta : Z.lor t 32 <> 97%Z.
  Hypothesis YN0 : Z.land (Z.shiftr (hi64 yv) 48) 0x7fff <> 0%Z \/ f128_le yv F128_ZERO = 0%Z.
  Hypothesis YN1 : Z.land (Z.shiftr (hi64 (Z.lxor yv F128_SIGNBIT)) 48) 0x7fff <> 0%Z \/ f128_le (Z.lxor yv F128_SIGNBIT) F128_ZERO = 0%Z.
  Hypothesis DIGB : dig_words_fact yv fl.
  Hypothesis E2B : e2_range_fact yv fl.
  Hypothesis DNB0 : dn_phase_fact yv fl p t.
  Hypothesis WBA0 : words_all_fact yv fl p t.
  Hypothesis CAR0 : carry_fact yv fl p t.
  Hypothesis AZR0 : azr_fact yv fl p t.
  Hypothesis BLA0 : below_a_fact yv fl p t.
  Lemma WB0 : forall y1 fr e0 y e2 b' z' y' s big a z e2',
    fst (fst (ffp_sign yv fl)) = y1 ->
    frexpl FREXPL_FUEL y1 0 = Some (fr, e0) ->
    (let y2 := f128_mul fr (f128_of_i32 2) in
     let ynz := negb (f128_le y2 F128_ZERO =? 0) in
     y = (if ynz then f128_mul y2 (f128_of_d D_0x1p28) else y2) /\ e2 = (if ynz then e0 - 1 - 28 else e0)%Z) ->
    fmt_fp_dig DIG_FUEL (zrepeat 0 128, (if e2 <? 0 then 0 else 122)%Z, y) = Some (b', z', y') ->
    fmt_fp_up UP_FUEL (b', (if e2 <? 0 then 0 else 122)%Z, z', e2) = Some s ->
    fmt_fp_dn DN_FUEL (if p <? 0 then 6 else p)%Z t (if e2 <? 0 then 0 else 122)%Z s = Some (big, a, z, e2') ->
    forall i, (a <= i < z)%Z -> (0 <= znth big i < 1000000000)%Z.
  Proof using WBA0.
    intros y1 fr e0 y e2 b' z' y' s big a z e2' HY HFR HD HDG HU HDN i _.
    apply (WBA0 (if p <? 0 then 6 else p)%Z (if e2 <? 0 then 0 else 122)%Z big a z).
    exists y1, fr, e0, y, e2, b', z', y', s, e2'.
    split; [exact HY|]. split; [exact HFR|]. split; [exact HD|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact HDG|]. split; [exact HU|]. exact HDN.
  Qed.
  Hypothesis ROOM : (Z.of_nat (length o1) <= Z.of_nat (length o0) + Z.of_nat (length junk0))%Z.
  Hypothesis J256 : (length junk0 < 256)%nat.
  Hypothesis RIP : rip_stmt.
  Hypothesis IFX : ifrexpl_stmt.
  Hypothesis CTX0 : fpA_ctx m0 (bv_unsigned sp - 4640) (bv_unsigned sp).
  Hypothesis CKB0 : chkr m0 B (Z.of_nat (length o0) + Z.of_nat (length junk0)).

  Definition prov_C2 (y2 e0 : Z) : Prop :=
    exists y1 fr, fst (fst (ffp_sign yv fl)) = y1 /\ frexpl FREXPL_FUEL y1 0 = Some (fr, e0) /\ y2 = f128_mul fr (f128_of_i32 2).
  Definition prov_D (y e2 p1 : Z) : Prop :=
    exists y2 e0, prov_C2 y2 e0 /\
      (let ynz := negb (f128_le y2 F128_ZERO =? 0) in
       y = (if ynz then f128_mul y2 (f128_of_d D_0x1p28) else y2) /\ e2 = (if ynz then e0 - 1 - 28 else e0)%Z
       /\ p1 = (if p <? 0 then 6 else p)%Z).
  Definition prov_E (p1 : Z) (big : list Z) (r z e2 : Z) : Prop :=
    exists y y', prov_D y e2 p1 /\ r = (if e2 <? 0 then 0 else 122)%Z /\ fmt_fp_dig DIG_FUEL (zrepeat 0 128, r, y) = Some (big, z, y').
  Definition prov_F (p1 r : Z) (s : list Z * Z * Z * Z) : Prop :=
    exists big z e2, prov_E p1 big r z e2 /\ fmt_fp_up UP_FUEL (big, r, z, e2) = Some s.
  Definition prov_G (p1 r : Z) (s : list Z * Z * Z * Z) : Prop :=
    exists s0, prov_F p1 r s0 /\ fmt_fp_dn DN_FUEL p1 t r s0 = Some s.

  Definition prov_R (p1 prefix pl r : Z) (big : list Z) (a z e : Z) : Prop :=
    exists big0 a0 z0 e2' e0, prov_G p1 r (big0, a0, z0, e2') /\ ffp_e big0 a0 r z0 = Some e0 /\
      ffp_R t p1 prefix pl big0 a0 r z0 e0 (ffp_j t p1 e0) = Some (big, a, z, e).

  Lemma WB : forall p1 r big a z e2, prov_G p1 r (big, a, z, e2) -> forall i, (a <= i < z)%Z -> (0 <= znth big i < 1000000000)%Z.
  Proof using WBA0 RIP IFX CTX0 CKB0.
    intros p1 r big a z e2' (s0 & (bg & zz & e2 & (y & y' & (y2 & e0 & (y1 & fr & HY & HFR & Hy2) & HD) & Hr & HDG) & HU) & HDN).
    cbv zeta in HD. destruct HD as (Hy & He2 & Hp1). subst y2. subst p1 r.
    exact (WB0 y1 fr e0 y e2 bg zz y' s0 big a z e2' HY HFR (conj Hy He2) HDG HU HDN).
  Qed.

  Lemma provG_run : forall p1 r big a z e2, prov_G p1 r (big, a, z, e2) -> run_to_dn yv fl p t p1 r big a z.
  Proof using .
    intros p1 r big a z e2' (s0 & (bg & zz & e2 & (y & y' & (y2 & e0 & (y1 & fr & HY & HFR & Hy2) & HD) & Hr & HDG) & HU) & HDN).
    cbv zeta in HD. destruct HD as (Hy & He2 & Hp1). subst y2.
    exists y1, fr, e0, y, e2, bg, zz, y', s0, e2'.
    split; [exact HY|]. split; [exact HFR|]. split; [split; [exact Hy | exact He2]|]. split; [exact Hp1|]. split; [exact Hr|].
    subst r. split; [exact HDG|]. split; [exact HU|]. subst p1. exact HDN.
  Qed.
  Lemma WBA : forall p1 r big a z e2, prov_G p1 r (big, a, z, e2) -> forall i, (0 <= znth big i < 1000000000)%Z.
  Proof using WBA0 RIP IFX CTX0 CKB0. intros p1 r big a z e2 PG. exact (WBA0 _ _ _ _ _ (provG_run _ _ _ _ _ _ PG)). Qed.
  Lemma CAR : forall p1 prefix pl r big a z e, prov_R p1 prefix pl r big a z e -> (0 <= a)%Z.
  Proof using CAR0 RIP IFX CTX0 CKB0.
    intros p1 prefix pl r big a z e (big0 & a0 & z0 & e2' & e0 & PG & He & HR).
    exact (CAR0 _ _ _ _ _ (provG_run _ _ _ _ _ _ PG) _ _ _ _ _ _ _ He HR).
  Qed.
  Lemma AZR : forall p1 prefix pl r big a z e zS, prov_R p1 prefix pl r big a z e ->
    fmt_fp_strip BIG_FUEL big a z = Some zS -> Z.lor t 32 <> CHR_f -> (zS <= a)%Z -> a = r.
  Proof using AZR0 RIP IFX CTX0 CKB0.
    intros p1 prefix pl r big a z e zS (big0 & a0 & z0 & e2' & e0 & PG & He & HR) HS Htf Hza.
    exact (AZR0 _ _ _ _ _ (provG_run _ _ _ _ _ _ PG) _ _ _ _ _ _ _ _ He HR HS Htf Hza).
  Qed.

  Lemma BLA : forall p1 r big a z e2, prov_G p1 r (big, a, z, e2) -> forall k, (0 <= k < a)%Z -> znth big k = 0%Z.
  Proof using BLA0 RIP IFX CTX0 CKB0. intros p1 r big a z e2 PG. exact (BLA0 _ _ _ _ _ (provG_run _ _ _ _ _ _ PG)). Qed.

  Lemma DNB : forall p1 r s, prov_F p1 r s -> dn_good p1 t r s.
  Proof using DNB0 RIP IFX CTX0 CKB0.
    intros p1 r s (big & z & e2 & (y & y' & (y2 & e0 & (y1 & fr & HY & HFR & Hy2) & HD) & Hr & HDG) & HU).
    cbv zeta in HD. destruct HD as (Hy & He2 & Hp1). subst y2. subst p1 r.
    exact (DNB0 y1 fr e0 y e2 big z y' s HY HFR (conj Hy He2) HDG HU).
  Qed.

  Definition ctx_all : unit :=
    let _ := (ra, sp, gp, tp, s0e, s1e, s2e, s3e, s4e, s5e, s6e, s7e, s8e, s9e, s10e, s11e, ya, yb, fw, F, m0,
              fl0, j1, j2, lbfw, B, junk0, canary, w, p, fl, t, o0, o1, ret) in tt.

  Definition Wfp : list (Z * Z) :=
    [(bv_unsigned sp - 4640, bv_unsigned sp);
     (B + Z.of_nat (length o0), B + Z.of_nat (length o1));
     (Fp + 40, Fp + 48)]%Z.

  Definition fmt_fp_post (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Ft (fc' : fcsr0) m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0e s1e (Z_to_bv 64 ret) a1 a2 a3 a4 a5 a6 a7 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom asegs)
      /\ munch Wfp m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ frm0 fc'
      /\ stk asegs m' (bv_unsigned sp - 4640) (bv_unsigned sp)
      /\ wfile m' Fp fl0 j1 j2 lbfw B (zb o1) (skipn (length o1 - length o0) junk0)
      /\ ssp_cells m' canary
      /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get Ft k = reg_get F k).

  Definition hi_cells (pad256 : list byte) : list cell :=
    [CB 256 pad256; C8 canary; C8 s11e; C8 s10e; C8 s9e; C8 s8e; C8 s7e; C8 s6e; C8 s5e; C8 s4e; C8 s3e; C8 s2e; C8 s1e; C8 s0e; C8 ra].

  Definition finv (m : word -> option byte) (pad256 : list byte) : Prop :=
    mem_inv asegs m /\ munch Wfp m0 m /\ wmono asegs m0 m
    /\ rw_cells asegs m (bv_unsigned sp + -368) (hi_cells pad256)
    /\ stk asegs m (bv_unsigned sp - 4640) (bv_unsigned sp + -1056)
    /\ ro_cells asegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ ro_cells asegs m ssp_guard [C8 canary].
  Ltac dest_finv H := let MI := fresh "MI" in let MU := fresh "MU" in let WM := fresh "WM" in let FRhi := fresh "FRhi" in
    let ST := fresh "ST" in let GOT := fresh "GOT" in let SSP := fresh "SSP" in
    destruct H as (MI & MU & WM & FRhi & ST & GOT & SSP); unfold Wfp in MU; unfold hi_cells in FRhi; unfold got_ssp, ssp_guard in GOT, SSP.
  Ltac mk_finv := unfold finv, Wfp, hi_cells, got_ssp, ssp_guard;
    split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | idtac]|]; split; hyp.

  Lemma fpA_cur : forall m, munch Wfp m0 m -> wmono asegs m0 m ->
    fpA_ctx m (bv_unsigned sp - 4640) (bv_unsigned sp) /\ chkr m B (Z.of_nat (length o0) + Z.of_nat (length junk0)).
  Proof using AB AF CTX0 CKB0.
    intros m MU WM. pose proof CTX0 as (HSH0 & _). unfold Wfp in MU.
    assert (AB1 : above (bv_unsigned sp - 4640) [(bv_unsigned sp - 4640, bv_unsigned sp); (B + Z.of_nat (length o0), B + Z.of_nat (length o1)); (Fp + 40, Fp + 48)]%Z)
      by (clear - AB AF; cbn [above]; unfold Fp in *; lia).
    split.
    - exact (fpA_ctx_munch _ m0 m _ _ CTX0 MU WM AB1).
    - exact (chkr_above _ m0 m (bv_unsigned sp - 4640) _ _ CKB0 MU AB1 HSH0).
  Qed.
  Ltac fpA_get :=
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      match goal with MUx : munch _ m0 mm, WMx : wmono _ m0 mm |- _ =>
        let C := fresh "CUR" in pose proof (fpA_cur mm MUx WMx) as C;
        let C2 := fresh "CTXc" in pose proof (proj1 C) as C2;
        let h1 := fresh "HSHc" in let h2 := fresh "ICc" in let h3 := fresh "CKSc" in let h4 := fresh "RODc" in let h5 := fresh "FRXc" in let h6 := fresh "CKBc" in
        destruct C as ((h1 & h2 & h3 & h4 & h5) & h6) end end.
  Ltac fpA_len := repeat match goal with H : length ?x = _ |- context [length ?x] => rewrite H end.
  Ltac fpA_hsh := match goal with H : (kHighShadowEnd + 8 <= _)%Z |- _ => unfold kHighShadowEnd in *; lia end.
  Ltac fpA_src := lazymatch goal with |- chkr ?mm ?S ?L =>
    first [ match goal with H : forall p n : Z, _ -> _ -> chkr mm p n |- _ => apply H; [lia | lia] end
          | match goal with H : forall mm', rod_chk_fp mm' -> chkr mm' S _, R : rod_chk_fp mm |- _ => exact (H mm R) end
          | match goal with H : rod_chk_fp mm |- _ => apply (rod_fp_pfx mm _ _ H); lia end
          | match goal with H : rod_chk_fp mm |- _ => first [ exact (proj1 (proj2 H)) | exact (proj1 (proj2 (proj2 H))) | exact (proj1 (proj2 (proj2 (proj2 H))))
                                                         | exact (proj1 (proj2 (proj2 (proj2 (proj2 H))))) | exact (proj2 (proj2 (proj2 (proj2 (proj2 H))))) ] end ] end.
  Ltac fpA_dst := lazymatch goal with |- chkr ?mm B _ =>
    match goal with H : chkr mm B _ |- _ => eapply chkr_sub; [exact H | lia | fpA_len; lia | lia] end end.
  Ltac fpA_ictx := lazymatch goal with |- ictx ?mm => match goal with H : ictx mm |- _ => exact H end end.
  Ltac fpA_frx := lazymatch goal with |- frx_cell ?mm => match goal with H : frx_cell mm |- _ => exact H end end.

  Ltac dest_wfile H := let FC := fresh "FC" in let BUF := fresh "BUF" in let FLG := fresh "FLG" in let LBF := fresh "LBF" in
    let Bpos := fresh "Bpos" in let Bhi := fresh "Bhi" in let SEPfb := fresh "SEPfb" in
    destruct H as (FC & BUF & FLG & LBF & Bpos & Bhi & SEPfb); unfold FILE_cells in FC; idtac; idtac.
  Ltac mk_wfile := unfold wfile, FILE_cells; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [lia|]; split; lia.

  Definition midv (K : midK) (m : word -> option byte) (fc : fcsr0) (e2m : Z) : Prop :=
    finv m (K_pad K) /\ frm0 fc /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get (K_Ft K) k = reg_get F k)
    /\ rw_cells asegs m (bv_unsigned sp + -544)
         [C8 (Z_to_bv 64 0); CB 40 (K_jk40 K); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t); CB 8 (K_jk8 K); C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 6431832);
          C8 (Z_to_bv 64 (K_plz K)); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)]
    /\ rw_cells asegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 e2m); CB 3 (K_jk3 K)]
    /\ rw_cells asegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells asegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
    /\ wfile m Fp fl0 j1 j2 lbfw B (zb o0) junk0
    /\ (0 <= K_prefix K <= 6)%Z /\ (0 <= K_pl K <= 1)%Z /\ K_plz K = Z.b2z (K_pl K =? 0)%Z /\ K_pfx K = (79898 + K_prefix K)%Z
    /\ (0 <= K_p1 K < 2^20)%Z.
  Ltac dest_midv H :=
    let FI := fresh "FI" in let FRM := fresh "FRM" in let HFt := fresh "HFt" in let FRs := fresh "FRs" in let E2 := fresh "E2" in
    let EB := fresh "EB" in let BF := fresh "BF" in let WF := fresh "WF" in
    let Hpre := fresh "Hpre" in let Hpl := fresh "Hpl" in let Hplz := fresh "Hplz" in let Hpfx := fresh "Hpfx" in let Hp1 := fresh "Hp1" in
    destruct H as (FI & FRM & HFt & FRs & E2 & EB & BF & WF & Hpre & Hpl & Hplz & Hpfx & Hp1);
    cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft] in *;
    dest_finv FI; dest_wfile WF.
  Ltac mk_midv := unfold midv; cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft];
    split; [mk_finv|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | mk_wfile]|];
    split; [dlia|]; split; [dlia|]; split; [hyp|]; split; [hyp|]; dlia.
  Ltac dest_midv2 H :=
    let FI := fresh "FI" in let FRM := fresh "FRM" in let HFt := fresh "HFt" in let FRs := fresh "FRs" in let E2 := fresh "E2" in
    let EB := fresh "EB" in let BF := fresh "BF" in let WF := fresh "WF" in
    let Hpre := fresh "Hpre" in let Hpl := fresh "Hpl" in let Hplz := fresh "Hplz" in let Hpfx := fresh "Hpfx" in let Hp1 := fresh "Hp1" in
    destruct H as (FI & FRM & HFt & FRs & E2 & EB & BF & WF & Hpre & Hpl & Hplz & Hpfx & Hp1);
    cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft] in *;
    dest_finv FI.
  Definition midw (K : midK) (m : word -> option byte) (fc : fcsr0) (e2m : Z) : Prop :=
    finv m (K_pad K) /\ frm0 fc /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get (K_Ft K) k = reg_get F k)
    /\ rw_cells asegs m (bv_unsigned sp + -544)
         [C8 (Z_to_bv 64 0); CB 40 (K_jk40 K); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t); CB 8 (K_jk8 K); C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 6431832);
          C8 (Z_to_bv 64 (K_plz K)); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)]
    /\ rw_cells asegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 e2m); CB 3 (K_jk3 K)]
    /\ rw_cells asegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells asegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
    /\ wfile m Fp fl0 j1 j2 lbfw B (zb o0) junk0
    /\ (0 <= K_prefix K <= 6)%Z /\ (0 <= K_pl K <= 1)%Z /\ (0 <= K_plz K < 2^64)%Z /\ K_pfx K = (79898 + K_prefix K)%Z
    /\ (0 <= K_p1 K < 2^20)%Z.
  Lemma midv_w : forall K m (fc : fcsr0) e2m, midv K m fc e2m -> midw K m fc e2m.
  Proof using Hfl Ht J256 RIP IFX CTX0 CKB0.
    intros K m fc e2m H. destruct H as (FI & FRM & HFt & FRs & E2 & EB & BF & WF & Hpre & Hpl & Hplz & Hpfx & Hp1).
    unfold midw. split; [exact FI|]. split; [exact FRM|]. split; [exact HFt|]. split; [exact FRs|]. split; [exact E2|].
    split; [exact EB|]. split; [exact BF|]. split; [exact WF|]. split; [exact Hpre|]. split; [exact Hpl|].
    split. { rewrite Hplz. destruct (K_pl K =? 0); cbn; lia. } split; [exact Hpfx | exact Hp1].
  Qed.
  Ltac dest_midw2 H :=
    let FI := fresh "FI" in let FRM := fresh "FRM" in let HFt := fresh "HFt" in let FRs := fresh "FRs" in let E2 := fresh "E2" in
    let EB := fresh "EB" in let BF := fresh "BF" in let WF := fresh "WF" in
    let Hpre := fresh "Hpre" in let Hpl := fresh "Hpl" in let Hplz := fresh "Hplz" in let Hpfx := fresh "Hpfx" in let Hp1 := fresh "Hp1" in
    destruct H as (FI & FRM & HFt & FRs & E2 & EB & BF & WF & Hpre & Hpl & Hplz & Hpfx & Hp1);
    cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft] in *;
    dest_finv FI.
  Ltac dest_midw H := dest_midw2 H; match goal with WF : wfile _ _ _ _ _ _ _ _ _ |- _ => dest_wfile WF end.
  Ltac mk_midw := first [ apply midv_w; mk_midv |
    unfold midw; cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft];
    split; [mk_finv|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | mk_wfile]|];
    split; [dlia|]; split; [dlia|]; split; [dlia|]; split; [hyp|]; dlia ].

  Definition midq (K : midK) (cs5 : list cell) (z456 : Z) (m : word -> option byte) (fc : fcsr0) : Prop :=
    finv m (K_pad K) /\ frm0 fc /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get (K_Ft K) k = reg_get F k)
    /\ rw_cells asegs m (bv_unsigned sp + -544)
         ([C8 (Z_to_bv 64 0)] ++ cs5 ++ [C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t); C8 (Z_to_bv 64 (K_p1 K)); C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 6431832);
          C8 (Z_to_bv 64 z456); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)])
    /\ rw_cells asegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 0); CB 3 (K_jk3 K)]
    /\ rw_cells asegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells asegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
    /\ wfile m Fp fl0 j1 j2 lbfw B (zb o0) junk0
    /\ (0 <= K_prefix K <= 6)%Z /\ (0 <= K_pl K <= 1)%Z /\ (0 <= z456 < 2^64)%Z /\ K_pfx K = (79898 + K_prefix K)%Z
    /\ (0 <= K_p1 K < 2^20)%Z.
  Ltac dest_midq2 H :=
    let FI := fresh "FI" in let FRM := fresh "FRM" in let HFt := fresh "HFt" in let FRs := fresh "FRs" in let E2 := fresh "E2" in
    let EB := fresh "EB" in let BF := fresh "BF" in let WF := fresh "WF" in
    let Hpre := fresh "Hpre" in let Hpl := fresh "Hpl" in let Hplz := fresh "H456" in let Hpfx := fresh "Hpfx" in let Hp1 := fresh "Hp1" in
    destruct H as (FI & FRM & HFt & FRs & E2 & EB & BF & WF & Hpre & Hpl & Hplz & Hpfx & Hp1);
    cbn [app K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft] in *;
    dest_finv FI.
  Ltac dest_midq H := dest_midq2 H; match goal with WF : wfile _ _ _ _ _ _ _ _ _ |- _ => dest_wfile WF end.
  Ltac mk_midq :=
    unfold midq; cbn [app K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft];
    split; [mk_finv|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | mk_wfile]|];
    split; [dlia|]; split; [dlia|]; split; [dlia|]; split; [hyp|]; dlia.
  Definition midq_K (K : midK) (cs5 : list cell) (z456 : Z) : midK :=
    MidK (K_pad K) (cells_bytes cs5) (le8 (Z_to_bv 64 (K_p1 K))) (K_jk3 K) (K_jk12 K) (K_jk37 K) (K_p1 K) (K_prefix K) (K_pl K) z456 (K_pfx K) (K_Ft K).
  Lemma midq_w : forall K cs5 z456 m (fc : fcsr0), midq K cs5 z456 m fc -> cells_size cs5 = 40%nat -> midw (midq_K K cs5 z456) m fc 0%Z.
  Proof using .
    intros K cs5 z456 m fc H Hsz. destruct H as (FI & FRM & HFt & FRs & E2 & EB & BF & WF & Hpre & Hpl & Hplz & Hpfx & Hp1).
    unfold midw, midq_K. cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft].
    split; [exact FI|]. split; [exact FRM|]. split; [exact HFt|]. split.
    { apply (rw_cells_merge asegs m _ [C8 (Z_to_bv 64 0)] cs5) in FRs. rewrite Hsz in FRs.
      apply (rw_cells_merge asegs m _ [C8 (Z_to_bv 64 0); CB 40 (cells_bytes cs5); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t)] [C8 (Z_to_bv 64 (K_p1 K))]
               [C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 6431832); C8 (Z_to_bv 64 z456); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)]) in FRs.
      cbn [cells_size csize cells_bytes cbytes app Nat.add] in FRs. rewrite app_nil_r in FRs. exact FRs. }
    split; [exact E2|]. split; [exact EB|]. split; [exact BF|]. split; [exact WF|].
    split; [exact Hpre|]. split; [exact Hpl|]. split; [exact Hplz|]. split; [exact Hpfx|]. exact Hp1.
  Qed.

  Definition emw (K : midK) (estrp ppl fl2 a8v v440 : Z) (oc : list Z) (m : word -> option byte) (fc : fcsr0) : Prop :=
    finv m (K_pad K) /\ frm0 fc /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get (K_Ft K) k = reg_get F k)
    /\ rw_cells asegs m (bv_unsigned sp + -544)
         [C8 (Z_to_bv 64 0); CB 40 (K_jk40 K); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 estrp); C8 (Z_to_bv 64 ppl); C8 (Z_to_bv 64 fl2); C8 (Z_to_bv 64 6431832);
          C8 (Z_to_bv 64 a8v); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 v440); C8 (Z_to_bv 64 Fp)]
    /\ rw_cells asegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 0); CB 3 (K_jk3 K)]
    /\ rw_cells asegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells asegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
    /\ wfile m Fp fl0 j1 j2 lbfw B (zb oc) (skipn (length oc - length o0) junk0)
    /\ (length o0 <= length oc)%nat
    /\ (0 <= K_prefix K <= 6)%Z /\ (0 <= K_pl K <= 1)%Z /\ K_pfx K = (79898 + K_prefix K)%Z /\ (0 <= K_p1 K < 2^20)%Z.
  Ltac dest_emw2 H :=
    let FI := fresh "FI" in let FRM := fresh "FRM" in let HFt := fresh "HFt" in let FRs := fresh "FRs" in let E2 := fresh "E2" in
    let EB := fresh "EB" in let BF := fresh "BF" in let WF := fresh "WF" in let LOC := fresh "LOC" in
    let Hpre := fresh "Hpre" in let Hpl := fresh "Hpl" in let Hpfx := fresh "Hpfx" in let Hp1 := fresh "Hp1" in
    destruct H as (FI & FRM & HFt & FRs & E2 & EB & BF & WF & LOC & Hpre & Hpl & Hpfx & Hp1);
    cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft] in *;
    dest_finv FI.
  Ltac dest_emw H := dest_emw2 H; match goal with WF : wfile _ _ _ _ _ _ _ _ _ |- _ => dest_wfile WF end.
  Ltac mk_emw :=
    unfold emw; cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft];
    split; [mk_finv|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | mk_wfile]|];
    split; [first [hyp | dlia | rewrite ?app_length; dlia]|]; split; [dlia|]; split; [dlia|]; split; [first [hyp|dlia]|]; dlia.

  Ltac prune := try clear HM; try clear YN0; try clear YN1.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Ltac clear_fat :=
    repeat match goal with
           | H : evt _ _ _ |- _ => clear H
           | H : forall _, _ |- _ => clear H
           | H : _ = Some _ |- _ => clear H
           | H : Some _ = _ |- _ => clear H
           | H : u32arr _ _ _ _ |- _ => clear H
           | H : rw_cells _ _ _ _ |- _ => clear H
           | H : wfile _ _ _ _ _ _ _ _ _ |- _ => clear H
           end.
  Ltac clear_logic :=
    repeat match goal with
           | H : _ \/ _ |- _ => clear H
           | H : _ <-> _ |- _ => clear H
           | H : ~ _ |- _ => clear H
           | H : zboxed _ _ |- _ => clear H
           end.
  Local Ltac slia ::= first [ exact I | solve [clear_fat; clear_logic; lia] | solve [clear_fat; lia] | lia | split; [lia|exact I] ].

  Notation POST := (fmt_fp_post m0).
  Notation SPv := (Z_to_bv 64 (bv_unsigned sp + -1056)).
  Notation S0v := (Z_to_bv 64 (bv_unsigned sp)).

  Lemma L_nf : forall m (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (fc : fcsr0) pad jk80 jk8 jk3 jk12 jk37 jbig
      (y1 prefix pl plz pfx : Z),
    finv m pad -> frm0 fc ->
    rw_cells asegs m (bv_unsigned sp + -544)
      [C8 (Z_to_bv 64 0); CB 80 jk80; C8 (Z_to_bv 64 plz); C8 (Z_to_bv 64 pfx); C8 (Z_to_bv 64 pl); CB 8 jk8] ->
    rw_cells asegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 0); CB 3 jk3] ->
    rw_cells asegs m (bv_unsigned sp + -417) [CB 12 jk12] ->
    rw_cells asegs m (bv_unsigned sp + -405) [CB 37 jk37] ->
    rw_cells asegs m (bv_unsigned sp + -1056) [CB 512 jbig] ->
    wfile m Fp fl0 j1 j2 lbfw B (zb o0) junk0 ->
    (0 <= prefix <= 6)%Z -> (0 <= pl <= 1)%Z -> plz = Z.b2z (pl =? 0)%Z -> pfx = (79898 + prefix)%Z ->
    (0 <= y1 < 2^128)%Z ->
    fmt_fp_nonfin o0 y1 w fl t prefix pl = Some (o1, ret) ->
    evt asegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (-5)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 p) (Z_to_bv 64 t) (Z_to_bv 64 6431832) (Z_to_bv 64 512) SPv (Z_to_bv 64 w) (Z_to_bv 64 (hi64 y1)) (Z_to_bv 64 (lo64 y1)) (Z_to_bv 64 Fp) (Z_to_bv 64 fl) x28 x29 x30 x31)
          F (Z_to_bv 64 0xbcde0) fc None m (seg_rom asegs)).
  Proof using AB AF GLO Hfl Ht Hw J256 ROOM SPHI SPLO RIP IFX CTX0 CKB0.
    intros until pfx. intros FI FRM FRs E2 EB BF BIGb WF Hpre Hpl Hplz Hpfx Ry1 HN. dest_finv FI. prune. clear Hp. pose_word_ranges.
    assert (Rfw : (0 <= Fp < 2^64)%Z) by apply (zr_word fw).
    pose proof (lo64_range y1) as Rylo. pose proof (hi64_range y1) as Ryhi.
    unfold fmt_fp_nonfin in HN. destruct (Z.ltb_spec w 0) as [Wn|Wp]; [discriminate HN|].
    rewrite (pad_id o0) in HN by lia. cbv beta iota in HN. rewrite pad_id in HN by lia. cbv beta iota in HN. unfold out in HN.
    rewrite Z.max_r in HN by lia.
    set (str := if negb (f128_le y1 y1 =? 0) then (if negb (Z.land t 32 =? 0) then STR_nan else STR_NAN) else (if negb (Z.land t 32 =? 0) then STR_inf else STR_INF)) in HN.
    injection HN as Eo1 Eret.
    assert (Lstr : length str = 3%nat) by (subst str; destruct (negb _), (negb _); reflexivity).
    assert (Lpx : length (zsub PREFIX_STR prefix pl) = Z.to_nat pl) by (apply zsub_length; cbn; lia).
    assert (Lo1 : length o1 = (length o0 + Z.to_nat pl + 3)%nat) by (rewrite <- Eo1, !app_length, Lpx, Lstr; lia).
    zs. zs. zs. zs. zs.
    zs. call letf2_callv. 1:{ hyp. }
    lazymatch goal with |- evt _ _ (MS (mkR ?r1 _ _ _ ?r5 ?r6 ?r7 _ _ _ ?r11 ?r12 ?r13 ?r14 ?r15 ?r16 ?r17 _ _ _ _ _ _ _ _ _ _ ?r28 ?r29 ?r30 ?r31) _ _ _ _ ?mcur _) =>
    assert (J68 : forall (S : Z) (x10' x11' x12' : word),
      (forall mm, mem_inv asegs mm -> bytes_at asegs mm S (zb str)) -> (forall mm, rod_chk_fp mm -> chkr mm S 3) -> (0 <= S)%Z -> (S + 3 <= 6438912)%Z ->
      evt asegs POST
        (MS (mkR r1 SPv gp tp r5 r6 r7 sp (Z_to_bv 64 (Z.land t 32)) x10' x11' x12' r13 r14 r15 r16 r17
                 (Z_to_bv 64 p) (Z_to_bv 64 S) (Z_to_bv 64 6431832) (Z_to_bv 64 pl) SPv (Z_to_bv 64 w) (Z_to_bv 64 (hi64 y1)) (Z_to_bv 64 (lo64 y1)) (Z_to_bv 64 Fp) (Z_to_bv 64 fl) r28 r29 r30 r31)
            F (Z_to_bv 64 0xbced8) fc None mcur (seg_rom asegs)))
    end.
    2:{
      zs. if_cases Kt; zify_cond Kt.
      -
        zs. zs. zs. zs. zs. zs. if_cases Kn; zify_cond Kn; rewrite f128_le_land64_zero in Kn.
        + apply J68; [| (intros mm (_ & _ & R3 & R4 & R5 & R6); first [exact R3 | exact R4 | exact R5 | exact R6]) | lia | lia]. subst str. rewrite (proj2 (Z.eqb_neq _ _) Kn). rewrite (proj2 (Z.eqb_eq (Z.land t 32) 0) Kt). cbn [negb]. exact str_NAN_ro.
        + zs. apply J68; [| (intros mm (_ & _ & R3 & R4 & R5 & R6); first [exact R3 | exact R4 | exact R5 | exact R6]) | lia | lia]. subst str. rewrite (proj2 (Z.eqb_eq _ _) Kn). rewrite (proj2 (Z.eqb_eq (Z.land t 32) 0) Kt). cbn [negb]. exact str_INF_ro.
      -
        zs. zs. zs. zs. zs. zs. if_cases Kn; zify_cond Kn; rewrite f128_le_land64_zero in Kn.
        + zs. apply J68; [| (intros mm (_ & _ & R3 & R4 & R5 & R6); first [exact R3 | exact R4 | exact R5 | exact R6]) | lia | lia]. subst str. rewrite (proj2 (Z.eqb_eq _ _) Kn). rewrite (proj2 (Z.eqb_neq (Z.land t 32) 0) Kt). cbn [negb]. exact str_inf_ro.
        + zs. apply J68; [| (intros mm (_ & _ & R3 & R4 & R5 & R6); first [exact R3 | exact R4 | exact R5 | exact R6]) | lia | lia]. subst str. rewrite (proj2 (Z.eqb_neq _ _) Kn). rewrite (proj2 (Z.eqb_neq (Z.land t 32) 0) Kt). cbn [negb]. exact str_nan_ro. }
    intros S x10' x11' x12' SRCs CKs HS0 HS.
    lazymatch goal with |- evt _ _ (MS (mkR ?r1 _ _ _ ?r5 ?r6 ?r7 _ _ _ ?r11 ?r12 ?r13 ?r14 ?r15 ?r16 ?r17 _ _ _ _ _ _ _ _ _ _ ?r28 ?r29 ?r30 ?r31) _ _ _ _ ?mcur _) =>
    assert (J2 : forall (x10'' : word),
      evt asegs POST
        (MS (mkR r1 SPv gp tp r5 r6 r7 sp (Z_to_bv 64 (pl + 3)) x10'' r11 r12 r13 r14 r15 r16 r17
                 (Z_to_bv 64 p) (Z_to_bv 64 S) (Z_to_bv 64 6431832) (Z_to_bv 64 pl) SPv (Z_to_bv 64 w) (Z_to_bv 64 (hi64 y1)) (Z_to_bv 64 (lo64 y1)) (Z_to_bv 64 Fp) (Z_to_bv 64 fl) r28 r29 r30 r31)
            F (Z_to_bv 64 0xbcf58) fc None mcur (seg_rom asegs)))
    end.
    2:{ zs. zs. zs. if_cases Kla; zify_cond Kla.
        - apply J2.
        - zs. if_cases Kw; zify_cond Kw; [apply J2 | exfalso; lia]. }
    intros x10''.
    dest_wfile WF.
    destruct (flags_read4 _ _ _ _ _ _ _ _ FC) as (flw & RD4 & Eflw & Rflw).
    zs. zs. zs. if_cases Kfe; zify_cond Kfe; [exfalso; rewrite land_zx32_32 in Kfe; congruence|]. clear RD4 Kfe.
    zs. rewrite Hpfx. zs. zs.
    lazymatch goal with MI' : mem_inv asegs ?mm |- _ =>
      pose proof (bytes_at_slice _ _ _ (Z.to_nat prefix) (Z.to_nat pl) (prefix_u8ro _ MI') ltac:(rewrite zb_length; cbn; lia)) as SRC end.
    rewrite Z2Nat.id in SRC by lia. rewrite <- zb_zsub in SRC by lia.
    set (px := zsub PREFIX_STR prefix pl) in *.
    set (pbs := zb px) in *.
    assert (Lpbs : length pbs = Z.to_nat pl) by (subst pbs; rewrite zb_length; exact Lpx).
    set (c0 := zb o0) in *. assert (Lc0 : length c0 = length o0) by (subst c0; apply zb_length).
    destruct (stk_split asegs _ _ (bv_unsigned sp + -1056 - 2304) _ ST ltac:(lia)) as [STlo STf]. clear ST.
    zs.
    fpA_get.
    lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
      eapply evt_cut;
      [ eapply (fwritex_callR RIP);
        [ exact FC | exact BUF | exact FLG | exact LBF | exact Bpos | exact Bhi | exact SEPfb
        | exact SRC
        | rewrite Lpbs, Z2Nat.id by lia; reflexivity
        | rewrite Lpbs; lia
        | exact STf
        | hyp
        | lia | lia | lia | lia | lia | lia | lia | lia | lia
          | fpA_hsh | fpA_src | fpA_dst | fpA_ictx ]
      | clear FC BUF STf; post_call segs m ]
    end.
    norm_rsegs.
    match goal with X : stk _ _ (bv_unsigned sp + -1056 - 2304)%Z _ |- _ =>
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof (stk_merge asegs mm _ _ _ STlo X ltac:(lia)) as ST end; clear STlo X end.
    lazymatch goal with X : wfile _ _ _ _ _ _ _ (c0 ++ pbs) _ |- _ =>
      subst c0 pbs; rewrite <- zb_app, zb_length, Lpx in X;
      replace (Z.to_nat pl) with (length (o0 ++ px) - length o0)%nat in X by (rewrite app_length, Lpx; lia);
      rename X into WF1 end.
    match goal with X : bytes_at _ _ (79898 + prefix)%Z _ |- _ => clear X end.
    clear FLG LBF Bpos Bhi SEPfb. dest_wfile WF1.
    destruct (flags_read4 _ _ _ _ _ _ _ _ FC) as (flw2 & RD4 & Eflw2 & Rflw2).
    zs. zs. zs. if_cases Kfe; zify_cond Kfe; [exfalso; rewrite land_sx32_32 in Kfe; congruence|]. clear RD4 Kfe.
    zs. zs. zs.
    lazymatch goal with MI' : mem_inv asegs ?mm |- _ => pose proof (SRCs _ MI') as SRC2 end.
    set (sbs := zb str) in *.
    assert (Lsbs : length sbs = 3%nat) by (subst sbs; rewrite zb_length; exact Lstr).
    set (c1 := zb (o0 ++ px)) in *. assert (Lc1 : length c1 = (length o0 + Z.to_nat pl)%nat) by (subst c1; rewrite zb_length, app_length, Lpx; reflexivity).
    set (jk := skipn (length (o0 ++ px) - length o0) junk0) in *.
    assert (Ljk : (length jk = length junk0 - (length (o0 ++ px) - length o0))%nat) by (subst jk; apply skipn_length).
    rewrite app_length, Lpx in Ljk.
    destruct (stk_split asegs _ _ (bv_unsigned sp + -1056 - 2304) _ ST ltac:(lia)) as [STlo STf]. clear ST.
    zs.
    fpA_get.
    lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
      eapply evt_cut;
      [ eapply (fwritex_callR RIP);
        [ exact FC | exact BUF | exact FLG | exact LBF | exact Bpos | exact Bhi | exact SEPfb
        | exact SRC2
        | rewrite Lsbs; reflexivity
        | rewrite Lsbs, Ljk; lia
        | exact STf
        | hyp
        | lia | lia | lia | lia | lia | lia | lia | lia | lia
          | fpA_hsh | fpA_src | fpA_dst | fpA_ictx ]
      | clear FC BUF STf; post_call segs m ]
    end.
    norm_rsegs.
    match goal with X : stk _ _ (bv_unsigned sp + -1056 - 2304)%Z _ |- _ =>
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof (stk_merge asegs mm _ _ _ STlo X ltac:(lia)) as ST end; clear STlo X end.
    lazymatch goal with X : wfile _ _ _ _ _ _ _ (c1 ++ sbs) _ |- _ =>
      subst c1 sbs; rewrite <- zb_app in X; subst jk; rewrite skipn_skipn, Lsbs in X;
      replace (3 + (length (o0 ++ px) - length o0))%nat with (length ((o0 ++ px) ++ str) - length o0)%nat in X by (rewrite !app_length, Lpx, Lstr; lia);
      rename X into WF2 end.
    match goal with X : bytes_at _ _ S _ |- _ => clear X end.
    lazymatch goal with |- evt _ _ (MS (mkR ?r1 _ _ _ ?r5 ?r6 ?r7 _ _ _ ?r11 ?r12 ?r13 ?r14 ?r15 ?r16 ?r17 _ _ _ _ _ _ _ _ _ _ ?r28 ?r29 ?r30 ?r31) _ _ _ _ ?mcur _) =>
    assert (JA4 : forall (x10z x11z : word),
      evt asegs POST
        (MS (mkR r1 SPv gp tp r5 r6 r7 sp (Z_to_bv 64 (pl + 3)) x10z x11z r12 r13 r14 r15 r16 r17
                 (Z_to_bv 64 p) (Z_to_bv 64 S) (Z_to_bv 64 6431832) (Z_to_bv 64 pl) SPv (Z_to_bv 64 w) (Z_to_bv 64 (hi64 y1)) (Z_to_bv 64 (lo64 y1)) (Z_to_bv 64 Fp) (Z_to_bv 64 fl) r28 r29 r30 r31)
            F (Z_to_bv 64 0xbd014) fc None mcur (seg_rom asegs)))
    end.
    { intros x10z x11z.
      zs. if_cases Klt; zify_cond Klt; [exfalso; lia|].
      zs. zs. replace (pl + 3)%Z with ret by lia.
      zs. zs. zs. if_cases Kc; zify_cond Kc; try (exfalso; clear -Kc; apply Kc; reflexivity).
      do 15 zs.
      release_frame BIGb ST (bv_unsigned sp + -544)%Z.
      release_frame FRs ST (bv_unsigned sp + -424)%Z.
      release_frame E2 ST (bv_unsigned sp + -417)%Z.
      release_frame EB ST (bv_unsigned sp + -405)%Z.
      release_frame BF ST (bv_unsigned sp + -368)%Z.
      release_frame FRhi ST (bv_unsigned sp)%Z.
      zs.
      apply evt_done. unfold fmt_fp_post.
      repeat (lazymatch goal with |- ex _ => eexists end).
      split; [ ms_eq | ].
      split; [unfold Wfp; hyp|]. split; [hyp|]. split; [hyp|]. split; [exact FRM|]. split; [exact ST|].
      split; [rewrite <- Eo1; exact WF2|]. split; [unfold ssp_cells, got_ssp, ssp_guard; split; [exact GOT | exact SSP] | intros k _; reflexivity]. }
    zs. zs. zs. zs. if_cases Kla; zify_cond Kla.
    - apply JA4.
    - zs. if_cases Kw; zify_cond Kw; [apply JA4 | exfalso; lia].
  Qed.

End FmtFp.
