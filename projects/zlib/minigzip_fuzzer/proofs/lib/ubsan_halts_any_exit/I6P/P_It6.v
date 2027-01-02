(*         2026-10-30 (P callee kits, TL 18:17Z): I6SF/S_It6 carried to the dsl plain image (SrcO_zlib_minigzip_fuzzer_repro, AddrP)
(* symoff: moved to the 1.4 link (zl14-85kb) *)
   by                  (inflate_table is efl <-> P relocation-only). *)
(* I6SF (       , 2026-10-30): the FLUSH side's copy of I6S/S_It6, on IK6P (the flush image's table addresses).
   I6S/S_It0 / 3 / 4 / 5 / 6 are shared with the dsl side (I6U/T_It1 .. T_It7), which needs IK6, so they stay on IK6 and
   the flush cone (I6S/S_It7, J6S/Itab6) uses these copies. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5 11db04b691a4262eab0cf7f64c3616fe *)
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk ShapeAlg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import
  ZIface InflateState Inftrees InftreesCoverage ItableModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.I6P Require Import Base.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.IK Require Import ZTac ZMem ZCall ZCallL ZArr ZArr4. From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.IK6P Require Import IDefs ISpecs ITac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.I6P Require Import P_It0 P_It1 P_It3.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Section S7IT6.
Variables (ty : codetype) (lf : Z -> Z) (lens_ofs codes nx bits : Z) (cf wf : Z -> Z) (p pb sp ret vgp vtp zc : Z).
Hypothesis C : itc ty lf lens_ofs codes nx bits cf wf p pb sp ret 192 zc.

#[local] Abbreviation PR := (pregs p lens_ofs codes pb sp vgp vtp (cty ty)).
#[local] Abbreviation PR6 := (pregs6 lens_ofs p pb sp vgp vtp).
#[local] Abbreviation cA := (arr_get (cntA lf lens_ofs codes)).
#[local] Abbreviation cntAr := (cntA lf lens_ofs codes).
#[local] Abbreviation mx := (mxA lf lens_ofs codes).
#[local] Abbreviation mn := (mnA lf lens_ofs codes).
#[local] Abbreviation rt := (rootA lf lens_ofs codes bits).
#[local] Abbreviation work1Ar := (work1A lf lens_ofs codes wf).
#[local] Abbreviation X := (itm_ctx ty (lensA lf) lens_ofs nx (rootA lf lens_ofs codes bits) (mxA lf lens_ofs codes)).
#[local] Abbreviation CR := (cregs ty lf lens_ofs codes bits p pb sp vgp vtp).
#[local] Abbreviation SR := (sregs p).
#[local] Abbreviation CM := (cmem ty lf lens_ofs codes nx wf p sp).
#[local] Abbreviation SM := (smem p sp).
#[local] Abbreviation SP := (spure lf lens_ofs codes nx bits wf).
#[local] Abbreviation st0 := (itm_st0 (mnA lf lens_ofs codes) nx (rootA lf lens_ofs codes bits) (cntA lf lens_ofs codes) (tblA cf) (work1A lf lens_ofs codes wf)).

Ltac xaddr := pose proof (xaddr_facts _ _ _ _ _ _ _ _ _ _ _ _ _ C) as (XS1 & XS2 & XA1 & XA2 & XB1 & XB2 & XN).

(* [comment removed for export] *)
Definition pregs3 (R : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l R l kSP = sp + -192 /\ zget_l R l kGP = vgp /\ zget_l R l kTP = vtp.
Ltac close_pregs3 := unfold pregs3; split_conj; zreg.

Lemma ne_pow : forall k, 1 <= k <= 15 ->
  it_not_enough ty (itm_used k) = match ty with CODES => false | _ => negb (k <=? 9) end.
Proof.
  intros k Hk. rewrite itm_used_pow2 by lia_std. unfold it_not_enough, ENOUGH_LENS, ENOUGH_DISTS.
  assert (E : forall b : bool, (if b then true else false) = b) by (destruct b; reflexivity).
  destruct ty; [reflexivity| |].
  - destruct (Z.leb_spec k 9); cbn [negb].
    + apply Z.ltb_ge. assert (2 ^ k <= 2 ^ 9) by (apply Z.pow_le_mono_r; lia_std). change (2 ^ 9) with 512 in *. lia_std.
    + apply Z.ltb_lt. assert (2 ^ 10 <= 2 ^ k) by (apply Z.pow_le_mono_r; lia_std). change (2 ^ 10) with 1024 in *. lia_std.
  - destruct (Z.leb_spec k 9); cbn [negb].
    + apply Z.ltb_ge. assert (2 ^ k <= 2 ^ 9) by (apply Z.pow_le_mono_r; lia_std). change (2 ^ 9) with 512 in *. lia_std.
    + apply Z.ltb_lt. assert (2 ^ 10 <= 2 ^ k) by (apply Z.pow_le_mono_r; lia_std). change (2 ^ 10) with 1024 in *. lia_std.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma init_s : forall Rb l M MD T,
  m_halted MD = None -> PR6 Rb l -> zget_l Rb l kT0 = mx -> zget_l Rb l kT1 = mn -> zget_l Rb l kA7 = rt ->
  (* s1 (zlib 1.4): match is in a0 and base in t2 when the switch joins at +0x43c (P_It3.cregs) *)
  zget_l Rb l kA0 = it_match ty -> zget_l Rb l kT3 = EXA ty p -> zget_l Rb l kT2 = BSA ty p ->
  1 <= mx -> CM M -> SM st0 M ->
  (forall R', CR R' [] -> SR st0 R' [] -> realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x470)) (zupd R' []) M MD) T) ->
  realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x43c)) (zupd Rb l) M MD) T.
Proof.
  intros Rb l M MD T Hh HP LT0 LT1 LA7 LA2 LT3 LT4 Hmx HM HSM K.
  pose proof C as C'. open_itc C'. open_pregs6 HP. open_cmem HM. zkeys. clear Hprom HtyC HtyD Hpb.
  pose proof (rt_facts _ _ _ _ _ _ _ _ _ _ _ _ _ C Hmx) as (RT1 & RT2 & RT3). pose proof (pow2_le15 rt ltac:(lia)) as PRT.
  zrebase.
  zstep Rfd. zstep Rfd. zstep Rfd. zstep Rfd.            (* [comment removed for export] *)
  zstep Rfd.                                              (* [comment removed for export] *)
  zstep Rfd.                                              (* [comment removed for export] *)
  zstep Rfd. zsetreg (2 ^ rt) ltac:(symmetry; apply sllw_1; lia).          (* [comment removed for export] *)
  zstep Rfd. zsetreg (2 ^ rt - 1) ltac:(rewrite swrap32_small by lia; lia). (* [comment removed for export] *)
  zstep Rfd. zstep Rfd. zstep Rfd.                       (* [comment removed for export] *)
  zstep Rfd. zsetreg (2 ^ rt) ltac:(symmetry; apply sllw_1; lia).          (* [comment removed for export] *)
  zstep Rfd. zsetreg (-1) ltac:(reflexivity).                               (* [comment removed for export] *)
  lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (K Rx) end.
  - close_cregs.
  - unfold sregs. cbn [t_sym t_len t_drop t_used t_huff t_next t_curr t_low itm_st0]. rewrite itm_used_pow2 by lia.
    unfold lowS. cbn [Z.eqb Pos.eqb]. split_conj; zreg.
Qed.

Lemma ty_cases :
  (ty = CODES /\ cty ty = 0 /\ it_match ty = 20 /\ EXA ty p = 0 /\ BSA ty p = 0 /\ NE ty = 0 /\ isL ty = 0 /\ isD ty = 0)
  \/ (ty = LENS /\ cty ty = 1 /\ it_match ty = 257 /\ EXA ty p = AddrP.d_inflate_table__lext /\ BSA ty p = AddrP.d_inflate_table__lbase /\ NE ty = 29 /\ isL ty = 1 /\ isD ty = 0)
  \/ (ty = DISTS /\ cty ty = 2 /\ it_match ty = 0 /\ EXA ty p = AddrP.d_inflate_table__dext /\ BSA ty p = AddrP.d_inflate_table__dbase /\ NE ty = 32 /\ isL ty = 0 /\ isD ty = 1).
Proof. destruct ty; [left | right; left | right; right]; repeat split; reflexivity. Qed.

(* s1 (            ) 2026-11-12, zlib 1.4: CODES has no base / extra table (NULL, no entry): the empty array at 0 *)
Lemma mem_arr_nil : forall (M : mem) (f : Z -> Z), mem_arr 2 R_segs M 0 0 f.
Proof.
  intros M f. unfold mem_arr. split; [lia|]. split; [lia|]. split; [lia|]. split; [rewrite two64_eq; lia|].
  intros i Hi. exfalso. lia.
Qed.

Lemma spure_st0 : 1 <= mx -> SP st0.
Proof.
  intros Hmx. pose proof C as C'. open_itc C'. unfold spure. cbn [t_work t_low t_drop t_next t_count t_tbl itm_st0]. split_conj.
  - reflexivity.
  - unfold ZSEP. left. reflexivity.
  - unfold ZSEP. left. reflexivity.
  - lia_std.
  - lia_std.
  - intros j Hj. pose proof (cA_range _ _ _ _ _ _ _ _ _ _ _ _ _ C j). lia_std.
  - intros j Hj. rewrite tblA_get. apply Hcf. exact Hj.
  - rewrite cntA_eq. apply cntK_len.
  - unfold tblA. apply arr_len_init.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma switch_s : forall Rb l M MD T,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kT0 = mx -> zget_l Rb l kT1 = mn -> zget_l Rb l kA7 = rt -> 1 <= mx ->
  mem_wr R_segs M (sp - 192) 192 -> mem_wr R_segs M p 7160 ->
  mem_arr 2 R_segs M (p + 152) 320 lf -> mem_arr 2 R_segs M (p + 792) 288 (arr_get work1Ar) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA -> mem_arr 4 R_segs M (p + 1368) 1444 cf ->
  mem_u64 R_segs M (p + 144) (p + 1368 + 4 * nx) ->
  mem_arr 2 R_segs M AddrP.d_inflate_table__lbase 29 (arr_get lbase_a) -> mem_arr 2 R_segs M AddrP.d_inflate_table__lext 29 (arr_get lext_a) ->
  mem_arr 2 R_segs M AddrP.d_inflate_table__dbase 32 (arr_get dbase_a) -> mem_arr 2 R_segs M AddrP.d_inflate_table__dext 32 (arr_get dext_a) ->
  (forall R' M', CR R' [] -> SR st0 R' [] -> mpost R_segs M M' (sp + -184) (sp + -168) 0 0 ->
     CM M' -> SM st0 M' -> SP st0 -> it_not_enough ty (itm_used rt) = false ->
     realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x470)) (zupd R' []) M' MD) T) ->
  (forall R' M', PR6 R' [] -> zget_l R' [] kA6 = 1 -> mpost R_segs M M' (sp + -184) (sp + -168) 0 0 ->
     it_not_enough ty (itm_used rt) = true ->
     realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x674)) (zupd R' []) M' MD) T) ->
  realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x3a0)) (zupd Rb l) M MD) T.
Proof.
  intros Rb l M MD T Hh HP LT0 LT1 LA7 Hmx Wf Wp Hlens Hwork Hcnt Htbl Hnext Hlb Hle Hdb Hde KBODY KFAIL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys. xaddr. clear HtyC HtyD.
  pose proof (rt_facts _ _ _ _ _ _ _ _ _ _ _ _ _ C Hmx) as (RT1 & RT2 & RT3).
  pose proof (spure_st0 Hmx) as HSP.
  assert (HSM : forall Mq, mem_arr 2 R_segs Mq (sp + -136) 16 cA -> mem_arr 4 R_segs Mq (p + 1368) 1444 cf -> SM st0 Mq).
  { intros Mq A B. unfold smem. cbn [t_count t_tbl itm_st0]. split; [exact A|].
    eapply mem_arr_ext; [exact B|]. intros j _. symmetry. apply tblA_get. }
  pose proof (ne_pow rt ltac:(lia)) as NE.
  pose proof (mpost_stable R_segs M (sp + -184) (sp + -168) 0 0 ltac:(lia) ltac:(rewrite two64_eq; lia) ltac:(lia) ltac:(rewrite two64_eq; lia)) as HST.
  assert (HAG : framed (fun X => mpost R_segs M X (sp + -184) (sp + -168) 0 0) M) by (apply mpost_refl).
  zrebase.
  destruct ty_cases as [(Ety & E0 & EM & EX & EB & EN & EL & ED) | [(Ety & E0 & EM & EX & EB & EN & EL & ED) | (Ety & E0 & EM & EX & EB & EN & EL & ED)]];
    rewrite E0 in LA0.
  - (* [comment removed for export] *)
    (* s1 (            ) 2026-11-12, zlib 1.4's switch: + 0x3a0 a2 := 2; beq a0,a2 (DISTS); a6 := 1; beq a0,a6 (LENS);
       bne a0,zero (default); CODES: 8(sp) := 0; t2 := 0; t3 := 0; 16(sp) := 0; a0 := 20; j + 0x43c *)
    zstep Rfd. zbr Rfd false.
    zstep Rfd. zbr Rfd false.
    zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd. zstep Rfd. zstep Rfd. zstep Rfd.
    eapply init_s; try eassumption; try lia.
    all: try kauto.
    all: lazymatch goal with
         | |- cmem _ _ _ _ _ _ _ _ _ => unfold cmem; rewrite EX, EB, EN, EL, ED, Ety; split_conj; first [assumption | apply mem_arr_nil]
         | |- smem _ _ _ _ => apply HSM; assumption
         | |- _ => idtac
         end.
    intros R' HC' HS'. eapply KBODY; try assumption.
    + unfold cmem. rewrite EX, EB, EN, EL, ED, Ety. split_conj; first [assumption | apply mem_arr_nil].
    + apply HSM; assumption.
    + rewrite NE, Ety. reflexivity.
  - (* [comment removed for export] *)
    (* s1 (zlib 1.4): a2 := 2; beq a0,a2 no; a6 := 1; beq a0,a6 TAKEN -> + 0x3cc: a0 := 9; bltu a0,a7 (root > 9) *)
    zstep Rfd. zbr Rfd false.
    zstep Rfd. zbr Rfd true.
    zstep Rfd.
    destruct (Z_lt_le_dec 9 rt) as [BIG|OK].
    + zbr Rfd true.                                        (* [comment removed for export] *)
      lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KFAIL Rx M) end.
      all: try kauto. all: try exact HAG.
      rewrite NE, Ety. destruct (Z.leb_spec rt 9); [lia | reflexivity].
    + zbr Rfd false.
      zstep Rfd.                                           (* [comment removed for export] *)
      zstep Rfd.                                           (* [comment removed for export] *)
      zstep Rfd. zstep Rfd. zstep Rfd. zstep Rfd.          (* [comment removed for export] *)
      zstep Rfd. zstep Rfd.                                (* [comment removed for export] *)
      zstep Rfd.                                           (* [comment removed for export] *)
      eapply init_s; try eassumption; try lia.
      all: try kauto.
      all: lazymatch goal with
           | |- cmem _ _ _ _ _ _ _ _ _ => unfold cmem; rewrite EX, EB, EN, EL, ED, Ety; split_conj; assumption
           | |- smem _ _ _ _ => apply HSM; assumption
           | |- _ => idtac
           end.
      intros R' HC' HS'. eapply KBODY; try assumption.
      * unfold cmem. rewrite EX, EB, EN, EL, ED, Ety. split_conj; assumption.
      * apply HSM; assumption.
      * rewrite NE, Ety. destruct (Z.leb_spec rt 9); [reflexivity | lia].
  - (* [comment removed for export] *)
    (* s1 (zlib 1.4): a2 := 2; beq a0,a2 TAKEN -> + 0x3f8: a0 := 9; a6 := 1; bltu a0,a7 (root > 9) -> + 0x674;
       else a0 := 0; 16(sp) := 0; auipc a2; auipc a6; t3 := dext; t2 := dbase; a2 := 1; 8(sp) := 1; j + 0x43c *)
    zstep Rfd. zbr Rfd true.
    zstep Rfd. zstep Rfd.
    destruct (Z_lt_le_dec 9 rt) as [BIG|OK].
    + zbr Rfd true.
      lazymatch goal with |- realizes _ (zcfg _ _ ?Rx ?Mx _) _ => eapply (KFAIL Rx Mx) end.
      all: try kauto. all: try exact HAG.
      rewrite NE, Ety. destruct (Z.leb_spec rt 9); [lia | reflexivity].
    + zbr Rfd false.
      zstep Rfd. zstep Rfd. zstep Rfd. zstep Rfd. zstep Rfd. zstep Rfd. zstep Rfd. zstep Rfd. zstep Rfd.
      eapply init_s; try eassumption; try lia.
      all: try kauto.
      all: lazymatch goal with
           | |- cmem _ _ _ _ _ _ _ _ _ => unfold cmem; rewrite EX, EB, EN, EL, ED, Ety; split_conj; assumption
           | |- smem _ _ _ _ => apply HSM; assumption
           | |- _ => idtac
           end.
      intros R' HC' HS'. eapply KBODY; try assumption.
      * unfold cmem. rewrite EX, EB, EN, EL, ED, Ety. split_conj; assumption.
      * apply HSM; assumption.
      * rewrite NE, Ety. destruct (Z.leb_spec rt 9); [reflexivity | lia].
Qed.

(* [comment removed for export] *)
Lemma entry_write2 : forall M base n f i lo a0 a2,
  mem_arr 4 R_segs M base i f ->
  mem_arr 4 R_segs M (base + 4 * (i + 1)) (n - (i + 1)) (fun j => f (i + 1 + j)) ->
  mem_u16 R_segs M a0 lo -> mem_u16 R_segs M a2 0 ->
  a0 = base + 4 * i -> a2 = a0 + 2 -> 0 <= i < n -> base + 4 * n <= two64 -> 0 <= base -> 0 <= lo < 65536 ->
  mem_arr 4 R_segs M base n (zfupd f i lo).
Proof.
  intros M base n f i lo a0 a2 H1 H2 Hlo Hhi -> -> Hi Hn Hb Rlo.
  eapply mem_arr4_fill; [exact H1 | | exact H2 | lia | lia].
  change 4%nat with (2 + 2)%nat. rewrite Z_to_le_bytes_add. unfold mem_u16 in *.
  apply mem_is_app; [exact Hlo | | rewrite two64_eq in *; lia | rewrite !length_Z_to_le_bytes; cbn; rewrite two64_eq in *; lia].
  rewrite length_Z_to_le_bytes. change (Z.of_nat 2) with 2.
  replace (Z.shiftr lo (8 * 2)) with 0 by (rewrite Z.shiftr_div_pow2 by lia; symmetry; apply Z.div_small; lia). exact Hhi.
Qed.

(* [comment removed for export] *)
Definition slots (M : mem) (v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : Z) : Prop :=
  mem_u64 R_segs M (sp + -8) v1 /\ mem_u64 R_segs M (sp + -16) v8 /\ mem_u64 R_segs M (sp + -24) v9 /\
  mem_u64 R_segs M (sp + -32) v18 /\ mem_u64 R_segs M (sp + -40) v19 /\ mem_u64 R_segs M (sp + -48) v20 /\
  mem_u64 R_segs M (sp + -56) v21 /\ mem_u64 R_segs M (sp + -64) v22 /\ mem_u64 R_segs M (sp + -72) v23 /\
  mem_u64 R_segs M (sp + -80) v24 /\ mem_u64 R_segs M (sp + -88) v25 /\ mem_u64 R_segs M (sp + -96) v26 /\
  mem_u64 R_segs M (sp + -104) v27.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma epilogue_s : forall Rb l M MD T v v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27,
  m_halted MD = None -> zget_l Rb l kSP = sp + -192 -> zget_l Rb l kA6 = v ->
  slots M v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 -> Z.land v1 (-2) = v1 -> 0 <= v1 < two64 ->
  (forall R', zget_l R' [] kA0 = v -> zget_l R' [] kSP = sp -> zget_l R' [] kRA = v1 ->
     zget_l R' [] kS0 = v8 -> zget_l R' [] kS1 = v9 -> zget_l R' [] kS2 = v18 -> zget_l R' [] kS3 = v19 ->
     zget_l R' [] kS4 = v20 -> zget_l R' [] kS5 = v21 -> zget_l R' [] kS6 = v22 -> zget_l R' [] kS7 = v23 ->
     zget_l R' [] kS8 = v24 -> zget_l R' [] kS9 = v25 -> zget_l R' [] kS10 = v26 -> zget_l R' [] kS11 = v27 ->
     zget_l R' [] kGP = zget_l Rb l kGP -> zget_l R' [] kTP = zget_l Rb l kTP ->
     realizes R_segs (zcfg R_segs v1 (zupd R' []) M MD) T) ->
  realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x674)) (zupd Rb l) M MD) T.
Proof.
  intros Rb l M MD T v v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 Hh LSP LA6 HSL Hev Hv1 K.
  remember (zget_l Rb l kGP) as vgp' eqn:EG. remember (zget_l Rb l kTP) as vtp' eqn:ET. symmetry in EG, ET.
  pose proof C as C'. open_itc C'. zkeys. clear Hprom HtyC HtyD Hpb Hlf Hcf Hwf Hlens15.
  unfold slots in HSL. destruct HSL as (M1 & M8 & M9 & M18 & M19 & M20 & M21 & M22 & M23 & M24 & M25 & M26 & M27).
  zrebase.
  zstep Rfd.                                       (* [comment removed for export] *)
  do 13 (zstep Rfd).                               (* [comment removed for export] *)
  zstep Rfd.                                       (* [comment removed for export] *)
  zret Rfd.                                        (* [comment removed for export] *)
  lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (K Rx) end.
  all: zreg.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma setbits_s : forall Rb l M MD T rv,
  m_halted MD = None -> pregs3 Rb l -> zget_l Rb l kA4 = pb -> zget_l Rb l kA7 = rv -> mem_wr R_segs M p 7160 ->
  (forall R' M', pregs3 R' [] -> zget_l R' [] kA6 = 0 -> mpost R_segs M M' pb (pb + 4) 0 0 -> mem_u32 R_segs M' pb rv ->
     realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x674)) (zupd R' []) M' MD) T) ->
  realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x66c)) (zupd Rb l) M MD) T.
Proof.
  intros Rb l M MD T rv Hh HP LA4 LA7 Wp K.
  pose proof C as C'. open_itc C'. unfold pregs3 in HP. destruct HP as (LSP & LGP & LTP). zkeys. clear Hprom HtyC HtyD Hlf Hcf Hwf Hlens15. unfold ZSEP in Hpb.
  pose proof (mpost_stable R_segs M pb (pb + 4) 0 0 ltac:(lia) ltac:(rewrite two64_eq; lia) ltac:(lia) ltac:(rewrite two64_eq; lia)) as HST.
  assert (HAG : framed (fun X => mpost R_segs M X pb (pb + 4) 0 0) M) by (apply mpost_refl).
  zrebase.
  (* s1 (zlib 1.4): + 0x66c `addi a6,zero,0`; + 0x670 `sw a7,0(a4)`; two instructions (1.3.1: three) *)
  zstep Rfd.
  zstep Rfd.
  lazymatch goal with |- realizes _ (zcfg _ _ ?Rx ?Mx _) _ => eapply (K Rx Mx) end.
  all: try kauto. all: try close_pregs3. all: exact HAG.
Qed.

Lemma it_room_ge : 128 <= it_room ty.
Proof. destruct ty; cbn; unfold ENOUGH_LENS, ENOUGH_DISTS; lia_std. Qed.

(* [comment removed for export] *)
Definition rsT : list (Z * Z) := [(p + 1368, 5776); (p + 144, 8); (pb, 4)].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma break_tail_s : forall st Rb l M MD T,
  m_halted MD = None -> CR Rb l -> SR st Rb l -> zget_l Rb l kS8 = t_len st - t_drop st ->
  CM M -> SM st M -> SP st ->
  0 <= t_len st - t_drop st <= 15 -> 0 <= t_used st < 65536 -> 0 <= t_huff st ->
  (t_huff st <> 0 -> 0 <= t_next st + t_huff st < 1444) ->
  (forall R' M', pregs3 R' [] -> zget_l R' [] kA6 = 0 -> mpostL R_segs M M' rsT ->
     mem_arr 4 R_segs M' (p + 1368) 1444
       (arr_get (if negb (t_huff st =? 0) then arr_set (t_tbl st) (t_next st + t_huff st) (code_pack 64 (t_len st - t_drop st) 0)
                 else t_tbl st)) ->
     mem_u64 R_segs M' (p + 144) (p + 1368 + 4 * (nx + t_used st)) -> mem_u32 R_segs M' pb rt ->
     mem_wr R_segs M' (sp - 192) 192 -> mem_wr R_segs M' p 7160 ->
     mem_arr 2 R_segs M' (p + 152) 320 lf -> mem_arr 2 R_segs M' (p + 792) 288 (arr_get work1Ar) ->
     realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x674)) (zupd R' []) M' MD) T) ->
  realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x638)) (zupd Rb l) M MD) T.
Proof.
  intros st Rb l M MD T Hh HC HS LS8 HM HSM HP Hhb Hused Hhuff Hfit K.
  pose proof C as C'. open_itc C'. open_cmem HM. open_smem HSM. open_spure HP. zkeys. xaddr.
  clear Hprom HtyC HtyD Hlf Hcf Hwf Hlens15 LOWR DROPR.
  (* [comment removed for export] *)
  (* s1 (zlib 1.4): the end-of-table store uses a0 (`addi a0,zero,64`), where 1.4 keeps match, so cregs does not
     hold at + 0x658; the tail needs only the base registers and a7 = root *)
  assert (J80 : forall RJ MJ, PR6 RJ [] -> zget_l RJ [] kA7 = rt -> zget_l RJ [] kT5 = t_used st ->
            mpost R_segs M MJ (p + 1368) (p + 7144) 0 0 ->
            mem_arr 4 R_segs MJ (p + 1368) 1444
              (arr_get (if negb (t_huff st =? 0) then arr_set (t_tbl st) (t_next st + t_huff st) (code_pack 64 (t_len st - t_drop st) 0)
                        else t_tbl st)) ->
            mem_wr R_segs MJ (sp - 192) 192 -> mem_wr R_segs MJ p 7160 ->
            mem_arr 2 R_segs MJ (p + 152) 320 lf -> mem_arr 2 R_segs MJ (p + 792) 288 (arr_get work1Ar) ->
            mem_u64 R_segs MJ (p + 144) (p + 1368 + 4 * nx) ->
            realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x658)) (zupd RJ []) MJ MD) T).
  { intros RJ MJ HPJ JA7 JT5 HPO HtblJ WfJ WpJ HlensJ HworkJ HnextJ.
    clear Hcnt Htbl Wf Wp Hlens Hwork Hnext HslD HslL Hext Hbase. open_pregs6 HPJ. zkeys.
    pose proof (mpost_stable R_segs MJ (p + 144) (p + 152) 0 0 ltac:(lia) ltac:(rewrite two64_eq; lia) ltac:(lia) ltac:(rewrite two64_eq; lia)) as HST.
    assert (HAG : framed (fun X => mpost R_segs MJ X (p + 144) (p + 152) 0 0) MJ) by (apply mpost_refl).
    zrebase.
    zstep Rfd.                                         (* [comment removed for export] *)
    zstep Rfd. zstep Rfd. zsetreg (4 * t_used st) ltac:(symmetry; apply zext32_x4; lia).   (* [comment removed for export] *)
    zstep Rfd. zsetreg (p + 1368 + 4 * (nx + t_used st)) ltac:(lia).                       (* [comment removed for export] *)
    zstep Rfd.                                         (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx ?Mx _) _ => eapply (setbits_s Rx [] Mx MD T rt Hh) end.
    all: try kauto. all: try close_pregs3.
    intros R' M' HP' LA6 HPO2 Hbits'.
    destruct HPO2 as [HA2 HW2].
    eapply K; try eassumption.
    - (* [comment removed for export] *)
      pose proof (framed_mpostL_trans2 R_segs M M MJ rsT _ _ _ _ (mpostL_refl R_segs M rsT) HPO ltac:(left; cbn; left; lia) ltac:(right; lia)) as F1.
      pose proof (framed_mpostL_trans2 R_segs M MJ _ rsT _ _ _ _ F1 HAG ltac:(left; cbn; right; left; lia) ltac:(right; lia)) as F2.
      exact (framed_mpostL_trans2 R_segs M _ M' rsT _ _ _ _ F2 (conj HA2 HW2) ltac:(left; cbn; right; right; left; lia) ltac:(right; lia)).
    - eapply mem_arr_magree; [exact HA2 | eassumption | unfold ZSEP in Hpb; lia | lia].
    - eapply mem_u64_magree; [exact HA2 | eassumption | lia | rewrite two64_eq; lia | unfold ZSEP in Hpb; lia | lia].
    - apply HW2. assumption.
    - apply HW2. assumption.
    - eapply mem_arr_magree; [exact HA2 | eassumption | unfold ZSEP in Hpb; lia | lia].
    - eapply mem_arr_magree; [exact HA2 | eassumption | unfold ZSEP in Hpb; lia | lia]. }
  pose proof (mpost_stable R_segs M (p + 1368) (p + 7144) 0 0 ltac:(lia) ltac:(rewrite two64_eq; lia) ltac:(lia) ltac:(rewrite two64_eq; lia)) as HST.
  assert (HAG : framed (fun X => mpost R_segs M X (p + 1368) (p + 7144) 0 0) M) by (apply mpost_refl).
  open_cregs HC. open_sregs HS. zkeys. zrebase.
  destruct (Z.eq_dec (t_huff st) 0) as [H0|HN0].
  - zbr Rfd true.                                      (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (J80 Rx M) end.
    all: try kauto. all: try assumption.
    rewrite H0. cbn [Z.eqb negb]. exact Htbl.
  - zbr Rfd false.
    specialize (Hfit HN0).
    destruct (arr4_hole R_segs M (p + 1368) 1444 (arr_get (t_tbl st)) (t_next st + t_huff st) Htbl ltac:(lia)) as [HT1 HT2]. clear Htbl.
    zstep Rfd. zstep Rfd. zsetreg (4 * t_huff st) ltac:(symmetry; apply zext32_x4; lia).   (* [comment removed for export] *)
    zstep Rfd.                                         (* [comment removed for export] *)
    zstep Rfd.                                         (* [comment removed for export] *)
    zstep Rfd.                                         (* [comment removed for export] *)
    zstep Rfd.                                         (* [comment removed for export] *)
    zstep Rfd.                                         (* [comment removed for export] *)
    match goal with
    | Ho : mem_u8 _ ?Mc _ 64, Hb : mem_u8 _ _ _ (t_len st - t_drop st), Hv : mem_u16 _ _ _ 0 |- _ =>
      pose proof (entry_write Mc (p + 1368) 1444 (arr_get (t_tbl st)) (t_next st + t_huff st) _ _ _ _ _ _ HT1 HT2 Ho Hb Hv
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite two64_eq; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Htbl;
      clear Ho Hb Hv HT1 HT2
    end.
    apply mem_arr_arr_set in Htbl; [| rewrite TL; lia].
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx ?Mx _) _ => eapply (J80 Rx Mx) end.
    all: try kauto. all: try assumption.
    destruct (Z.eqb_spec (t_huff st) 0); [lia|]. cbn [negb]. exact Htbl.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma max0_s : forall Rb l M MD T,
  m_halted MD = None -> PR Rb l -> mx = 0 ->
  mem_wr R_segs M p 7160 -> mem_arr 4 R_segs M (p + 1368) 1444 cf -> mem_u64 R_segs M (p + 144) (p + 1368 + 4 * nx) ->
  mem_wr R_segs M (sp - 192) 192 -> mem_arr 2 R_segs M (p + 152) 320 lf -> mem_arr 2 R_segs M (p + 792) 288 wf ->
  (forall R' M', pregs3 R' [] -> zget_l R' [] kA6 = 0 -> mpostL R_segs M M' rsT ->
     mem_arr 4 R_segs M' (p + 1368) 1444 (arr_get (arr_set (arr_set (tblA cf) nx (code_pack 64 1 0)) (nx + 1) (code_pack 64 1 0))) ->
     mem_u64 R_segs M' (p + 144) (p + 1368 + 4 * (nx + 2)) -> mem_u32 R_segs M' pb 1 ->
     mem_wr R_segs M' (sp - 192) 192 -> mem_wr R_segs M' p 7160 ->
     mem_arr 2 R_segs M' (p + 152) 320 lf -> mem_arr 2 R_segs M' (p + 792) 288 wf ->
     realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x674)) (zupd R' []) M' MD) T) ->
  realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x6d8)) (zupd Rb l) M MD) T.
Proof.
  intros Rb l M MD T Hh HP Hmx0 Wp Htbl Hnext Wf Hlens Hwork K.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys. clear Hprom HtyC HtyD Hlf Hwf Hlens15.
  pose proof it_room_ge as HRG.
  assert (Htbl' : mem_arr 4 R_segs M (p + 1368) 1444 (arr_get (tblA cf))).
  { eapply mem_arr_ext; [exact Htbl|]. intros j _. symmetry. apply tblA_get. }
  clear Htbl.
  pose proof (mpostL_stable R_segs M rsT ltac:(cbn; unfold ZSEP in Hpb; rewrite two64_eq; lia)) as HST.
  assert (HAG : framed (fun X => mpostL R_segs M X rsT) M) by (apply mpostL_refl).
  destruct (arr4_hole R_segs M (p + 1368) 1444 (arr_get (tblA cf)) nx Htbl' ltac:(lia)) as [HT1 HT2]. clear Htbl'.
  zrebase.
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  match goal with
  | Hlo : mem_u16 _ ?Mc _ 320, Hhi : mem_u16 _ _ _ 0 |- _ =>
    pose proof (entry_write2 Mc (p + 1368) 1444 (arr_get (tblA cf)) nx 320 _ _ HT1 HT2 Hlo Hhi
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite two64_eq; lia) ltac:(lia) ltac:(lia)) as Htbl;
    clear Hlo Hhi HT1 HT2
  end.
  apply mem_arr_arr_set in Htbl; [| unfold tblA; rewrite arr_len_init; cbv [N_CODES]; lia].
  destruct (arr4_hole R_segs _ (p + 1368) 1444 _ (nx + 1) Htbl ltac:(lia)) as [HT1 HT2]. clear Htbl.
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  match goal with
  | Hlo : mem_u16 _ ?Mc _ 320, Hhi : mem_u16 _ _ _ 0 |- _ =>
    pose proof (entry_write2 Mc (p + 1368) 1444 _ (nx + 1) 320 _ _ HT1 HT2 Hlo Hhi
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite two64_eq; lia) ltac:(lia) ltac:(lia)) as Htbl;
    clear Hlo Hhi HT1 HT2
  end.
  apply mem_arr_arr_set in Htbl; [| rewrite arr_len_set; unfold tblA; rewrite arr_len_init; cbv [N_CODES]; lia].
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  lazymatch goal with |- realizes _ (zcfg _ _ ?Rx ?Mx _) _ => eapply (setbits_s Rx [] Mx MD T 1 Hh) end.
  all: try kauto. all: try close_pregs3.
  intros R' M' HP' LA6 HPO2 Hbits'. destruct HPO2 as [HA2 HW2].
  eapply K; try eassumption.
  - exact (framed_mpostL_trans2 R_segs M _ M' rsT _ _ _ _ HAG (conj HA2 HW2) ltac:(left; cbn; right; right; left; lia) ltac:(right; lia)).
  - eapply mem_arr_magree; [exact HA2 | | unfold ZSEP in Hpb; lia | lia].
    change (code_pack 64 1 0) with 320. exact Htbl.
  - eapply mem_u64_magree; [exact HA2 | | lia | rewrite two64_eq; lia | unfold ZSEP in Hpb; lia | lia].
    match goal with H : mem_u64 _ _ (p + 144) ?v |- _ => replace (p + 1368 + 4 * (nx + 2)) with v by lia; exact H end.
  - apply HW2. assumption.
  - apply HW2. assumption.
  - eapply mem_arr_magree; [exact HA2 | eassumption | unfold ZSEP in Hpb; lia | lia].
  - eapply mem_arr_magree; [exact HA2 | eassumption | unfold ZSEP in Hpb; lia | lia].
Qed.
End S7IT6.
End FXG.
