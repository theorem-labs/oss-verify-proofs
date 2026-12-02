(* SPDX-License-Identifier: MIT *)
(* printf_common is silent in snprintf's interceptor on gz_open's "%s" and gz_error's
   "%s%s%s": the two silence premises of ISn.isnprintf_c (pcom_ok_sn, the interceptor's own printf_common call over
   the varargs it spilled at usp - 40; vf_silent_sn, the vfprintf interceptor's call inside REAL vsnprintf), from the
   format's and the strings' facts at the entry memory. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Lib Require Import ImageA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.P Require Import Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import R_small R_m2s R_thread I_consts I_qck X_atexit D_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import I_pck I_pcrr I_pcbits I_pcseg I_pchead I_pcdint I_pcdstr I_pcfmt I_pcmsg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import I_vprintfw I_vfsnw I_vsnw I_vsnw2 I_snpw FX_Layout F_achk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3B Require Import IWalk PcomSil PcomOk ISnWalk ISn.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope Z_scope.

(** the slots' first cells, read only *)
Lemma slots_1 : forall (m : mem) p (a3 a4 a5 a6 a7 : word),
  ro_cells bsegs m p [C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] -> ro_cells bsegs m p [C8 a3].
Proof.
  intros m p a3 a4 a5 a6 a7 H. apply sw_ro_split1 in H. destruct H as [H _]. exact H.
Qed.

Lemma slots_2 : forall (m : mem) p (a3 a4 a5 a6 a7 : word),
  ro_cells bsegs m p [C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] -> ro_cells bsegs m (p + 8) [C8 a4].
Proof.
  intros m p a3 a4 a5 a6 a7 H. apply sw_ro_split1 in H. destruct H as [_ H]. apply sw_ro_split1 in H.
  destruct H as [H _]. cbn [csize] in H. replace (p + Z.of_nat 8) with (p + 8) in H by lia. exact H.
Qed.

Lemma slots_3 : forall (m : mem) p (a3 a4 a5 a6 a7 : word),
  ro_cells bsegs m p [C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] -> ro_cells bsegs m (p + 16) [C8 a5].
Proof.
  intros m p a3 a4 a5 a6 a7 H. do 2 (apply sw_ro_split1 in H; destruct H as [_ H]). apply sw_ro_split1 in H.
  destruct H as [H _]. cbn [csize] in H. replace (p + Z.of_nat 8 + Z.of_nat 8) with (p + 16) in H by lia. exact H.
Qed.

(** a string's facts (its C string, its shadow check), for a caller's write inside W that misses it *)
Definition str_ok (m : mem) (lo usp S : Z) (str : list byte) : Prop :=
  cstr_at m S str /\ 0 < S /\ (S + Z.of_nat (length str) + 1 <= lo \/ usp <= S) /\ S + Z.of_nat (length str) + 1 < 2^47
  /\ chk_ok m S (Z.of_nat (length str) + 1).

Lemma str_ok_keep : forall W m m1 lo usp usp1 S str,
  str_ok m lo usp S str -> munch W m m1 -> apart W S (Z.of_nat (length str) + 1) -> pc_apart W -> usp1 <= usp ->
  str_ok m1 lo usp1 S str.
Proof.
  intros W m m1 lo usp usp1 S str (CS & S0 & SEP & SH & CK) MU AP PCW U1.
  split; [exact (cstr_keep W m m1 S str MU CS AP)|]. split; [exact S0|]. split; [lia|]. split; [exact SH|].
  apply (chk_keep W m m1 _ _ MU CK); [lia | lia | exact PCW].
Qed.

Section WithRIP.
Hypothesis RIP : rip_stmt.

Local Ltac sides :=
  first [ reflexivity | assumption | lia | (unfold kHighShadowEnd in *; lia)
        | (rewrite unsigned_lit by (unfold kHighShadowEnd in *; lia);
           first [assumption | lia | (unfold kHighShadowEnd in *; lia)]) ].

(** the interceptor's frames ([usp - ISNP_DEPTH, usp)) miss the shadow and printf_common's cells *)
Lemma pc_apart_stack : forall a b, kHighShadowEnd + 8 <= a -> pc_apart [(a, b)].
Proof.
  intros a b H. unfold kHighShadowEnd in H. split.
  - intros x Hx. cbn [outside]. split; [lia | exact I].
  - intros x Hx. unfold in_PCR in Hx. cbn [outside]. split; [lia | exact I].
Qed.

(** "%s" (gz_open's format, static) of a C string at S, the interceptor's own call *)
Lemma pcom_ok_sn_s : forall lo A usp (a4 a5 a6 a7 : word) (m : mem) S (str : list byte),
  cstr_at m A (zb8 [37; 115]) -> A + 3 <= lo -> chk_ok m A 3 -> pctx m ->
  str_ok m lo usp S str ->
  lo <= usp - ISNP_DEPTH -> kHighShadowEnd + 8 <= lo -> usp <= 2^47 -> usp mod 16 = 0 ->
  pcom_ok_sn lo A usp (Z_to_bv 64 S) a4 a5 a6 a7 m.
Proof using RIP.
  intros lo A usp a4 a5 a6 a7 m S str CS AB CK PX SOK LO HS Q47 Q16.
  pose proof (cstr_bound _ _ _ CS) as (A0 & _). cbn [length zb8 map] in *.
  unfold pcom_ok_sn. intros m1 ra gp tp t0 t1 t2 s0 s1 a0 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    MU WM MI ST SL.
  pose proof (pc_apart_stack (usp - ISNP_DEPTH) usp ltac:(unfold kHighShadowEnd in *; lia)) as PCW.
  assert (KEEP : str_ok m1 lo usp S str).
  { apply (str_ok_keep _ m m1 lo usp usp S str SOK MU); [| exact PCW | lia].
    intros x Hx. destruct SOK as (_ & _ & SEP & _). cbn [outside].  split; [lia | exact I]. }
  destruct KEEP as (CSS & S0 & SSEP & SH & CKS).
  apply (pcom_lasts_spec RIP A [] (usp + -40) S str lo); cbn [app length Z.of_nat txt_ok] in *;
    first [ exact (slots_1 _ _ _ _ _ _ _ SL)
          | (rewrite unsigned_lit by (unfold kHighShadowEnd in *; lia); clear - Q16; Z.div_mod_to_equations; lia)
          | (rewrite unsigned_lit by (unfold kHighShadowEnd in *; lia); exact ST)
          | (apply (cstr_keep _ m m1 A _ MU CS); cbn [length zb8 map Z.of_nat];
             intros x Hx; cbn [outside];  split; [lia | exact I])
          | exact CSS
          | (apply (chk_keep _ m m1 _ _ MU CK); first [lia | unfold kHighShadowEnd in *; lia | exact PCW])
          | exact (pctx_keep _ m m1 MU WM PX PCW)
          | (rewrite unsigned_lit by (unfold kHighShadowEnd in *; lia); destruct SSEP; [left | right]; lia)
          | sides ].
Qed.

(** "%s%s%s" (gz_error's format, static) of three C strings, the interceptor's own call *)
Lemma pcom_ok_sn_sss : forall lo A usp (a6 a7 : word) (m : mem) S1 S2 S3 (str1 str2 str3 : list byte),
  cstr_at m A (zb8 [37; 115; 37; 115; 37; 115]) -> A + 7 <= lo -> chk_ok m A 7 -> pctx m ->
  str_ok m lo usp S1 str1 -> str_ok m lo usp S2 str2 -> str_ok m lo usp S3 str3 ->
  lo <= usp - ISNP_DEPTH -> kHighShadowEnd + 8 <= lo -> usp <= 2^47 -> usp mod 16 = 0 ->
  pcom_ok_sn lo A usp (Z_to_bv 64 S1) (Z_to_bv 64 S2) (Z_to_bv 64 S3) a6 a7 m.
Proof using RIP.
  intros lo A usp a6 a7 m S1 S2 S3 str1 str2 str3 CS AB CK PX SOK1 SOK2 SOK3 LO HS Q47 Q16.
  pose proof (cstr_bound _ _ _ CS) as (A0 & _). cbn [length zb8 map] in *.
  unfold pcom_ok_sn. intros m1 ra gp tp t0 t1 t2 s0 s1 a0 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    MU WM MI ST SL.
  pose proof (pc_apart_stack (usp - ISNP_DEPTH) usp ltac:(unfold kHighShadowEnd in *; lia)) as PCW.
  assert (KEEP : forall S str, str_ok m lo usp S str -> str_ok m1 lo usp S str).
  { intros S str SOK. apply (str_ok_keep _ m m1 lo usp usp S str SOK MU); [| exact PCW | lia].
    intros x Hx. destruct SOK as (_ & _ & SEP & _). cbn [outside].  split; [lia | exact I]. }
  destruct (KEEP _ _ SOK1) as (CSS1 & S10 & SSEP1 & SH1 & CKS1).
  destruct (KEEP _ _ SOK2) as (CSS2 & S20 & SSEP2 & SH2 & CKS2).
  destruct (KEEP _ _ SOK3) as (CSS3 & S30 & SSEP3 & SH3 & CKS3).
  apply (pcom_sss_spec RIP A (usp + -40) S1 S2 S3 str1 str2 str3 lo);
    first [ exact (slots_1 _ _ _ _ _ _ _ SL)
          | (rewrite unsigned_lit by (unfold kHighShadowEnd in *; lia); clear - Q16; Z.div_mod_to_equations; lia)
          | exact (slots_2 _ _ _ _ _ _ _ SL)
          | exact (slots_3 _ _ _ _ _ _ _ SL)
          | (rewrite unsigned_lit by (unfold kHighShadowEnd in *; lia); exact ST)
          | (apply (cstr_keep _ m m1 A _ MU CS); cbn [length zb8 map Z.of_nat];
             intros x Hx; cbn [outside];  split; [lia | exact I])
          | exact CSS1 | exact CSS2 | exact CSS3 | exact CKS1 | exact CKS2 | exact CKS3
          | (apply (chk_keep _ m m1 _ _ MU CK); first [lia | unfold kHighShadowEnd in *; lia | exact PCW])
          | exact (pctx_keep _ m m1 MU WM PX PCW)
          | (rewrite unsigned_lit by (unfold kHighShadowEnd in *; lia);
             first [destruct SSEP1; [left | right]; lia | destruct SSEP2; [left | right]; lia | destruct SSEP3; [left | right]; lia])
          | sides ].
Qed.

(** what the destination [D, D + dn) and the interceptor's writes miss: the format, the strings, the shadow and
    printf_common's cells *)
Definition dst_apart (lo usp D : Z) (dn : nat) : Prop :=
  (D + Z.of_nat dn <= lo \/ usp <= D) /\ (D + Z.of_nat dn <= 65536 \/ GLOBALS_TOP <= D)
  /\ (D + Z.of_nat dn <= SHADOW_LO \/ SHADOW_HI <= D).

Lemma pc_apart_vsn : forall lo usp D dn, dst_apart lo usp D dn -> kHighShadowEnd + 8 <= lo ->
  pc_apart [(lo, usp); (D, D + Z.of_nat dn)].
Proof.
  intros lo usp D dn (_ & G & SH) H. unfold kHighShadowEnd, GLOBALS_TOP, SHADOW_LO, SHADOW_HI in *. split.
  - intros x Hx. cbn [outside]. split; [lia|]. split; [lia | exact I].
  - intros x Hx. unfold in_PCR in Hx. cbn [outside]. split; [lia|]. split; [lia | exact I].
Qed.

(** "%s" in the vfprintf interceptor inside REAL vsnprintf *)
Lemma vf_silent_sn_s : forall lo A usp D dn (a4 a5 a6 a7 : word) (m : mem) S (str : list byte),
  cstr_at m A (zb8 [37; 115]) -> 65536 <= A -> A + 3 <= STATIC_SPLIT -> A + 3 <= lo -> chk_ok m A 3 -> pctx m ->
  str_ok m lo usp S str -> (S + Z.of_nat (length str) + 1 <= D \/ D + Z.of_nat dn <= S) ->
  dst_apart lo usp D dn -> lo <= usp - ISNP_DEPTH -> kHighShadowEnd + 8 <= lo -> usp <= 2^47 ->
  vf_silent_sn lo A usp D dn (Z_to_bv 64 S) a4 a5 a6 a7 m.
Proof using RIP.
  intros lo A usp D dn a4 a5 a6 a7 m S str CS A64 AS AB CK PX SOK SD DA LO HS Q47.
  unfold vf_silent_sn. intros usp' m' MU WM SL L1 L2 L3 L4.
  pose proof (pc_apart_vsn lo usp D dn DA HS) as PCW. pose proof DA as (DA1 & DA2 & _).
  unfold STATIC_SPLIT, GLOBALS_TOP in *.
  assert (KEEP : str_ok m' lo usp' S str).
  { apply (str_ok_keep _ m m' lo usp usp' S str SOK MU); [| exact PCW |  lia].
    intros x Hx. destruct SOK as (_ & _ & SEP & _). cbn [outside]. split; [lia|]. split; [lia | exact I]. }
  destruct KEEP as (CSS & S0 & SSEP & SH & CKS).
  apply (pcom_ok_s RIP lo A (usp + -40) (usp' + -48) [(usp' - IVFW_DEPTH, usp')] m' S str);
    first [ (apply (cstr_keep _ m m' A _ MU CS); cbn [length zb8 map Z.of_nat];
             intros x Hx; cbn [outside]; split; [lia|]; split; [lia | exact I])
          | (apply (chk_keep _ m m' _ _ MU CK); first [lia | exact PCW])
          | exact (pctx_keep _ m m' MU WM PX PCW)
          | exact (slots_1 _ _ _ _ _ _ _ SL)
          | exact CSS | exact S0 | exact SH | exact CKS
          | ( destruct SSEP; [left | right]; lia)
          | (intros x Hx; cbn [outside];  split; [lia | exact I])
          | (intros x Hx; destruct SOK as (_ & _ & SEP & _); cbn [outside];  split; [lia | exact I])
          | (apply pc_apart_stack; unfold kHighShadowEnd in *; lia)
          | ( lia)
          | (clear - L3; Z.div_mod_to_equations; lia)
          | lia ].
Qed.

(** "%s%s%s" in the vfprintf interceptor inside REAL vsnprintf *)
Lemma vf_silent_sn_sss : forall lo A usp D dn (a6 a7 : word) (m : mem) S1 S2 S3 (str1 str2 str3 : list byte),
  cstr_at m A (zb8 [37; 115; 37; 115; 37; 115]) -> 65536 <= A -> A + 7 <= STATIC_SPLIT -> A + 7 <= lo -> chk_ok m A 7 ->
  pctx m ->
  str_ok m lo usp S1 str1 -> (S1 + Z.of_nat (length str1) + 1 <= D \/ D + Z.of_nat dn <= S1) ->
  str_ok m lo usp S2 str2 -> (S2 + Z.of_nat (length str2) + 1 <= D \/ D + Z.of_nat dn <= S2) ->
  str_ok m lo usp S3 str3 -> (S3 + Z.of_nat (length str3) + 1 <= D \/ D + Z.of_nat dn <= S3) ->
  dst_apart lo usp D dn -> lo <= usp - ISNP_DEPTH -> kHighShadowEnd + 8 <= lo -> usp <= 2^47 ->
  vf_silent_sn lo A usp D dn (Z_to_bv 64 S1) (Z_to_bv 64 S2) (Z_to_bv 64 S3) a6 a7 m.
Proof using RIP.
  intros lo A usp D dn a6 a7 m S1 S2 S3 str1 str2 str3 CS A64 AS AB CK PX SOK1 SD1 SOK2 SD2 SOK3 SD3 DA LO HS Q47.
  unfold vf_silent_sn. intros usp' m' MU WM SL L1 L2 L3 L4.
  pose proof (pc_apart_vsn lo usp D dn DA HS) as PCW. pose proof DA as (DA1 & DA2 & _).
  unfold STATIC_SPLIT, GLOBALS_TOP in *.
  assert (KEEP : forall S str, str_ok m lo usp S str -> (S + Z.of_nat (length str) + 1 <= D \/ D + Z.of_nat dn <= S) ->
            str_ok m' lo usp' S str).
  { intros S str SOK SD. apply (str_ok_keep _ m m' lo usp usp' S str SOK MU); [| exact PCW |  lia].
    intros x Hx. destruct SOK as (_ & _ & SEP & _). cbn [outside]. split; [lia|]. split; [lia | exact I]. }
  pose proof (KEEP _ _ SOK1 SD1) as SOK1'. pose proof (KEEP _ _ SOK2 SD2) as SOK2'. pose proof (KEEP _ _ SOK3 SD3) as SOK3'.
  destruct SOK1' as (CSS1 & S10 & SSEP1 & SH1 & CKS1).
  destruct SOK2' as (CSS2 & S20 & SSEP2 & SH2 & CKS2).
  destruct SOK3' as (CSS3 & S30 & SSEP3 & SH3 & CKS3).
  assert (CS' : cstr_at m' A (zb8 [37; 115; 37; 115; 37; 115])).
  { apply (cstr_keep _ m m' A _ MU CS). cbn [length zb8 map Z.of_nat].
    intros x Hx; cbn [outside]; split; [lia|]; split; [lia | exact I]. }
  assert (CK' : chk_ok m' A 7) by (apply (chk_keep _ m m' _ _ MU CK); [lia | lia | exact PCW]).
  pose proof (pctx_keep _ m m' MU WM PX PCW) as PX'.
  pose proof (cstr_bound _ _ _ CS') as (A0 & _).
  unfold pcom_ok. intros m1 ra gp tp t0 t1 t2 s0 s1 a0 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    MU1 WM1 MI ST.
  pose proof (pc_apart_stack (usp' - IVFW_DEPTH) usp' ltac:(unfold kHighShadowEnd in *; lia)) as PCW1.
  assert (KEEP1 : forall S str, cstr_at m' S str -> (S + Z.of_nat (length str) + 1 <= lo \/ usp' <= S) ->
            chk_ok m' S (Z.of_nat (length str) + 1) -> 0 <= S -> S + Z.of_nat (length str) + 1 <= 2^47 ->
            cstr_at m1 S str /\ chk_ok m1 S (Z.of_nat (length str) + 1)).
  { intros S str C SEP K S0' SH'. split.
    - apply (cstr_keep _ m' m1 S str MU1 C). intros x Hx. cbn [outside].  split; [lia | exact I].
    - apply (chk_keep _ m' m1 _ _ MU1 K S0' ltac:(lia) PCW1). }
  destruct (KEEP1 _ _ CSS1 ltac:(destruct SSEP1; [left | right]; lia) CKS1 ltac:(lia) ltac:(lia)) as (CT1 & CK1).
  destruct (KEEP1 _ _ CSS2 ltac:(destruct SSEP2; [left | right]; lia) CKS2 ltac:(lia) ltac:(lia)) as (CT2 & CK2).
  destruct (KEEP1 _ _ CSS3 ltac:(destruct SSEP3; [left | right]; lia) CKS3 ltac:(lia) ltac:(lia)) as (CT3 & CK3).
  destruct (KEEP1 _ _ CS' ltac:(left; cbn [zb8 map length Z.of_nat Pos.of_succ_nat Pos.succ]; lia) CK' ltac:(lia)
              ltac:(cbn [zb8 map length Z.of_nat Pos.of_succ_nat Pos.succ]; lia)) as (CTA & CKA).
  assert (SLx : forall k (v : word), 0 <= k <= 16 -> ro_cells bsegs m' (usp + -40 + k) [C8 v] ->
            ro_cells bsegs m1 (usp + -40 + k) [C8 v]).
  { intros k v Hk H. apply (ro_cells_agree bsegs m' m1 _ _ H). apply (agree_of_munch _ _ _ _ MU1). intros x Hx.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. cbn [outside]. 
    split; [lia | exact I]. }
  pose proof (SLx 0 _ ltac:(lia) ltac:(rewrite Z.add_0_r; exact (slots_1 _ _ _ _ _ _ _ SL))) as SL1.
  rewrite Z.add_0_r in SL1.
  pose proof (SLx 8 _ ltac:(lia) (slots_2 _ _ _ _ _ _ _ SL)) as SL2.
  pose proof (SLx 16 _ ltac:(lia) (slots_3 _ _ _ _ _ _ _ SL)) as SL3.
  apply (pcom_sss_spec RIP A (usp + -40) S1 S2 S3 str1 str2 str3 lo);
    first [ exact CTA | exact CT1 | exact CT2 | exact CT3 | exact CK1 | exact CK2 | exact CK3 | exact CKA
          | exact SL1 | exact SL2 | exact SL3 | exact MI | exact S10 | exact S20 | exact S30 | exact SH1 | exact SH2 | exact SH3
          | (rewrite unsigned_lit by (unfold kHighShadowEnd in *; lia); exact ST)
          | exact (pctx_munch _ m' m1 PX' MU1 WM1 (proj2 PCW1))
          | (rewrite unsigned_lit by (unfold kHighShadowEnd in *; lia);
             first [destruct SSEP1; [left | right]; lia | destruct SSEP2; [left | right]; lia | destruct SSEP3; [left | right]; lia
                   | ( lia) | (clear - L3; Z.div_mod_to_equations; lia) | lia])
          | reflexivity | lia | (unfold kHighShadowEnd in *; lia) ].
Qed.
End WithRIP.
