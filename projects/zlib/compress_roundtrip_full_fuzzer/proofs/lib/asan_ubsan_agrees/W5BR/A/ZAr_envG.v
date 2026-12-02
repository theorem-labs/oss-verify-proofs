(*               (          ): W5BR/A/ZAr_envG.v from W5AR/A/ZAr_envG.v, stage md5                                  *)
(** * W5BR.A.ZAr_envG —             's environment lemmas at the sizes, for the ASan deflate body twin (mmap-port,
                ;                  (a))

    [denvAG_ret]: W5A/A/ZA_env.denvA_ret over W5AR/A/ZAr_env.denvAG, the sizes implicit (inferred from the env), so
    c13's positional calls keep their arities.  NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA RzCPS Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_kit Z_dview Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section EnvGs.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma denvAG_ret : forall {WS HS LB : Z} Σ Σ' (m m' : mem) L sp lo cost W,
  denvAG RT Σ m L WS HS LB sp lo -> dl_S L mod 8 = 0 -> rt_after RT Σ' sp lo m m' -> za_same RT Σ Σ' cost ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) sp W m m' -> (forall x, shad (dl_S L) <= x < shad (dl_S L) + 14 -> outside W x) ->
  (forall x, in_ranges LIB_FP x -> outside W x) ->
  denvAG RT Σ' m' L WS HS LB sp lo.
Proof using AF.
  intros WS HS LB Σ Σ' m m' L sp lo cost W EN S8 (HA' & MI' & WM & ST') (LV' & FR' & SP' & CR') PR HW HL.
  destruct EN as [HA MI ST LOW TOP AL SP0 LV HOME ZS FR LB'].
  pose proof (shome_range RT AF Σ m _ _ HA HOME) as (F0 & FR1). pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  pose proof (shad_range (dl_S L) ltac:(unfold USTACK_TOP, STACK_WIN in *; lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  constructor; try assumption.
  - rewrite SP'. exact LOW.
  - unfold rt_ceil in *. rewrite (proj1 CR'). exact SP0.
  - intros c Hc. rewrite LV'. apply LV. exact Hc.
  - eapply shome_mono; [exact HOME| intros e He; rewrite LV'; exact He| intros e He; rewrite FR'; exact He].
  - eapply (shome_zsh_keep RT AF _ m m' _ _ _ (dl_S L) HOME S8 ZS HA'); [home_incl|]. intros a Ha Hfs. apply PR.
    + unfold wa. rewrite unsigned_lit by lia. right; right; right; right. exact Hfs.
    + unfold wa. rewrite unsigned_lit by lia. apply HW. lia.
  - rewrite FR'. exact FR.
  - apply (LIB_A_loc m m' LB'). intros a Ha. apply PR; [| apply HL; exact Ha].
    right; left. exact (proj1 (LIB_img _ Ha)).
Qed.

(** r30 (      ): W5A/A/ZA_env.denvA_icpt over denvAG (an interceptor call keeps the environment), the sizes implicit
    (from the env), as [denvAG_ret]; the proof is c13's with the record's fields renamed. *)
Lemma denvAG_icpt : forall {WS HS LB : Z} Σ (m m' : mem) L sp lo d n,
  denvAG RT Σ m L WS HS LB sp lo -> dl_S L mod 8 = 0 -> rt_after RT Σ sp lo m m' ->
  rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) sp d n m m' -> (forall x, shad (dl_S L) <= x < shad (dl_S L) + 14 -> ~ (d <= x < d + n)) ->
  (forall x, in_ranges LIB_FP x -> ~ (d <= x < d + n)) ->
  denvAG RT Σ m' L WS HS LB sp lo.
Proof using AF.
  intros WS HS LB Σ m m' L sp lo d n EN S8 (HA' & MI' & WM & ST') PR HW HL.
  destruct EN as [HA MI ST LOW TOP AL SP0 LV HOME ZS FR LB'].
  pose proof (shome_range RT AF Σ m _ _ HA HOME) as (F0 & FR1). pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  pose proof (shad_range (dl_S L) ltac:(unfold USTACK_TOP, STACK_WIN in *; lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  constructor; try assumption.
  - eapply (shome_zsh_keep RT AF _ m m' _ _ _ (dl_S L) HOME S8 ZS HA'); [home_incl|]. intros a Ha Hfs. apply PR.
    + unfold wa. rewrite unsigned_lit by lia. right; right; right; right. exact Hfs.
    + unfold wa. rewrite unsigned_lit by lia. apply HW. lia.
  - exact (LIB_A_pres_ex _ _ _ _ _ m m' LB' PR HL).
Qed.
End EnvGs.
